import * as THREE from "./lib/three.module.min.js";
import { OrbitControls } from "./lib/OrbitControls.js";

window.__viewerBooted = true;
const DATA_VERSION = "v=3";

const DEFAULT_MODEL = "polyhedron_n2_828v";
const GITHUB_REPO = "https://github.com/akopjan/anti-duerer";

const CAP_COLORS = [
  new THREE.Color(0x6b9fd4), // 0: slate blue
  new THREE.Color(0x5eb8b2), // 1: muted teal
  new THREE.Color(0x908ccf), // 2: soft indigo
  new THREE.Color(0xd9ad73), // 3: warm sand
  new THREE.Color(0xd4dde6), // 4: cool pearl-slate (exterior closing hull facets)
];

const UNIFORM_COLOR = new THREE.Color(0x6b9fd4);

// DOM elements
const viewport = document.getElementById("viewport");
const modelSelect = document.getElementById("model-select");
const modelTitle = document.getElementById("model-title");
const modelMetrics = document.getElementById("model-metrics");
const fileLinks = document.getElementById("file-links");
const displayModeSel = document.getElementById("display-mode");
const colorModeSel = document.getElementById("color-mode");
const heightControl = document.getElementById("height-control");
const heightLabel = document.getElementById("height-label");
const heightSlider = document.getElementById("height-slider");
const heightVal = document.getElementById("height-val");
const tutteRow = document.getElementById("tutte-row");
const toggleTutte = document.getElementById("toggle-tutte");
const toggleRim = document.getElementById("toggle-rim");
const toggleVerts = document.getElementById("toggle-verts");
const vertLegend = document.getElementById("vert-legend");
const hudBadge = document.getElementById("hud-badge");
const statusOverlay = document.getElementById("status-overlay");
const btnAutorotate = document.getElementById("btn-autorotate");
const btnReset = document.getElementById("btn-reset");
const camIso = document.getElementById("cam-iso");
const camTop = document.getElementById("cam-top");
const camSide = document.getElementById("cam-side");

// Three.js scene setup (identical lighting & setup to edemaine/ununfoldable-convex)
const scene = new THREE.Scene();
const camera = new THREE.PerspectiveCamera(36, 1, 0.01, 100);
camera.position.set(2.05, 1.30, -1.10);

let renderer;
let controls;
try {
  renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true });
  renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
  viewport.appendChild(renderer.domElement);

  controls = new OrbitControls(camera, renderer.domElement);
  controls.enableDamping = true;
  controls.dampingFactor = 0.07;
  controls.minDistance = 0.35;
  controls.maxDistance = 12;
  controls.autoRotateSpeed = 1.4;
} catch (err) {
  statusOverlay.textContent = `WebGL initialization failed: ${err.message}`;
  throw err;
}

scene.add(new THREE.AmbientLight(0xffffff, 0.62));
const keyLight = new THREE.DirectionalLight(0xffffff, 0.78);
keyLight.position.set(3.2, 4.5, 4.0);
scene.add(keyLight);
const fillLight = new THREE.DirectionalLight(0xe0f2fe, 0.38);
fillLight.position.set(-4.0, -2.0, -2.5);
scene.add(fillLight);
const rimLight = new THREE.DirectionalLight(0xfef3c7, 0.25);
rimLight.position.set(0.0, -3.5, 2.5);
scene.add(rimLight);

const modelGroup = new THREE.Group();
scene.add(modelGroup);

let currentData = null;
let solidMesh = null;
let edgeLines = null;
let rimGroup = null;
let vertMesh = null;
let edgePairs = [];

function resize() {
  const w = viewport.clientWidth || 1;
  const h = viewport.clientHeight || 1;
  camera.aspect = w / h;
  camera.updateProjectionMatrix();
  renderer.setSize(w, h, false);
}
window.addEventListener("resize", resize);
resize();

function animate() {
  requestAnimationFrame(animate);
  controls.update();
  renderer.render(scene, camera);
}
animate();

function lerpColor(c1, c2, t) {
  return new THREE.Color().copy(c1).lerp(c2, Math.max(0, Math.min(1, t)));
}

function heightRamp(t) {
  const stops = [
    [0.0, new THREE.Color(0xe0f2fe)],
    [0.45, new THREE.Color(0x7dd3fc)],
    [0.8, new THREE.Color(0x0284c7)],
    [1.0, new THREE.Color(0x075985)],
  ];
  const x = Math.max(0, Math.min(1, t));
  for (let i = 0; i < stops.length - 1; i++) {
    const [t0, c0] = stops[i];
    const [t1, c1] = stops[i + 1];
    if (x <= t1) return lerpColor(c0, c1, (x - t0) / Math.max(t1 - t0, 1e-9));
  }
  return stops[stops.length - 1][1].clone();
}

function angleRamp(deg) {
  const t = Math.max(0, Math.min(1, (deg - 60) / 120));
  const stops = [
    [0.0, new THREE.Color(0x3b82f6)],
    [0.5, new THREE.Color(0x2dd4bf)],
    [0.75, new THREE.Color(0xf59e0b)],
    [0.95, new THREE.Color(0xdc2626)],
    [1.0, new THREE.Color(0x7f1d1d)],
  ];
  for (let i = 0; i < stops.length - 1; i++) {
    const [t0, c0] = stops[i];
    const [t1, c1] = stops[i + 1];
    if (t <= t1) return lerpColor(c0, c1, (t - t0) / Math.max(t1 - t0, 1e-9));
  }
  return stops[stops.length - 1][1].clone();
}

function clearModel() {
  while (modelGroup.children.length > 0) {
    const obj = modelGroup.children.pop();
    obj.traverse?.((child) => {
      child.geometry?.dispose?.();
      if (Array.isArray(child.material)) child.material.forEach((m) => m.dispose());
      else child.material?.dispose?.();
    });
  }
  solidMesh = null;
  edgeLines = null;
  rimGroup = null;
  vertMesh = null;
  edgePairs = [];
}

function computePositions(data, hScale, useTutte) {
  const base = useTutte && data.tutte_vertices ? data.tutte_vertices : data.base_vertices;
  const hvec = data.height_vectors;
  const n = base.length;
  const out = new Float32Array(n * 3);
  for (let i = 0; i < n; i++) {
    const b = base[i];
    const h = hvec[i];
    out[i * 3] = b[0] + hScale * h[0];
    out[i * 3 + 1] = b[2] + hScale * h[2];
    out[i * 3 + 2] = -(b[1] + hScale * h[1]);
  }
  return out;
}

function buildFaceColors(data, mode) {
  const faces = data.faces;
  const colors = new Float32Array(faces.length * 9);
  for (let fi = 0; fi < faces.length; fi++) {
    const [a, b, c] = faces[fi];
    let col;
    if (mode === "cap") {
      const grp = data.cell_groups ? data.cell_groups[fi] : data.face_groups[fi];
      col = CAP_COLORS[grp % CAP_COLORS.length];
    } else if (mode === "block") {
      const grp = data.block_groups ? data.block_groups[fi] : data.face_groups[fi];
      col = CAP_COLORS[grp % CAP_COLORS.length];
    } else if (mode === "height") {
      const t = (data.z_norm[a] + data.z_norm[b] + data.z_norm[c]) / 3;
      col = heightRamp(t);
    } else if (mode === "max-angle") {
      col = angleRamp(data.face_max_angle[fi]);
    } else {
      col = UNIFORM_COLOR;
    }
    const baseIdx = fi * 9;
    for (let k = 0; k < 3; k++) {
      colors[baseIdx + k * 3] = col.r;
      colors[baseIdx + k * 3 + 1] = col.g;
      colors[baseIdx + k * 3 + 2] = col.b;
    }
  }
  return colors;
}

function updateRimCylinders(data, pos) {
  if (!rimGroup) return;
  const up = new THREE.Vector3(0, 1, 0);
  const p1 = new THREE.Vector3();
  const p2 = new THREE.Vector3();
  const dir = new THREE.Vector3();
  const mid = new THREE.Vector3();
  const quat = new THREE.Quaternion();

  if (data.rim_edges.length <= 24) {
    for (let i = 0; i < data.rim_edges.length; i++) {
      const [u, v] = data.rim_edges[i];
      p1.set(pos[u * 3], pos[u * 3 + 1], pos[u * 3 + 2]);
      p2.set(pos[v * 3], pos[v * 3 + 1], pos[v * 3 + 2]);
      dir.subVectors(p2, p1);
      const len = dir.length();
      const cyl = rimGroup.children[i];
      if (!cyl || len < 1e-9) continue;
      mid.addVectors(p1, p2).multiplyScalar(0.5);
      cyl.position.copy(mid);
      cyl.scale.set(1, len, 1);
      quat.setFromUnitVectors(up, dir.normalize());
      cyl.quaternion.copy(quat);
    }
  } else {
    const line = rimGroup.children[0];
    const attr = line.geometry.getAttribute("position");
    for (let i = 0; i < data.rim_edges.length; i++) {
      const [u, v] = data.rim_edges[i];
      attr.setXYZ(i * 2, pos[u * 3], pos[u * 3 + 1], pos[u * 3 + 2]);
      attr.setXYZ(i * 2 + 1, pos[v * 3], pos[v * 3 + 1], pos[v * 3 + 2]);
    }
    attr.needsUpdate = true;
  }
}

function updateVertexInstances(data, pos) {
  if (!vertMesh) return;
  const dummy = new THREE.Object3D();
  const nVerts = data.base_vertices.length;
  for (let i = 0; i < nVerts; i++) {
    dummy.position.set(pos[i * 3], pos[i * 3 + 1], pos[i * 3 + 2]);
    dummy.updateMatrix();
    vertMesh.setMatrixAt(i, dummy.matrix);
  }
  vertMesh.instanceMatrix.needsUpdate = true;
}

function updateGeometryFromControls() {
  if (!currentData || !solidMesh) return;
  const hScale = currentData.has_height_slider ? parseFloat(heightSlider.value) : 0;
  const useTutte = Boolean(currentData.tutte_vertices && toggleTutte.checked);
  heightVal.textContent = `${hScale.toFixed(2)}\u00d7`;

  const pos = computePositions(currentData, hScale, useTutte);

  const triAttr = solidMesh.geometry.getAttribute("position");
  const faces = currentData.faces;
  for (let fi = 0; fi < faces.length; fi++) {
    const [a, b, c] = faces[fi];
    triAttr.setXYZ(fi * 3, pos[a * 3], pos[a * 3 + 1], pos[a * 3 + 2]);
    triAttr.setXYZ(fi * 3 + 1, pos[b * 3], pos[b * 3 + 1], pos[b * 3 + 2]);
    triAttr.setXYZ(fi * 3 + 2, pos[c * 3], pos[c * 3 + 1], pos[c * 3 + 2]);
  }
  triAttr.needsUpdate = true;
  solidMesh.geometry.computeVertexNormals();

  const eAttr = edgeLines.geometry.getAttribute("position");
  for (let i = 0; i < edgePairs.length; i++) {
    const [u, v] = edgePairs[i];
    eAttr.setXYZ(i * 2, pos[u * 3], pos[u * 3 + 1], pos[u * 3 + 2]);
    eAttr.setXYZ(i * 2 + 1, pos[v * 3], pos[v * 3 + 1], pos[v * 3 + 2]);
  }
  eAttr.needsUpdate = true;

  updateRimCylinders(currentData, pos);
  updateVertexInstances(currentData, pos);
  updateHudBadge(currentData, hScale, useTutte);
}

function updateHudBadge(data, hScale, useTutte) {
  if (useTutte) {
    hudBadge.innerHTML = "<strong>Tutte Combinatorial Embedding</strong>" + (hScale > 0.01 ? ` &middot; height ${hScale.toFixed(2)}&times;` : "");
  } else if (hScale < 0.01) {
    hudBadge.innerHTML = "<strong>Coarse Cell Base</strong> (scale exaggerated)";
  } else {
    hudBadge.innerHTML = `<strong>Exaggerated 3D Relief</strong> (${hScale.toFixed(2)}&times; normalized)`;
  }
}

const darkMedia = window.matchMedia("(prefers-color-scheme: dark)");

function updateEdgeTheme() {
  const isDark = darkMedia.matches;
  const isWire = displayModeSel.value === "wireframe";
  if (edgeLines) {
    edgeLines.material.color.setHex(isDark && isWire ? 0xcbd5e1 : 0x0f172a);
  }
  if (rimGroup) {
    const rimCol = isDark && isWire ? 0xf8fafc : 0x020617;
    rimGroup.traverse((child) => {
      if (child.material?.color) child.material.color.setHex(rimCol);
    });
  }
}

darkMedia.addEventListener("change", updateEdgeTheme);

function applyVisibility() {
  const mode = displayModeSel.value;
  if (solidMesh) solidMesh.visible = mode !== "wireframe";
  if (edgeLines) edgeLines.visible = mode !== "solid";
  if (rimGroup) rimGroup.visible = toggleRim.checked && mode !== "solid";
  if (vertMesh) vertMesh.visible = toggleVerts.checked;
  vertLegend.style.display = toggleVerts.checked ? "flex" : "none";
  updateEdgeTheme();
}

function setCameraPreset(preset) {
  controls.target.set(0, 0, 0);
  if (preset === "top") {
    camera.position.set(0, 2.9, -0.02);
  } else if (preset === "side") {
    camera.position.set(2.8, 0.35, -0.02);
  } else if (currentData && currentData.cam_iso) {
    const [x, y, z] = currentData.cam_iso;
    camera.position.set(x, y, z);
  } else {
    camera.position.set(2.05, 1.30, -1.10);
  }
  controls.update();
}

function buildSceneForData(data) {
  clearModel();
  currentData = data;

  const seen = new Set();
  edgePairs = [];
  for (const [a, b, c] of data.faces) {
    for (const [u, v] of [[a, b], [b, c], [c, a]]) {
      const lo = Math.min(u, v), hi = Math.max(u, v);
      const key = `${lo},${hi}`;
      if (!seen.has(key)) {
        seen.add(key);
        edgePairs.push([lo, hi]);
      }
    }
  }

  const triGeo = new THREE.BufferGeometry();
  triGeo.setAttribute("position", new THREE.BufferAttribute(new Float32Array(data.faces.length * 9), 3));
  triGeo.setAttribute("color", new THREE.BufferAttribute(buildFaceColors(data, colorModeSel.value), 3));
  const triMat = new THREE.MeshLambertMaterial({
    vertexColors: true,
    flatShading: true,
    side: THREE.DoubleSide,
    polygonOffset: true,
    polygonOffsetFactor: 1.5,
    polygonOffsetUnits: 1.5,
  });
  solidMesh = new THREE.Mesh(triGeo, triMat);
  modelGroup.add(solidMesh);

  const eGeo = new THREE.BufferGeometry();
  eGeo.setAttribute("position", new THREE.BufferAttribute(new Float32Array(edgePairs.length * 6), 3));
  const eMat = new THREE.LineBasicMaterial({
    color: 0x0f172a,
    transparent: true,
    opacity: data.F > 1500 ? 0.38 : 0.78,
  });
  edgeLines = new THREE.LineSegments(eGeo, eMat);
  modelGroup.add(edgeLines);

  rimGroup = new THREE.Group();
  if (data.rim_edges.length <= 24) {
    const cylGeo = new THREE.CylinderGeometry(0.0055, 0.0055, 1, 8, 1);
    const cylMat = new THREE.MeshBasicMaterial({ color: 0x020617 });
    for (let i = 0; i < data.rim_edges.length; i++) {
      rimGroup.add(new THREE.Mesh(cylGeo, cylMat));
    }
  } else {
    const rGeo = new THREE.BufferGeometry();
    rGeo.setAttribute("position", new THREE.BufferAttribute(new Float32Array(data.rim_edges.length * 6), 3));
    const rMat = new THREE.LineBasicMaterial({ color: 0x020617 });
    rimGroup.add(new THREE.LineSegments(rGeo, rMat));
  }
  modelGroup.add(rimGroup);

  const nVerts = data.base_vertices.length;
  const rad = nVerts > 300 ? 0.006 : nVerts > 120 ? 0.011 : 0.015;
  const sGeo = new THREE.SphereGeometry(rad, 10, 8);
  const sMat = new THREE.MeshBasicMaterial({ color: 0xffffff });
  vertMesh = new THREE.InstancedMesh(sGeo, sMat, nVerts);
  const col4 = new THREE.Color(0x1e3a8a);
  const col3 = new THREE.Color(0xdc2626);
  const colRim = new THREE.Color(0x0f172a);
  const nRim = data.n_rim ?? 3;
  for (let i = 0; i < nVerts; i++) {
    if (i < nRim) vertMesh.setColorAt(i, colRim);
    else if (data.degrees[i] === 3) vertMesh.setColorAt(i, col3);
    else vertMesh.setColorAt(i, col4);
  }
  vertMesh.instanceColor.needsUpdate = true;
  modelGroup.add(vertMesh);

  modelTitle.textContent = data.title;
  modelMetrics.textContent = data.metrics;
  document.title = `${data.title} — 3D Viewer`;

  heightControl.style.display = data.has_height_slider ? "block" : "none";
  heightLabel.textContent = data.height_label || "Height Scale";
  heightSlider.value = String(data.default_height ?? 1.0);

  if (data.tutte_vertices) {
    tutteRow.style.display = "flex";
    toggleTutte.checked = Boolean(data.default_tutte);
  } else {
    tutteRow.style.display = "none";
    toggleTutte.checked = false;
  }

  toggleVerts.checked = nVerts <= 120 && !data.closed;

  const links = [];
  if (data.svg) links.push(`<a class="chip-link" href="../../${data.svg}" target="_blank">SVG Figure</a>`);
  if (data.lean) links.push(`<a class="chip-link" href="${GITHUB_REPO}/blob/main/${data.lean}" target="_blank">Lean 4</a>`);
  fileLinks.innerHTML = links.join("");

  updateGeometryFromControls();
  applyVisibility();
  setCameraPreset("iso");
}

function normalizeModelParam(raw) {
  if (!raw) return DEFAULT_MODEL;
  let id = raw.trim();
  id = id.replace(/^.*\//, "").replace(/\.json$/i, "");
  return id || DEFAULT_MODEL;
}

async function loadModel(id, updateUrl = true) {
  statusOverlay.textContent = "Loading 3D mesh\u2026";
  statusOverlay.classList.remove("hidden");
  try {
    const resp = await fetch(`./data/${encodeURIComponent(id)}.json?${DATA_VERSION}`, { cache: "no-cache" });
    if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    const data = await resp.json();
    buildSceneForData(data);
    if (modelSelect.value !== data.id) modelSelect.value = data.id;
    if (updateUrl) {
      const url = new URL(window.location.href);
      url.searchParams.set("model", data.id);
      window.history.replaceState({}, "", url);
    }
    statusOverlay.classList.add("hidden");
  } catch (err) {
    statusOverlay.textContent = `Could not load model "${id}": ${err.message}`;
  }
}

async function init() {
  try {
    statusOverlay.textContent = "Loading model list\u2026";
    const resp = await fetch(`./data/manifest.json?${DATA_VERSION}`, { cache: "no-cache" });
    if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    const manifest = await resp.json();

    const groups = new Map();
    for (const item of manifest) {
      if (!groups.has(item.group)) groups.set(item.group, []);
      groups.get(item.group).push(item);
    }
    modelSelect.innerHTML = "";
    for (const [gName, items] of groups.entries()) {
      const og = document.createElement("optgroup");
      og.label = gName;
      for (const item of items) {
        const opt = document.createElement("option");
        opt.value = item.id;
        opt.textContent = item.title;
        og.appendChild(opt);
      }
      modelSelect.appendChild(og);
    }

    const params = new URLSearchParams(window.location.search);
    const requested = normalizeModelParam(params.get("model"));
    const validIds = new Set(manifest.map((m) => m.id));
    const initialId = validIds.has(requested) ? requested : DEFAULT_MODEL;
    modelSelect.value = initialId;
    await loadModel(initialId, false);
  } catch (err) {
    statusOverlay.textContent = `Could not load model list: ${err.message}`;
  }
}

modelSelect.addEventListener("change", () => loadModel(modelSelect.value, true));
displayModeSel.addEventListener("change", applyVisibility);
colorModeSel.addEventListener("change", () => {
  if (!currentData || !solidMesh) return;
  solidMesh.geometry.setAttribute(
    "color",
    new THREE.BufferAttribute(buildFaceColors(currentData, colorModeSel.value), 3)
  );
});
heightSlider.addEventListener("input", updateGeometryFromControls);
toggleTutte.addEventListener("change", updateGeometryFromControls);
toggleRim.addEventListener("change", applyVisibility);
toggleVerts.addEventListener("change", applyVisibility);
camIso.addEventListener("click", () => setCameraPreset("iso"));
camTop.addEventListener("click", () => setCameraPreset("top"));
camSide.addEventListener("click", () => setCameraPreset("side"));
btnReset.addEventListener("click", () => {
  if (!currentData) return;
  heightSlider.value = String(currentData.default_height ?? 1.0);
  if (currentData.tutte_vertices) toggleTutte.checked = Boolean(currentData.default_tutte);
  updateGeometryFromControls();
  setCameraPreset("iso");
});
btnAutorotate.addEventListener("click", () => {
  controls.autoRotate = !controls.autoRotate;
  btnAutorotate.classList.toggle("active", controls.autoRotate);
});

init();

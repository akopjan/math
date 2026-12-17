import * as THREE from "./lib/three.module.min.js";
import { OrbitControls } from "./lib/OrbitControls.js";
import {
  MAX_TARGET_N,
  MAX_REP_1X2_N,
  chooseSpecForN,
  stepDistinctN,
  buildProceduralPolyhedron,
} from "./polyhedron_builder.js?v=5";

window.__viewerBooted = true;
const DATA_VERSION = "v=5";
const GITHUB_REPO = "https://github.com/akopjan/anti-duerer";
const QUICK_NS = [1, 2, 3, 5, 8, 13, 18, 25, 48, 72];

const PRESET_DEFAULT_N = new Map([
  ["polyhedron_n1_70v_demaine", 1],
  ["polyhedron_n2_828v", 2],
  ["polyhedron_n3_1102v", 3],
  ["polyhedron_n2_2blocks_1105v", 2],
  ["polyhedron_n3_3blocks_1657v", 3],
  ["polyhedron_p3_2x2_3304v", 12],
  ["block_1x3_827v", 2],
  ["block_2x2_1101v", 3],
  ["block_4x4_4393v", 24],
  ["cap_barish_71v", 1],
]);

const CAP_COLORS = [
  new THREE.Color(0x6b9fd4), // 0: slate blue
  new THREE.Color(0x5eb8b2), // 1: muted teal
  new THREE.Color(0x908ccf), // 2: soft indigo
  new THREE.Color(0xd9ad73), // 3: warm sand
  new THREE.Color(0xaabbd0), // 4: cool steel-slate (closing hull facets meeting at apexN)
];

const UNIFORM_COLOR = new THREE.Color(0x6b9fd4);

// DOM elements
const viewport = document.getElementById("viewport");
const nDecBtn = document.getElementById("n-dec");
const nIncBtn = document.getElementById("n-inc");
const nInput = document.getElementById("n-input");
const nPrevShapeBtn = document.getElementById("n-prev-shape");
const nNextShapeBtn = document.getElementById("n-next-shape");
const quickNRow = document.getElementById("quick-n-row");
const nBoundTag = document.getElementById("n-bound-tag");
const topologyNote = document.getElementById("topology-note");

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

// Three.js scene setup (matching edemaine/ununfoldable-convex)
const scene = new THREE.Scene();
const camera = new THREE.PerspectiveCamera(36, 1, 0.01, 100);
camera.position.set(1.95, 1.20, -1.25);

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

let barishTemplate = null;
let currentN = 2;
let currentMode = "optimal";
let preferTutte = false;
let loadToken = 0;

let currentData = null;
let solidMesh = null;
let edgeLines = null;
let rimGroup = null;
let vertMesh = null;
let lastPos = null;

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
  lastPos = null;
}

function normalizeJsonModel(raw) {
  const nVerts = raw.base_vertices.length;
  const baseFlat = new Float32Array(nVerts * 3);
  const hvecFlat = new Float32Array(nVerts * 3);
  for (let i = 0; i < nVerts; i++) {
    const b = raw.base_vertices[i];
    const h = raw.height_vectors[i];
    baseFlat[i * 3] = b[0];
    baseFlat[i * 3 + 1] = b[1];
    baseFlat[i * 3 + 2] = b[2];
    hvecFlat[i * 3] = h[0];
    hvecFlat[i * 3 + 1] = h[1];
    hvecFlat[i * 3 + 2] = h[2];
  }

  let tutteFlat = null;
  if (raw.tutte_vertices) {
    tutteFlat = new Float32Array(nVerts * 3);
    for (let i = 0; i < nVerts; i++) {
      const tv = raw.tutte_vertices[i];
      tutteFlat[i * 3] = tv[0];
      tutteFlat[i * 3 + 1] = tv[1];
      tutteFlat[i * 3 + 2] = tv[2];
    }
  }

  let tutteHvecFlat = null;
  if (raw.tutte_height_vectors) {
    tutteHvecFlat = new Float32Array(nVerts * 3);
    for (let i = 0; i < nVerts; i++) {
      const th = raw.tutte_height_vectors[i];
      tutteHvecFlat[i * 3] = th[0];
      tutteHvecFlat[i * 3 + 1] = th[1];
      tutteHvecFlat[i * 3 + 2] = th[2];
    }
  }

  const totalFaces = raw.faces.length;
  const facesFlat = new Uint32Array(totalFaces * 3);
  const seen = new Set();
  const edgeArr = [];
  for (let fi = 0; fi < totalFaces; fi++) {
    const [a, b, c] = raw.faces[fi];
    facesFlat[fi * 3] = a;
    facesFlat[fi * 3 + 1] = b;
    facesFlat[fi * 3 + 2] = c;
    for (const [u, v] of [[a, b], [b, c], [c, a]]) {
      const lo = u < v ? u : v;
      const hi = u < v ? v : u;
      const key = lo * nVerts + hi;
      if (!seen.has(key)) {
        seen.add(key);
        edgeArr.push(lo, hi);
      }
    }
  }
  const edgePairsFlat = Uint32Array.from(edgeArr);

  const rimCount = raw.rim_edges.length;
  const rimEdgesFlat = new Uint32Array(rimCount * 2);
  for (let i = 0; i < rimCount; i++) {
    rimEdgesFlat[i * 2] = raw.rim_edges[i][0];
    rimEdgesFlat[i * 2 + 1] = raw.rim_edges[i][1];
  }

  const cellSrc = raw.cell_groups || raw.face_groups;
  const blockSrc = raw.block_groups || raw.face_groups;
  const cellGroups = Uint8Array.from(cellSrc);
  const blockGroups = Uint8Array.from(blockSrc);

  let exteriorFaceCount = 0;
  if (raw.closed && raw.cell_groups) {
    for (let fi = 0; fi < totalFaces; fi++) {
      if (cellGroups[fi] === 4) exteriorFaceCount++;
    }
  }
  const cellFaceCount = totalFaces - exteriorFaceCount;

  return {
    ...raw,
    nVerts,
    F: totalFaces,
    E: edgePairsFlat.length / 2,
    cellFaceCount,
    exteriorFaceCount,
    baseFlat,
    hvecFlat,
    tutteFlat,
    tutteHvecFlat,
    facesFlat,
    edgePairsFlat,
    rimEdgesFlat,
    cellGroups,
    blockGroups,
    zNorm: Float32Array.from(raw.z_norm),
    faceMaxAngle: Float32Array.from(raw.face_max_angle),
    degrees: Uint16Array.from(raw.degrees),
  };
}

function computePositions(data, hScale, useTutte) {
  const base = useTutte && data.tutteFlat ? data.tutteFlat : data.baseFlat;
  const hvec = useTutte && data.tutteHvecFlat ? data.tutteHvecFlat : data.hvecFlat;
  const n = data.nVerts;
  const out = new Float32Array(n * 3);
  for (let i = 0; i < n; i++) {
    const i3 = i * 3;
    out[i3] = base[i3] + hScale * hvec[i3];
    out[i3 + 1] = base[i3 + 2] + hScale * hvec[i3 + 2];
    out[i3 + 2] = -(base[i3 + 1] + hScale * hvec[i3 + 1]);
  }
  return out;
}

function buildFaceColors(data, mode) {
  const faces = data.facesFlat;
  const totalFaces = data.F;
  const colors = new Float32Array(totalFaces * 9);
  for (let fi = 0; fi < totalFaces; fi++) {
    const a = faces[fi * 3];
    const b = faces[fi * 3 + 1];
    const c = faces[fi * 3 + 2];
    let col;
    if (mode === "cap") {
      const grp = data.cellGroups[fi];
      col = CAP_COLORS[grp % CAP_COLORS.length];
    } else if (mode === "block") {
      const grp = data.blockGroups[fi];
      col = CAP_COLORS[grp % CAP_COLORS.length];
    } else if (mode === "height") {
      const t = (data.zNorm[a] + data.zNorm[b] + data.zNorm[c]) / 3;
      col = heightRamp(t);
    } else if (mode === "max-angle") {
      col = angleRamp(data.faceMaxAngle[fi]);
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
  const rimFlat = data.rimEdgesFlat;
  const rimCount = rimFlat.length / 2;
  const up = new THREE.Vector3(0, 1, 0);
  const p1 = new THREE.Vector3();
  const p2 = new THREE.Vector3();
  const dir = new THREE.Vector3();
  const mid = new THREE.Vector3();
  const quat = new THREE.Quaternion();

  if (rimCount <= 24) {
    for (let i = 0; i < rimCount; i++) {
      const u = rimFlat[i * 2];
      const v = rimFlat[i * 2 + 1];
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
    const arr = attr.array;
    for (let i = 0; i < rimCount; i++) {
      const u3 = rimFlat[i * 2] * 3;
      const v3 = rimFlat[i * 2 + 1] * 3;
      const j6 = i * 6;
      arr[j6] = pos[u3];
      arr[j6 + 1] = pos[u3 + 1];
      arr[j6 + 2] = pos[u3 + 2];
      arr[j6 + 3] = pos[v3];
      arr[j6 + 4] = pos[v3 + 1];
      arr[j6 + 5] = pos[v3 + 2];
    }
    attr.needsUpdate = true;
  }
}

function ensureVertexLayer() {
  if (!currentData || vertMesh) return;
  const nVerts = currentData.nVerts;
  const col4 = new THREE.Color(0x1e3a8a);
  const col3 = new THREE.Color(0xdc2626);
  const colRim = new THREE.Color(0x0f172a);
  const nRim = currentData.n_rim ?? 3;

  if (nVerts <= 4500) {
    const rad = nVerts > 1200 ? 0.0045 : nVerts > 300 ? 0.006 : nVerts > 120 ? 0.011 : 0.015;
    const sGeo = new THREE.SphereGeometry(rad, 10, 8);
    const sMat = new THREE.MeshBasicMaterial({ color: 0xffffff });
    vertMesh = new THREE.InstancedMesh(sGeo, sMat, nVerts);
    for (let i = 0; i < nVerts; i++) {
      if (i < nRim) vertMesh.setColorAt(i, colRim);
      else if (currentData.degrees[i] === 3) vertMesh.setColorAt(i, col3);
      else vertMesh.setColorAt(i, col4);
    }
    vertMesh.instanceColor.needsUpdate = true;
  } else {
    const pGeo = new THREE.BufferGeometry();
    pGeo.setAttribute("position", new THREE.BufferAttribute(new Float32Array(nVerts * 3), 3));
    const colors = new Float32Array(nVerts * 3);
    for (let i = 0; i < nVerts; i++) {
      const col = i < nRim ? colRim : currentData.degrees[i] === 3 ? col3 : col4;
      colors[i * 3] = col.r;
      colors[i * 3 + 1] = col.g;
      colors[i * 3 + 2] = col.b;
    }
    pGeo.setAttribute("color", new THREE.BufferAttribute(colors, 3));
    const pMat = new THREE.PointsMaterial({ size: 0.018, vertexColors: true });
    vertMesh = new THREE.Points(pGeo, pMat);
  }
  modelGroup.add(vertMesh);
}

function updateVertexPositions(data, pos) {
  if (!vertMesh || !toggleVerts.checked) return;
  const nVerts = data.nVerts;
  if (vertMesh.isInstancedMesh) {
    const dummy = new THREE.Object3D();
    for (let i = 0; i < nVerts; i++) {
      dummy.position.set(pos[i * 3], pos[i * 3 + 1], pos[i * 3 + 2]);
      dummy.updateMatrix();
      vertMesh.setMatrixAt(i, dummy.matrix);
    }
    vertMesh.instanceMatrix.needsUpdate = true;
  } else {
    const pAttr = vertMesh.geometry.getAttribute("position");
    pAttr.array.set(pos);
    pAttr.needsUpdate = true;
  }
}

function updateGeometryFromControls() {
  if (!currentData || !solidMesh) return;
  const hScale = currentData.has_height_slider ? parseFloat(heightSlider.value) : 0;
  const useTutte = Boolean(currentData.tutteFlat && toggleTutte.checked);
  heightVal.textContent = `${hScale.toFixed(2)}\u00d7`;

  const pos = computePositions(currentData, hScale, useTutte);
  lastPos = pos;

  const triAttr = solidMesh.geometry.getAttribute("position");
  const tArr = triAttr.array;
  const faces = currentData.facesFlat;
  const totalFaces = currentData.F;
  for (let fi = 0; fi < totalFaces; fi++) {
    const a3 = faces[fi * 3] * 3;
    const b3 = faces[fi * 3 + 1] * 3;
    const c3 = faces[fi * 3 + 2] * 3;
    const j9 = fi * 9;
    tArr[j9] = pos[a3];
    tArr[j9 + 1] = pos[a3 + 1];
    tArr[j9 + 2] = pos[a3 + 2];
    tArr[j9 + 3] = pos[b3];
    tArr[j9 + 4] = pos[b3 + 1];
    tArr[j9 + 5] = pos[b3 + 2];
    tArr[j9 + 6] = pos[c3];
    tArr[j9 + 7] = pos[c3 + 1];
    tArr[j9 + 8] = pos[c3 + 2];
  }
  triAttr.needsUpdate = true;
  solidMesh.geometry.computeVertexNormals();

  const eAttr = edgeLines.geometry.getAttribute("position");
  const eArr = eAttr.array;
  const edgePairs = currentData.edgePairsFlat;
  const totalEdges = currentData.E;
  for (let i = 0; i < totalEdges; i++) {
    const u3 = edgePairs[i * 2] * 3;
    const v3 = edgePairs[i * 2 + 1] * 3;
    const j6 = i * 6;
    eArr[j6] = pos[u3];
    eArr[j6 + 1] = pos[u3 + 1];
    eArr[j6 + 2] = pos[u3 + 2];
    eArr[j6 + 3] = pos[v3];
    eArr[j6 + 4] = pos[v3 + 1];
    eArr[j6 + 5] = pos[v3 + 2];
  }
  eAttr.needsUpdate = true;

  updateRimCylinders(currentData, pos);
  if (toggleVerts.checked) {
    ensureVertexLayer();
    updateVertexPositions(currentData, pos);
  }
  updateHudBadge(hScale, useTutte);
}

function updateHudBadge(hScale, useTutte) {
  if (useTutte) {
    hudBadge.innerHTML =
      "<strong>Unpacked Tutte Layout</strong>" +
      (hScale > 0.01 ? ` &middot; dome ${hScale.toFixed(2)}&times;` : "");
  } else if (hScale < 0.01) {
    hudBadge.innerHTML = "<strong>Coarse Convex Hull</strong> (scale exaggerated)";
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
  if (toggleVerts.checked) {
    ensureVertexLayer();
    if (lastPos && currentData) updateVertexPositions(currentData, lastPos);
  }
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
    camera.position.set(1.95, 1.20, -1.25);
  }
  controls.update();
}

function updateTopologyNote(data) {
  let html;
  if (data.closed && data.exteriorFaceCount > 0) {
    html =
      `<strong>Closed 3D convex polyhedron (V &minus; E + F = 2):</strong> ` +
      `${data.cellFaceCount.toLocaleString()} Barish-cell faces on top + ` +
      `${data.exteriorFaceCount.toLocaleString()} gray closing facets meeting at <code>apexN</code>.`;
  } else if (data.closed) {
    html =
      `<strong>Closed 3D convex polyhedron (V &minus; E + F = 2):</strong> ` +
      `all ${data.F.toLocaleString()} triangles covering the closed surface.`;
  } else {
    html =
      `<strong>Open surface patch (without closing vertex <code>apexN</code>):</strong> ` +
      `${data.F.toLocaleString()} triangles.`;
  }

  if (data.tutteFlat) {
    if (toggleTutte.checked) {
      html +=
        `<br><strong>Unpacked via area-equalized Tutte layout:</strong> all ${data.V.toLocaleString()} vertices &amp; ` +
        `${data.F.toLocaleString()} triangles separated on the surface.`;
    } else if (data.id === "polyhedron_n1_70v_demaine") {
      html +=
        `<br>In exact coordinates, tiny cap bevels cluster into ~20 visible positions (out of 70 vertices) &mdash; ` +
        `check <strong>Unpack micro-clusters (Tutte layout)</strong> below to see all vertices.`;
    } else {
      const nCells = Math.round(data.cellFaceCount / 137);
      const macroClusters = data.macroClusterCount ?? (data.n_rim + 2 * nCells);
      html +=
        `<br>In exact 2<sup>&minus;168</sup> coordinates, 66 of 68 vertices per cell cluster within 10<sup>&minus;3</sup>&ndash;10<sup>&minus;35</sup> ` +
        `around 2 peaks (~${macroClusters.toLocaleString()} visible clusters of ${data.V.toLocaleString()} vertices) &mdash; ` +
        `check <strong>Unpack micro-clusters (Tutte layout)</strong> below to see all vertices.`;
    }
  }
  topologyNote.innerHTML = html;
}

function updateNControlsUI() {
  const maxN = currentMode === "rep_1x2" ? MAX_REP_1X2_N : MAX_TARGET_N;
  nInput.max = String(maxN);
  nInput.value = String(currentN);
  nBoundTag.textContent = `1\u2013${maxN}`;
  nDecBtn.disabled = currentN <= 1;
  nIncBtn.disabled = currentN >= maxN;

  const isProcedural =
    modelSelect.value === "auto_optimal" || modelSelect.value === "auto_rep_1x2";
  for (const btn of quickNRow.querySelectorAll("button")) {
    const qVal = Number(btn.dataset.n);
    btn.disabled = qVal > maxN;
    btn.classList.toggle("active", isProcedural && qVal === currentN);
  }

  if (currentMode === "rep_1x2") {
    nPrevShapeBtn.textContent = "\u00ab m \u2212 1";
    nNextShapeBtn.textContent = "m + 1 \u00bb";
    nPrevShapeBtn.disabled = currentN <= 1;
    nNextShapeBtn.disabled = currentN >= MAX_REP_1X2_N;
  } else {
    const prevN = stepDistinctN(currentN, -1, "optimal");
    const nextN = stepDistinctN(currentN, 1, "optimal");
    nPrevShapeBtn.textContent = `\u00ab Prev (n=${prevN})`;
    nNextShapeBtn.textContent = `Next (n=${nextN}) \u00bb`;
    nPrevShapeBtn.disabled = currentN <= 1;
    nNextShapeBtn.disabled = nextN === currentN && currentN >= MAX_TARGET_N;
  }
}

function buildSceneForData(data) {
  clearModel();
  currentData = data;

  const triGeo = new THREE.BufferGeometry();
  triGeo.setAttribute("position", new THREE.BufferAttribute(new Float32Array(data.F * 9), 3));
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
  eGeo.setAttribute("position", new THREE.BufferAttribute(new Float32Array(data.E * 6), 3));
  const eMat = new THREE.LineBasicMaterial({
    color: 0x0f172a,
    transparent: true,
    opacity: data.F > 15000 ? 0.16 : data.F > 1500 ? 0.34 : 0.78,
  });
  edgeLines = new THREE.LineSegments(eGeo, eMat);
  modelGroup.add(edgeLines);

  const rimCount = data.rimEdgesFlat.length / 2;
  rimGroup = new THREE.Group();
  if (rimCount <= 24) {
    const cylGeo = new THREE.CylinderGeometry(0.0055, 0.0055, 1, 8, 1);
    const cylMat = new THREE.MeshBasicMaterial({ color: 0x020617 });
    for (let i = 0; i < rimCount; i++) {
      rimGroup.add(new THREE.Mesh(cylGeo, cylMat));
    }
  } else {
    const rGeo = new THREE.BufferGeometry();
    rGeo.setAttribute("position", new THREE.BufferAttribute(new Float32Array(rimCount * 6), 3));
    const rMat = new THREE.LineBasicMaterial({ color: 0x020617 });
    rimGroup.add(new THREE.LineSegments(rGeo, rMat));
  }
  modelGroup.add(rimGroup);

  modelTitle.textContent = data.title;
  modelMetrics.textContent = data.metrics;
  document.title = `${data.title} \u2014 3D Viewer`;

  heightControl.style.display = data.has_height_slider ? "block" : "none";
  heightLabel.textContent = data.height_label || "Height Scale";
  heightSlider.value = String(data.default_height ?? 1.0);

  if (data.tutteFlat) {
    tutteRow.style.display = "flex";
    toggleTutte.checked = Boolean(data.default_tutte || preferTutte);
    if (toggleTutte.checked && parseFloat(heightSlider.value) < 0.01) {
      heightSlider.value = "1";
    }
  } else {
    tutteRow.style.display = "none";
    toggleTutte.checked = false;
  }

  toggleVerts.checked = data.nVerts <= 120 && !data.closed;

  const links = [];
  if (data.svg) links.push(`<a class="chip-link" href="../../${data.svg}" target="_blank">SVG Figure</a>`);
  if (data.lean) links.push(`<a class="chip-link" href="${GITHUB_REPO}/blob/main/${data.lean}" target="_blank">Lean 4</a>`);
  fileLinks.innerHTML = links.join("");

  updateTopologyNote(data);
  updateGeometryFromControls();
  applyVisibility();
  setCameraPreset("iso");
}

function syncTutteInUrl() {
  const url = new URL(window.location.href);
  if (currentData?.tutteFlat && toggleTutte.checked) url.searchParams.set("tutte", "1");
  else url.searchParams.delete("tutte");
  window.history.replaceState({}, "", url);
}

function normalizeModelParam(raw) {
  if (!raw) return null;
  let id = raw.trim();
  id = id.replace(/^.*\//, "").replace(/\.json$/i, "");
  return id || null;
}

async function fetchJson(url) {
  const resp = await fetch(url, { cache: "no-cache" });
  if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
  return resp.json();
}

async function ensureBarishTemplate() {
  if (barishTemplate) return barishTemplate;
  barishTemplate = await fetchJson(`./data/barish_template.json?${DATA_VERSION}`);
  return barishTemplate;
}

async function loadPresetModel(id, updateUrl = true) {
  const token = ++loadToken;
  statusOverlay.textContent = "Loading 3D mesh\u2026";
  statusOverlay.classList.remove("hidden");
  try {
    const raw = await fetchJson(`./data/${encodeURIComponent(id)}.json?${DATA_VERSION}`);
    if (token !== loadToken) return;
    const data = normalizeJsonModel(raw);
    buildSceneForData(data);
    if (modelSelect.value !== raw.id) modelSelect.value = raw.id;
    currentN = PRESET_DEFAULT_N.get(raw.id) ?? currentN;
    currentMode = raw.id.includes("2blocks") || raw.id.includes("3blocks") ? "rep_1x2" : "optimal";
    updateNControlsUI();
    if (updateUrl) {
      const url = new URL(window.location.href);
      url.searchParams.delete("n");
      url.searchParams.delete("mode");
      url.searchParams.set("model", raw.id);
      window.history.replaceState({}, "", url);
    }
    statusOverlay.classList.add("hidden");
  } catch (err) {
    if (token !== loadToken) return;
    statusOverlay.textContent = `Could not load model "${id}": ${err.message}`;
  }
}

async function loadProceduralN(rawN, mode = currentMode, updateUrl = true) {
  const maxN = mode === "rep_1x2" ? MAX_REP_1X2_N : MAX_TARGET_N;
  currentMode = mode === "rep_1x2" ? "rep_1x2" : "optimal";
  currentN = Math.max(1, Math.min(maxN, Math.round(Number(rawN) || 1)));

  const selectTarget = currentMode === "rep_1x2" ? "auto_rep_1x2" : "auto_optimal";
  if (modelSelect.value !== selectTarget) modelSelect.value = selectTarget;
  updateNControlsUI();

  if (currentMode === "optimal" && currentN === 1) {
    const token = ++loadToken;
    statusOverlay.textContent = "Loading n = 1 (Demaine 70v)\u2026";
    statusOverlay.classList.remove("hidden");
    try {
      const raw = await fetchJson(`./data/polyhedron_n1_70v_demaine.json?${DATA_VERSION}`);
      if (token !== loadToken) return;
      buildSceneForData(normalizeJsonModel(raw));
      if (updateUrl) {
        const url = new URL(window.location.href);
        url.searchParams.delete("model");
        url.searchParams.delete("mode");
        url.searchParams.set("n", "1");
        window.history.replaceState({}, "", url);
      }
      statusOverlay.classList.add("hidden");
    } catch (err) {
      if (token !== loadToken) return;
      statusOverlay.textContent = `Could not load n = 1 model: ${err.message}`;
    }
    return;
  }

  const token = ++loadToken;
  const spec = chooseSpecForN(currentN, currentMode);
  statusOverlay.textContent = `Building 3D polyhedron for n = ${currentN} (${spec.V.toLocaleString()}v)\u2026`;
  statusOverlay.classList.remove("hidden");

  try {
    const tmpl = await ensureBarishTemplate();
    if (token !== loadToken) return;
    // Yield one frame so the loading overlay renders cleanly on heavy meshes (n >= 48)
    await new Promise((resolve) => requestAnimationFrame(resolve));
    if (token !== loadToken) return;
    const data = buildProceduralPolyhedron(currentN, tmpl, currentMode);
    buildSceneForData(data);
    updateNControlsUI();
    if (updateUrl) {
      const url = new URL(window.location.href);
      url.searchParams.delete("model");
      url.searchParams.set("n", String(currentN));
      if (currentMode === "rep_1x2") url.searchParams.set("mode", "rep_1x2");
      else url.searchParams.delete("mode");
      window.history.replaceState({}, "", url);
    }
    statusOverlay.classList.add("hidden");
  } catch (err) {
    if (token !== loadToken) return;
    statusOverlay.textContent = `Could not build n = ${currentN}: ${err.message}`;
  }
}

function buildQuickChips() {
  quickNRow.innerHTML = "";
  for (const val of QUICK_NS) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "quick-n-btn";
    btn.dataset.n = String(val);
    btn.textContent = String(val);
    btn.addEventListener("click", () => loadProceduralN(val, currentMode, true));
    quickNRow.appendChild(btn);
  }
}

async function init() {
  try {
    buildQuickChips();
    statusOverlay.textContent = "Loading model list\u2026";
    const manifest = await fetchJson(`./data/manifest.json?${DATA_VERSION}`);

    modelSelect.innerHTML = "";
    const autoGroup = document.createElement("optgroup");
    autoGroup.label = "Procedural Closed 3D Polyhedron (by n)";
    const optOptimal = document.createElement("option");
    optOptimal.value = "auto_optimal";
    optOptimal.textContent = "Optimal Lean Bound vertexBudget(n)";
    autoGroup.appendChild(optOptimal);
    const optRep = document.createElement("option");
    optRep.value = "auto_rep_1x2";
    optRep.textContent = "Sphere-Replicated m = n \u00d7 (1\u00d72) Blocks (n \u2264 30)";
    autoGroup.appendChild(optRep);
    modelSelect.appendChild(autoGroup);

    const groups = new Map();
    for (const item of manifest) {
      if (!groups.has(item.group)) groups.set(item.group, []);
      groups.get(item.group).push(item);
    }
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
    const nParam = params.get("n");
    const modeParam = params.get("mode") === "rep_1x2" ? "rep_1x2" : "optimal";
    if (params.get("tutte") === "1") preferTutte = true;
    const requestedModel = normalizeModelParam(params.get("model"));
    const validIds = new Set(manifest.map((m) => m.id));

    if (nParam !== null) {
      await loadProceduralN(parseInt(nParam, 10) || 2, modeParam, false);
    } else if (requestedModel === "auto_optimal") {
      await loadProceduralN(2, "optimal", false);
    } else if (requestedModel === "auto_rep_1x2") {
      await loadProceduralN(2, "rep_1x2", false);
    } else if (requestedModel && validIds.has(requestedModel)) {
      modelSelect.value = requestedModel;
      await loadPresetModel(requestedModel, false);
    } else {
      await loadProceduralN(2, "optimal", false);
    }
  } catch (err) {
    statusOverlay.textContent = `Could not load model list: ${err.message}`;
  }
}

nDecBtn.addEventListener("click", () => loadProceduralN(currentN - 1, currentMode, true));
nIncBtn.addEventListener("click", () => loadProceduralN(currentN + 1, currentMode, true));
nPrevShapeBtn.addEventListener("click", () => {
  loadProceduralN(stepDistinctN(currentN, -1, currentMode), currentMode, true);
});
nNextShapeBtn.addEventListener("click", () => {
  loadProceduralN(stepDistinctN(currentN, 1, currentMode), currentMode, true);
});
nInput.addEventListener("change", () => {
  loadProceduralN(parseInt(nInput.value, 10) || 1, currentMode, true);
});
nInput.addEventListener("keydown", (e) => {
  if (e.key === "Enter") {
    e.preventDefault();
    loadProceduralN(parseInt(nInput.value, 10) || 1, currentMode, true);
  }
});

modelSelect.addEventListener("change", () => {
  const val = modelSelect.value;
  if (val === "auto_optimal") loadProceduralN(currentN, "optimal", true);
  else if (val === "auto_rep_1x2") loadProceduralN(Math.min(currentN, MAX_REP_1X2_N), "rep_1x2", true);
  else loadPresetModel(val, true);
});

displayModeSel.addEventListener("change", applyVisibility);
colorModeSel.addEventListener("change", () => {
  if (!currentData || !solidMesh) return;
  solidMesh.geometry.setAttribute(
    "color",
    new THREE.BufferAttribute(buildFaceColors(currentData, colorModeSel.value), 3)
  );
});
heightSlider.addEventListener("input", updateGeometryFromControls);
toggleTutte.addEventListener("change", () => {
  preferTutte = toggleTutte.checked;
  if (toggleTutte.checked && currentData && parseFloat(heightSlider.value) < 0.01) {
    heightSlider.value = "1";
  }
  if (currentData) updateTopologyNote(currentData);
  updateGeometryFromControls();
  syncTutteInUrl();
});
toggleRim.addEventListener("change", applyVisibility);
toggleVerts.addEventListener("change", applyVisibility);
camIso.addEventListener("click", () => setCameraPreset("iso"));
camTop.addEventListener("click", () => setCameraPreset("top"));
camSide.addEventListener("click", () => setCameraPreset("side"));
btnReset.addEventListener("click", () => {
  if (!currentData) return;
  heightSlider.value = String(currentData.default_height ?? 1.0);
  if (currentData.tutteFlat) {
    toggleTutte.checked = Boolean(currentData.default_tutte);
    preferTutte = Boolean(currentData.default_tutte);
    updateTopologyNote(currentData);
    syncTutteInUrl();
  }
  updateGeometryFromControls();
  setCameraPreset("iso");
});
btnAutorotate.addEventListener("click", () => {
  controls.autoRotate = !controls.autoRotate;
  btnAutorotate.classList.toggle("active", controls.autoRotate);
});

init();

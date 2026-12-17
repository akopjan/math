/**
 * Procedural generator for certified 3D Anti-Durer convex polyhedra (n >= 2)
 * matching Challenge.lean's vertexBudget(n) and Sphere-Replicated 1x2 blocks.
 */

export const MAX_TARGET_N = 240;
export const MAX_REP_1X2_N = 30;

export const RECTANGLE_SPECS = [
  { w: 1, h: 2, gain: 1, v: 552, cells: 8, coarseEdges: 15, lean: "AntiDurer/RectangleBound.lean" },
  { w: 1, h: 3, gain: 2, v: 827, cells: 12, coarseEdges: 22, lean: "AntiDurer/RectangleBound.lean" },
  { w: 2, h: 2, gain: 4, v: 1101, cells: 16, coarseEdges: 28, lean: "AntiDurer/RectangleBound.lean" },
  { w: 2, h: 3, gain: 7, v: 1650, cells: 24, coarseEdges: 39, lean: "AntiDurer/RectangleBound.lean" },
  { w: 2, h: 4, gain: 10, v: 2199, cells: 32, coarseEdges: 50, lean: "AntiDurer/RectangleBound.lean" },
  { w: 3, h: 3, gain: 12, v: 2473, cells: 36, coarseEdges: 60, lean: "AntiDurer/RectangleBound.lean" },
  { w: 3, h: 4, gain: 17, v: 3296, cells: 48, coarseEdges: 79, lean: "AntiDurer/RectangleBound.lean" },
  { w: 4, h: 4, gain: 24, v: 4393, cells: 64, coarseEdges: 104, lean: "AntiDurer/Patch64.lean" },
];

function bestRectangleRaw(n) {
  let best = null;
  let bestV = Infinity;
  let bestGain = -1;
  for (const spec of RECTANGLE_SPECS) {
    const m = Math.ceil(n / spec.gain);
    const V = spec.v * m + 1;
    if (V < bestV || (V === bestV && spec.gain > bestGain)) {
      bestV = V;
      bestGain = spec.gain;
      best = { spec, m, V };
    }
  }
  return best;
}

export function chooseSpecForN(rawN, mode = "optimal") {
  const maxN = mode === "rep_1x2" ? MAX_REP_1X2_N : MAX_TARGET_N;
  const n = Math.max(1, Math.min(maxN, Math.round(Number(rawN) || 1)));

  if (mode === "optimal" && n === 1) {
    return {
      n: 1,
      mode: "tet70",
      V: 70,
      F: 136,
      minK: 2,
      nMin: 1,
      nMax: 1,
      lean: "Durer/Champions/Tet70ZeroDeg3.lean",
    };
  }

  if (mode === "rep_1x2") {
    const spec = RECTANGLE_SPECS[0];
    const m = n;
    const V = spec.v * m + 1;
    return {
      n,
      mode: "rep_1x2",
      w: spec.w,
      h: spec.h,
      gain: spec.gain,
      m,
      cellsPerBlock: spec.cells,
      coarseEdgesPerBlock: spec.coarseEdges,
      V,
      minK: spec.gain * m + 1,
      nMin: n,
      nMax: n,
      lean: spec.lean,
    };
  }

  const chosen = bestRectangleRaw(n);
  const { spec, m, V } = chosen;
  let nMin = n;
  let nMax = n;
  while (nMin > 2) {
    const prev = bestRectangleRaw(nMin - 1);
    if (prev.spec === spec && prev.m === m) nMin--;
    else break;
  }
  while (nMax < MAX_TARGET_N) {
    const next = bestRectangleRaw(nMax + 1);
    if (next.spec === spec && next.m === m) nMax++;
    else break;
  }

  return {
    n,
    mode: "optimal",
    w: spec.w,
    h: spec.h,
    gain: spec.gain,
    m,
    cellsPerBlock: spec.cells,
    coarseEdgesPerBlock: spec.coarseEdges,
    V,
    minK: spec.gain * m + 1,
    nMin,
    nMax,
    lean: m === 1 && spec.w === 4 && spec.h === 4 ? "AntiDurer/Patch64.lean" : "AntiDurer/RectangleBound.lean",
  };
}

export function stepDistinctN(rawN, dir, mode = "optimal") {
  const maxN = mode === "rep_1x2" ? MAX_REP_1X2_N : MAX_TARGET_N;
  const n = Math.max(1, Math.min(maxN, Math.round(Number(rawN) || 1)));
  if (mode === "rep_1x2") {
    return Math.max(1, Math.min(MAX_REP_1X2_N, n + (dir >= 0 ? 1 : -1)));
  }
  const spec = chooseSpecForN(n, "optimal");
  if (dir >= 0) {
    return Math.min(MAX_TARGET_N, spec.nMax + 1);
  }
  if (spec.nMin <= 2) return 1;
  const prevSpec = chooseSpecForN(spec.nMin - 1, "optimal");
  return prevSpec.nMin;
}

function vsub(a, b) {
  return [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
}

function vadd(a, b) {
  return [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
}

function vscale(s, a) {
  return [s * a[0], s * a[1], s * a[2]];
}

function vdot(a, b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

function vcross(a, b) {
  return [
    a[1] * b[2] - a[2] * b[1],
    a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0],
  ];
}

function vnorm2(a) {
  return vdot(a, a);
}

function vnorm(a) {
  return Math.sqrt(vnorm2(a));
}

function vunit(a) {
  const len = vnorm(a);
  if (len === 0) throw new Error("Zero-length vector");
  return [a[0] / len, a[1] / len, a[2] / len];
}

function sig(u, v) {
  const d = 1.0 + u * u + v * v;
  return [(2.0 * u) / d, (2.0 * v) / d, (1.0 - u * u - v * v) / d];
}

function rotateY(a, x) {
  const c = (1.0 - a * a) / (1.0 + a * a);
  const s = (2.0 * a) / (1.0 + a * a);
  return [c * x[0] + s * x[2], x[1], -s * x[0] + c * x[2]];
}

function pole(a) {
  return [(2.0 * a) / (1.0 + a * a), 0.0, (1.0 - a * a) / (1.0 + a * a)];
}

function placed(a, t, x) {
  const r = rotateY(a, [x[0], x[1], t * x[2]]);
  const p = pole(a);
  return [p[0] + t * r[0], p[1] + t * r[1], p[2] + t * r[2]];
}

function sqCorner(i, j, k) {
  const m = ((k % 4) + 4) % 4;
  if (m === 0) return [i, j];
  if (m === 1) return [i + 1, j];
  if (m === 2) return [i + 1, j + 1];
  return [i, j + 1];
}

export function paramsForBlock(w, h, m) {
  const maxDim = Math.max(w, h);
  let hh = Math.min(0.18, 0.52 / maxDim);
  if (m === 1) {
    if (w === 1 && h === 3) hh = 0.16;
    return { hh, aList: [0.0], tParam: 0.55, reliefRatio: 0.06 };
  }
  if (m === 2 && w === 1 && h === 2) {
    return { hh: 0.18, aList: [0.36, -0.36], tParam: 0.50, reliefRatio: 0.05 };
  }
  if (m === 3 && w === 1 && h === 2) {
    return { hh: 0.17, aList: [0.44, 0.0, -0.44], tParam: 0.48, reliefRatio: 0.05 };
  }
  const span = Math.min(0.82, 0.22 * (m - 1));
  const aList = [];
  for (let i = 0; i < m; i++) {
    aList.push(span - (2.0 * span * i) / (m - 1));
  }
  const da = (2.0 * span) / (m - 1);
  const minAng = (2.0 * da) / (1.0 + span * span);
  const blockWidth = hh * w;
  const tParam = Math.min(0.48, (0.36 * minAng) / Math.max(blockWidth, 0.1));
  const reliefRatio = m > 4 ? 0.04 : 0.048;
  return { hh, aList, tParam, reliefRatio };
}

function buildBlockCoarse(w, h, hh, dd, aParam, tParam) {
  const pts = [];
  const latIdx = new Int32Array((w + 1) * (h + 1));
  const stride = h + 1;

  for (let i = 0; i <= w; i++) {
    for (let j = 0; j <= h; j++) {
      const u = hh * (i - 0.5 * w);
      const v = hh * (j - 0.5 * h);
      latIdx[i * stride + j] = pts.length;
      pts.push(placed(aParam, tParam, sig(u, v)));
    }
  }

  const cenIdx = new Int32Array(w * h);
  for (let i = 0; i < w; i++) {
    for (let j = 0; j < h; j++) {
      const u = hh * (i + 0.5 - 0.5 * w);
      const v = hh * (j + 0.5 - 0.5 * h);
      cenIdx[i * h + j] = pts.length;
      pts.push(placed(aParam, tParam, vscale(1.0 - dd, sig(u, v))));
    }
  }

  const cells = [];
  const edgeMap = new Map();
  const addCoarseEdge = (u, v) => {
    const lo = u < v ? u : v;
    const hi = u < v ? v : u;
    const key = lo * 16384 + hi;
    if (!edgeMap.has(key)) edgeMap.set(key, [lo, hi]);
  };

  for (let i = 0; i < w; i++) {
    for (let j = 0; j < h; j++) {
      const cid = cenIdx[i * h + j];
      for (let k = 0; k < 4; k++) {
        const [ci1, cj1] = sqCorner(i, j, k);
        const [ci2, cj2] = sqCorner(i, j, k + 1);
        const c1 = latIdx[ci1 * stride + cj1];
        const c2 = latIdx[ci2 * stride + cj2];
        const p0 = pts[cid];
        const p1 = pts[c1];
        const p2 = pts[c2];
        const tri =
          vdot(vcross(vsub(p1, p0), vsub(p2, p0)), p0) < 0
            ? [cid, c2, c1]
            : [cid, c1, c2];
        cells.push({ tri, i, j, k });
        addCoarseEdge(cid, c1);
        addCoarseEdge(cid, c2);
        addCoarseEdge(c1, c2);
      }
    }
  }

  return { pts, cells, coarseEdges: Array.from(edgeMap.values()) };
}

export function convexHull3D(pts) {
  const n = pts.length;
  if (n < 4) throw new Error("Need at least 4 points for 3D convex hull");

  let i0 = 0;
  for (let i = 1; i < n; i++) {
    const a = pts[i];
    const b = pts[i0];
    if (a[0] < b[0] || (a[0] === b[0] && (a[1] < b[1] || (a[1] === b[1] && a[2] < b[2])))) {
      i0 = i;
    }
  }

  let i1 = i0;
  let maxD2 = -1;
  for (let i = 0; i < n; i++) {
    const d2 = vnorm2(vsub(pts[i], pts[i0]));
    if (d2 > maxD2) {
      maxD2 = d2;
      i1 = i;
    }
  }

  const d01 = vsub(pts[i1], pts[i0]);
  let i2 = i0;
  let maxArea2 = -1;
  for (let i = 0; i < n; i++) {
    const a2 = vnorm2(vcross(d01, vsub(pts[i], pts[i0])));
    if (a2 > maxArea2) {
      maxArea2 = a2;
      i2 = i;
    }
  }

  const n012 = vcross(d01, vsub(pts[i2], pts[i0]));
  let i3 = i0;
  let maxVol = -1;
  for (let i = 0; i < n; i++) {
    const vol = Math.abs(vdot(n012, vsub(pts[i], pts[i0])));
    if (vol > maxVol) {
      maxVol = vol;
      i3 = i;
    }
  }

  const inside = [
    0.25 * (pts[i0][0] + pts[i1][0] + pts[i2][0] + pts[i3][0]),
    0.25 * (pts[i0][1] + pts[i1][1] + pts[i2][1] + pts[i3][1]),
    0.25 * (pts[i0][2] + pts[i1][2] + pts[i2][2] + pts[i3][2]),
  ];

  const orientFace = (a, b, c) => {
    const pa = pts[a];
    const pb = pts[b];
    const pc = pts[c];
    let cr = vcross(vsub(pb, pa), vsub(pc, pa));
    const cent = [
      (pa[0] + pb[0] + pc[0]) / 3.0,
      (pa[1] + pb[1] + pc[1]) / 3.0,
      (pa[2] + pb[2] + pc[2]) / 3.0,
    ];
    if (vdot(cr, vsub(cent, inside)) < 0) {
      const tmp = b;
      b = c;
      c = tmp;
      cr = vscale(-1.0, cr);
    }
    const nu = vunit(cr);
    return {
      a,
      b,
      c,
      nx: nu[0],
      ny: nu[1],
      nz: nu[2],
      dOff: vdot(nu, pa),
    };
  };

  let faces = [
    orientFace(i0, i1, i2),
    orientFace(i0, i1, i3),
    orientFace(i0, i2, i3),
    orientFace(i1, i2, i3),
  ];

  for (let p = 0; p < n; p++) {
    if (p === i0 || p === i1 || p === i2 || p === i3) continue;
    const pt = pts[p];
    const px = pt[0];
    const py = pt[1];
    const pz = pt[2];

    const vis = [];
    const keep = [];
    for (let fi = 0; fi < faces.length; fi++) {
      const f = faces[fi];
      if (f.nx * px + f.ny * py + f.nz * pz - f.dOff > 1e-11) {
        vis.push(f);
      } else {
        keep.push(f);
      }
    }
    if (vis.length === 0) continue;

    const dirSet = new Set();
    const dirList = [];
    for (let vi = 0; vi < vis.length; vi++) {
      const f = vis[vi];
      const edges = [
        [f.a, f.b],
        [f.b, f.c],
        [f.c, f.a],
      ];
      for (let ei = 0; ei < 3; ei++) {
        const u = edges[ei][0];
        const v = edges[ei][1];
        dirSet.add(u * 16384 + v);
        dirList.push([u, v]);
      }
    }
    for (let ei = 0; ei < dirList.length; ei++) {
      const u = dirList[ei][0];
      const v = dirList[ei][1];
      if (!dirSet.has(v * 16384 + u)) {
        keep.push(orientFace(u, v, p));
      }
    }
    faces = keep;
  }

  return faces.map((f) => [f.a, f.b, f.c]);
}

function triSortKey(a, b, c) {
  let x = a;
  let y = b;
  let z = c;
  if (x > y) {
    const t = x;
    x = y;
    y = t;
  }
  if (y > z) {
    const t = y;
    y = z;
    z = t;
  }
  if (x > y) {
    const t = x;
    x = y;
    y = t;
  }
  return `${x},${y},${z}`;
}

function ensureTemplateCache(template) {
  if (template._cached) return template._cached;
  const hs = template.hs;
  let minH = Infinity;
  let maxH = -Infinity;
  for (let i = 0; i < hs.length; i++) {
    if (hs[i] < minH) minH = hs[i];
    if (hs[i] > maxH) maxH = hs[i];
  }
  const sp = maxH - minH || 1.0;
  const zNormTmpl = new Float32Array(hs.length);
  for (let i = 0; i < hs.length; i++) {
    const u = Math.max(0.0, Math.min(1.0, (hs[i] - minH) / sp));
    zNormTmpl[i] = Math.pow(u, 0.75);
  }

  const internalEdges = [];
  const seen = new Set();
  for (const [a, b, c] of template.faces) {
    for (const [u, v] of [[a, b], [b, c], [c, a]]) {
      const lo = u < v ? u : v;
      const hi = u < v ? v : u;
      if (lo < 3 && hi < 3) continue; // Coarse cell rim edge, added from hull
      const key = lo * 128 + hi;
      if (!seen.has(key)) {
        seen.add(key);
        internalEdges.push([lo, hi]);
      }
    }
  }

  template._cached = { zNormTmpl, internalEdges };
  return template._cached;
}

function maxTriAngleDeg(ax, ay, az, bx, by, bz, cx, cy, cz) {
  const abx = bx - ax, aby = by - ay, abz = bz - az;
  const acx = cx - ax, acy = cy - ay, acz = cz - az;
  const bcx = cx - bx, bcy = cy - by, bcz = cz - bz;
  const lab = Math.hypot(abx, aby, abz);
  const lac = Math.hypot(acx, acy, acz);
  const lbc = Math.hypot(bcx, bcy, bcz);
  if (Math.min(lab, lac, lbc) < 1e-12) return 60.0;
  const rad2deg = 180.0 / Math.PI;
  const cos0 = Math.max(-1.0, Math.min(1.0, (abx * acx + aby * acy + abz * acz) / (lab * lac)));
  const cos1 = Math.max(-1.0, Math.min(1.0, (-abx * bcx - aby * bcy - abz * bcz) / (lab * lbc)));
  const a0 = Math.acos(cos0) * rad2deg;
  const a1 = Math.acos(cos1) * rad2deg;
  const a2 = 180.0 - a0 - a1;
  return Math.max(a0, a1, a2);
}

export function buildProceduralPolyhedron(rawN, template, mode = "optimal") {
  const spec = chooseSpecForN(rawN, mode);
  if (spec.mode === "tet70") {
    throw new Error("n = 1 uses tet70 preset JSON");
  }

  const { w, h, m, V, minK, gain } = spec;
  const { hh, aList, tParam, reliefRatio } = paramsForBlock(w, h, m);
  const dd = 0.42 * hh * hh;

  const allCoarsePts = [];
  const allCells = [];
  const rimEdges = [];

  for (let bi = 0; bi < aList.length; bi++) {
    const blk = buildBlockCoarse(w, h, hh, dd, aList[bi], tParam);
    const off = allCoarsePts.length;
    for (let i = 0; i < blk.pts.length; i++) allCoarsePts.push(blk.pts[i]);
    for (let i = 0; i < blk.cells.length; i++) {
      const c = blk.cells[i];
      allCells.push({
        tri: [c.tri[0] + off, c.tri[1] + off, c.tri[2] + off],
        bi,
        ci: c.i,
        cj: c.j,
        ck: c.k,
      });
    }
    for (let i = 0; i < blk.coarseEdges.length; i++) {
      rimEdges.push([blk.coarseEdges[i][0] + off, blk.coarseEdges[i][1] + off]);
    }
  }

  const apexIdx = allCoarsePts.length;
  allCoarsePts.push(placed(aList[0], tParam, [0.0, 0.6, -0.8]));

  const hullTris = convexHull3D(allCoarsePts);
  const cellKeySet = new Set();
  for (let i = 0; i < allCells.length; i++) {
    const [a, b, c] = allCells[i].tri;
    cellKeySet.add(triSortKey(a, b, c));
  }

  const exteriorTris = [];
  const hullEdgeMap = new Map();
  const nCoarse = allCoarsePts.length;
  for (let i = 0; i < hullTris.length; i++) {
    const [a, b, c] = hullTris[i];
    if (!cellKeySet.has(triSortKey(a, b, c))) {
      exteriorTris.push([a, b, c]);
    }
    for (const [u, v] of [[a, b], [b, c], [c, a]]) {
      const lo = u < v ? u : v;
      const hi = u < v ? v : u;
      const key = lo * nCoarse + hi;
      if (!hullEdgeMap.has(key)) hullEdgeMap.set(key, [lo, hi]);
    }
  }

  const { zNormTmpl, internalEdges } = ensureTemplateCache(template);
  const tmplPts2 = template.pts2;
  const tmplHs = template.hs;
  const tmplTutte2 = template.tutte_pts2;
  const tmplTutteHs = template.tutte_hs;
  const hasTutte = Boolean(tmplTutte2 && tmplTutteHs);
  const tmplFaces = template.faces;

  const totalVerts = nCoarse + allCells.length * 68;
  const exteriorFaceCount = exteriorTris.length;
  const cellFaceCount = allCells.length * 137;
  const totalFaces = exteriorFaceCount + cellFaceCount;
  const coarseHullEdges = Array.from(hullEdgeMap.values());
  const totalEdges = coarseHullEdges.length + allCells.length * internalEdges.length;

  const baseFlat = new Float32Array(totalVerts * 3);
  const hvecFlat = new Float32Array(totalVerts * 3);
  const tutteFlat = hasTutte ? new Float32Array(totalVerts * 3) : null;
  const tutteHvecFlat = hasTutte ? new Float32Array(totalVerts * 3) : null;
  const zNorm = new Float32Array(totalVerts);
  const degrees = new Uint16Array(totalVerts);

  for (let i = 0; i < nCoarse; i++) {
    const p = allCoarsePts[i];
    baseFlat[i * 3] = p[0];
    baseFlat[i * 3 + 1] = p[1];
    baseFlat[i * 3 + 2] = p[2];
    if (tutteFlat) {
      tutteFlat[i * 3] = p[0];
      tutteFlat[i * 3 + 1] = p[1];
      tutteFlat[i * 3 + 2] = p[2];
    }
  }

  const facesFlat = new Uint32Array(totalFaces * 3);
  const cellGroups = new Uint8Array(totalFaces);
  const blockGroups = new Uint8Array(totalFaces);

  for (let fi = 0; fi < exteriorFaceCount; fi++) {
    const [a, b, c] = exteriorTris[fi];
    facesFlat[fi * 3] = a;
    facesFlat[fi * 3 + 1] = b;
    facesFlat[fi * 3 + 2] = c;
    cellGroups[fi] = 4;
    blockGroups[fi] = 4;
  }

  const edgePairsFlat = new Uint32Array(totalEdges * 2);
  let eCursor = 0;
  for (let i = 0; i < coarseHullEdges.length; i++) {
    const u = coarseHullEdges[i][0];
    const v = coarseHullEdges[i][1];
    edgePairsFlat[eCursor * 2] = u;
    edgePairsFlat[eCursor * 2 + 1] = v;
    eCursor++;
  }

  const singleBlock = m === 1;
  const blockPalette = m === 3 ? [0, 1, 3] : [0, 1, 2, 3];
  let vCursor = nCoarse;
  let fCursor = exteriorFaceCount;
  const localMap = new Int32Array(71);

  for (let cellIdx = 0; cellIdx < allCells.length; cellIdx++) {
    const cell = allCells[cellIdx];
    const [i0, i1, i2] = cell.tri;
    const p0 = allCoarsePts[i0];
    const p1 = allCoarsePts[i1];
    const p2 = allCoarsePts[i2];
    const a1 = vsub(p1, p0);
    const a2 = vsub(p2, p0);
    const nrm = vunit(vcross(a1, a2));
    const edgeScale = 0.5 * (vnorm(a1) + vnorm(a2));

    localMap[0] = i0;
    localMap[1] = i1;
    localMap[2] = i2;

    for (let tIdx = 3; tIdx < 71; tIdx++) {
      const tx = tmplPts2[tIdx][0];
      const ty = tmplPts2[tIdx][1];
      const th = tmplHs[tIdx];
      const hMag = reliefRatio * edgeScale * th;
      const gIdx = vCursor++;
      baseFlat[gIdx * 3] = p0[0] + tx * a1[0] + ty * a2[0];
      baseFlat[gIdx * 3 + 1] = p0[1] + tx * a1[1] + ty * a2[1];
      baseFlat[gIdx * 3 + 2] = p0[2] + tx * a1[2] + ty * a2[2];
      hvecFlat[gIdx * 3] = hMag * nrm[0];
      hvecFlat[gIdx * 3 + 1] = hMag * nrm[1];
      hvecFlat[gIdx * 3 + 2] = hMag * nrm[2];
      if (tutteFlat && tutteHvecFlat) {
        const ux = tmplTutte2[tIdx][0];
        const uy = tmplTutte2[tIdx][1];
        const uhMag = reliefRatio * edgeScale * tmplTutteHs[tIdx];
        tutteFlat[gIdx * 3] = p0[0] + ux * a1[0] + uy * a2[0];
        tutteFlat[gIdx * 3 + 1] = p0[1] + ux * a1[1] + uy * a2[1];
        tutteFlat[gIdx * 3 + 2] = p0[2] + ux * a1[2] + uy * a2[2];
        tutteHvecFlat[gIdx * 3] = uhMag * nrm[0];
        tutteHvecFlat[gIdx * 3 + 1] = uhMag * nrm[1];
        tutteHvecFlat[gIdx * 3 + 2] = uhMag * nrm[2];
      }
      zNorm[gIdx] = zNormTmpl[tIdx];
      localMap[tIdx] = gIdx;
    }

    const cGrp = (2 * (cell.ci + cell.cj) + cell.ck) % 4;
    const bGrp = singleBlock ? cGrp : blockPalette[cell.bi % blockPalette.length];

    for (let tf = 0; tf < 137; tf++) {
      const face = tmplFaces[tf];
      facesFlat[fCursor * 3] = localMap[face[0]];
      facesFlat[fCursor * 3 + 1] = localMap[face[1]];
      facesFlat[fCursor * 3 + 2] = localMap[face[2]];
      cellGroups[fCursor] = cGrp;
      blockGroups[fCursor] = bGrp;
      fCursor++;
    }

    for (let ei = 0; ei < internalEdges.length; ei++) {
      const u = localMap[internalEdges[ei][0]];
      const v = localMap[internalEdges[ei][1]];
      edgePairsFlat[eCursor * 2] = u;
      edgePairsFlat[eCursor * 2 + 1] = v;
      eCursor++;
    }
  }

  for (let i = 0; i < totalEdges; i++) {
    degrees[edgePairsFlat[i * 2]]++;
    degrees[edgePairsFlat[i * 2 + 1]]++;
  }

  // Center at 3D bounding-box midpoint and normalize radius to 1
  let minX = Infinity, maxX = -Infinity;
  let minY = Infinity, maxY = -Infinity;
  let minZ = Infinity, maxZ = -Infinity;
  for (let i = 0; i < totalVerts; i++) {
    const x = baseFlat[i * 3];
    const y = baseFlat[i * 3 + 1];
    const z = baseFlat[i * 3 + 2];
    if (x < minX) minX = x;
    if (x > maxX) maxX = x;
    if (y < minY) minY = y;
    if (y > maxY) maxY = y;
    if (z < minZ) minZ = z;
    if (z > maxZ) maxZ = z;
  }
  const cx = 0.5 * (minX + maxX);
  const cy = 0.5 * (minY + maxY);
  const cz = 0.5 * (minZ + maxZ);

  let maxR2 = 0;
  for (let i = 0; i < totalVerts; i++) {
    const x = baseFlat[i * 3] - cx;
    const y = baseFlat[i * 3 + 1] - cy;
    const z = baseFlat[i * 3 + 2] - cz;
    baseFlat[i * 3] = x;
    baseFlat[i * 3 + 1] = y;
    baseFlat[i * 3 + 2] = z;
    const r2 = x * x + y * y + z * z;
    if (r2 > maxR2) maxR2 = r2;
    if (tutteFlat) {
      tutteFlat[i * 3] -= cx;
      tutteFlat[i * 3 + 1] -= cy;
      tutteFlat[i * 3 + 2] -= cz;
    }
  }
  const invRad = 1.0 / (Math.sqrt(maxR2) || 1.0);
  for (let i = 0; i < totalVerts * 3; i++) {
    baseFlat[i] *= invRad;
    hvecFlat[i] *= invRad;
    if (tutteFlat && tutteHvecFlat) {
      tutteFlat[i] *= invRad;
      tutteHvecFlat[i] *= invRad;
    }
  }

  const faceMaxAngle = new Float32Array(totalFaces);
  for (let fi = 0; fi < totalFaces; fi++) {
    const a = facesFlat[fi * 3];
    const b = facesFlat[fi * 3 + 1];
    const c = facesFlat[fi * 3 + 2];
    faceMaxAngle[fi] = maxTriAngleDeg(
      baseFlat[a * 3] + hvecFlat[a * 3],
      baseFlat[a * 3 + 1] + hvecFlat[a * 3 + 1],
      baseFlat[a * 3 + 2] + hvecFlat[a * 3 + 2],
      baseFlat[b * 3] + hvecFlat[b * 3],
      baseFlat[b * 3 + 1] + hvecFlat[b * 3 + 1],
      baseFlat[b * 3 + 2] + hvecFlat[b * 3 + 2],
      baseFlat[c * 3] + hvecFlat[c * 3],
      baseFlat[c * 3 + 1] + hvecFlat[c * 3 + 1],
      baseFlat[c * 3 + 2] + hvecFlat[c * 3 + 2]
    );
  }

  const rimEdgesFlat = new Uint32Array(rimEdges.length * 2);
  for (let i = 0; i < rimEdges.length; i++) {
    rimEdgesFlat[i * 2] = rimEdges[i][0];
    rimEdgesFlat[i * 2 + 1] = rimEdges[i][1];
  }

  let svg = null;
  if (mode === "optimal") {
    if (w === 1 && h === 3 && m === 1) svg = "figures/examples/polyhedron_n2_828v.svg";
    else if (w === 2 && h === 2 && m === 1) svg = "figures/examples/polyhedron_n3_1102v.svg";
    else if (w === 4 && h === 4 && m === 1) svg = "figures/protected_blocks.svg";
  } else if (mode === "rep_1x2") {
    if (m === 2) svg = "figures/examples/polyhedron_n2_2blocks_1105v.svg";
    else if (m === 3) svg = "figures/examples/polyhedron_n3_3blocks_1657v.svg";
  }

  const rangeTag = spec.nMin === spec.nMax ? `n = ${spec.n}` : `n = ${spec.n} (covers ${spec.nMin}\u2013${spec.nMax})`;
  const title =
    mode === "rep_1x2"
      ? `n = ${spec.n}: ${m} \u00d7 (1\u00d72) Replicated Blocks (${V.toLocaleString()}v, K \u2265 ${minK})`
      : `${rangeTag}: ${m === 1 ? "" : `${m} \u00d7 `}${w}\u00d7${h} Block${m > 1 ? "s" : ""} + apexN (${V.toLocaleString()}v, K \u2265 ${minK})`;
  const metrics =
    `V = ${V.toLocaleString()} rational vertices \u00b7 F = ${totalFaces.toLocaleString()} faces ` +
    `(${allCells.length} Barish cells + ${exteriorFaceCount} closing facets) \u00b7 gain \u03b4 = ${gain}\u00d7${m} = ${gain * m} \u00b7 K(P) \u2265 ${minK}`;

  return {
    id: mode === "rep_1x2" ? `rep_1x2_n${spec.n}` : `optimal_n${spec.n}`,
    closed: true,
    has_height_slider: true,
    height_label: "Cell Dome Relief",
    default_height: 1.0,
    n_rim: nCoarse,
    apex_idx: apexIdx,
    nVerts: totalVerts,
    V,
    F: totalFaces,
    E: totalEdges,
    cellFaceCount,
    exteriorFaceCount,
    macroClusterCount: nCoarse + 2 * allCells.length,
    title,
    metrics,
    svg,
    lean: spec.lean,
    spec,
    cam_iso: m === 1 ? [1.95, 1.20, -1.25] : [0.50, 1.28, -2.35],
    baseFlat,
    hvecFlat,
    tutteFlat,
    tutteHvecFlat,
    facesFlat,
    edgePairsFlat,
    rimEdgesFlat,
    cellGroups,
    blockGroups,
    zNorm,
    faceMaxAngle,
    degrees,
  };
}

#!/usr/bin/env python3
"""
Generate Demaine-style multi-panel SVG figures in figures/examples/ showcasing
the Anti-Durer convex polyhedra for n = 2, n = 3 (both minimum-vertex
rectangular witnesses and sphere-replicated multi-block witnesses), and n = 1
(Demaine's 70-vertex Tet70ZeroDeg3).

Usage:
  python3 figures/render_example_figures.py
  python3 figures/render_example_figures.py --png-dir /tmp/previews   # macOS Retina PNGs
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import re
import struct
import zlib

REPO_ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = REPO_ROOT / "figures" / "examples"

# Demaine palette & color ramps (edemaine/ununfoldable-convex/figures/render_example_figures.py)
CAP_BASE_COLORS = [
    (0.42, 0.65, 0.86),  # 0: slate blue (#6b9fd4)
    (0.36, 0.74, 0.72),  # 1: muted teal (#5eb8b2)
    (0.58, 0.56, 0.82),  # 2: soft indigo (#908ccf)
    (0.85, 0.68, 0.45),  # 3: warm sand (#d9ad73)
    (0.84, 0.88, 0.93),  # 4: cool pearl-slate (exterior closing hull facets)
]

HEIGHT_STOPS = [
    (0.00, (248 / 255.0, 250 / 255.0, 252 / 255.0)),  # #f8fafc
    (0.25, (224 / 255.0, 242 / 255.0, 254 / 255.0)),  # #e0f2fe
    (0.50, (125 / 255.0, 211 / 255.0, 252 / 255.0)),  # #7dd3fc
    (0.75, (2 / 255.0, 132 / 255.0, 199 / 255.0)),    # #0284c7
    (1.00, (7 / 255.0, 89 / 255.0, 133 / 255.0)),     # #075985
]


# ---------------------------------------------------------------------------
# Basic 3D vector helpers (pure Python)
# ---------------------------------------------------------------------------

def vadd(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def vsub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def vscale(s, a):
    return (s * a[0], s * a[1], s * a[2])


def vdot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def vcross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def vnorm2(a):
    return a[0] * a[0] + a[1] * a[1] + a[2] * a[2]


def vnorm(a):
    return math.sqrt(vnorm2(a))


def vunit(a):
    l = vnorm(a)
    if l < 1e-30:
        return (0.0, 0.0, 0.0)
    return (a[0] / l, a[1] / l, a[2] / l)


def lerp_rgb(c0, c1, t):
    t = max(0.0, min(1.0, t))
    return (
        c0[0] + (c1[0] - c0[0]) * t,
        c0[1] + (c1[1] - c0[1]) * t,
        c0[2] + (c1[2] - c0[2]) * t,
    )


def height_cmap(t):
    t = max(0.0, min(1.0, t))
    for i in range(len(HEIGHT_STOPS) - 1):
        t0, c0 = HEIGHT_STOPS[i]
        t1, c1 = HEIGHT_STOPS[i + 1]
        if t <= t1:
            return lerp_rgb(c0, c1, (t - t0) / max(t1 - t0, 1e-12))
    return HEIGHT_STOPS[-1][1]


def rgb_hex(c):
    r = max(0, min(255, int(round(c[0] * 255))))
    g = max(0, min(255, int(round(c[1] * 255))))
    b = max(0, min(255, int(round(c[2] * 255))))
    return f"#{r:02x}{g:02x}{b:02x}"


def parse_hex_color(s):
    s = s.lstrip("#")
    return (int(s[0:2], 16) / 255.0, int(s[2:4], 16) / 255.0, int(s[4:6], 16) / 255.0)


# ---------------------------------------------------------------------------
# Lean Data Parsers
# ---------------------------------------------------------------------------

def parse_barish_template():
    """Parse 71 vertices and 137 triangles from FlatDurer/Coordinates.lean."""
    text = (REPO_ROOT / "FlatDurer" / "Coordinates.lean").read_text(encoding="utf-8")
    t_start = text.index("def templateTable")
    t_end = text.index("def templateBirth")
    table_blk = text[t_start:t_end]
    rows = re.findall(
        r"\(\s*(0x[0-9a-fA-F]+),\s*(0x[0-9a-fA-F]+),\s*(0x[0-9a-fA-F]+)\s*\)",
        table_blk,
    )
    assert len(rows) == 71, f"Expected 71 template rows, got {len(rows)}"

    denom_p = 1 << 168
    denom_z = 1 << 296
    pts2 = []
    hs = []
    for hx, hy, hh in rows:
        pts2.append((
            float(Fraction(int(hx, 16), denom_p)),
            float(Fraction(int(hy, 16), denom_p)),
        ))
        hs.append(float(Fraction(int(hh, 16), denom_z)))

    f_start = text.index("def templateFaces")
    f_end = text.index("def solidTable")
    faces_blk = text[f_start:f_end]
    f_raw = re.findall(r"\(\s*(\d+),\s*(\d+),\s*(\d+)\s*\)", faces_blk)
    faces = [(int(a), int(b), int(c)) for (a, b, c) in f_raw]
    assert len(faces) == 137, f"Expected 137 template faces, got {len(faces)}"
    return pts2, hs, faces


def _parse_match_ints(blk: str) -> dict[int, int]:
    out = {}
    for m in re.finditer(r"\|\s*(\d+)\s*=>\s*⟨(\d+),", blk):
        out[int(m.group(1))] = int(m.group(2))
    return out


def parse_tet70():
    """Parse Demaine's 70v/136f Tet70ZeroDeg3 directly from Lean files."""
    poly_text = (REPO_ROOT / "Durer" / "Champions" / "Tet70ZeroDeg3" / "PolyCert.lean").read_text(encoding="utf-8")
    strong_text = (REPO_ROOT / "Durer" / "Champions" / "Tet70ZeroDeg3" / "Strong" / "Data.lean").read_text(encoding="utf-8")

    def extract_def(src: str, name: str) -> str:
        idx = src.index(f"def {name}")
        nxt = src.find("@[expose] def ", idx + 10)
        return src[idx:] if nxt == -1 else src[idx:nxt]

    ur_blk = extract_def(poly_text, "uR")
    ur_m = re.search(
        r"\(\((-?\d+),\s*(\d+)\),\s*\((-?\d+),\s*(\d+)\),\s*\((-?\d+),\s*(\d+)\)\)",
        ur_blk,
    )
    assert ur_m is not None
    u_vec = (
        float(Fraction(int(ur_m.group(1)), int(ur_m.group(2)))),
        float(Fraction(int(ur_m.group(3)), int(ur_m.group(4)))),
        float(Fraction(int(ur_m.group(5)), int(ur_m.group(6)))),
    )

    pts0_blk = extract_def(poly_text, "pts0R")
    pts0 = {}
    for m in re.finditer(
        r"\|\s*(\d+)\s*=>\s*\(\((-?\d+),\s*(\d+)\),\s*\((-?\d+),\s*(\d+)\),\s*\((-?\d+),\s*(\d+)\)\)",
        pts0_blk,
    ):
        j = int(m.group(1))
        pts0[j] = (
            float(Fraction(int(m.group(2)), int(m.group(3)))),
            float(Fraction(int(m.group(4)), int(m.group(5)))),
            float(Fraction(int(m.group(6)), int(m.group(7)))),
        )
    assert len(pts0) == 70, f"Expected 70 pts0R entries, got {len(pts0)}"

    rho_perm = _parse_match_ints(extract_def(poly_text, "rhoPerm"))
    vmap0 = _parse_match_ints(extract_def(poly_text, "vmap0"))
    assert len(rho_perm) == 70 and len(vmap0) == 28

    cap0z_blk = extract_def(poly_text, "cap0Z")
    cap0z = [0.0] * 70
    for m in re.finditer(r"\|\s*(\d+)\s*=>\s*\((-?\d+),\s*(\d+)\)", cap0z_blk):
        cap0z[int(m.group(1))] = float(Fraction(int(m.group(2)), int(m.group(3))))

    cap2_blk = extract_def(poly_text, "cap2Tris")
    cap2_tris = [
        (int(a), int(b), int(c))
        for (a, b, c) in re.findall(r"\(\s*(\d+),\s*(\d+),\s*(\d+)\s*\)", cap2_blk)
    ]
    assert len(cap2_tris) == 17

    capfaces_idx = strong_text.index("def capFacesList")
    capfaces_end = strong_text.index("def capIntEdgesList")
    capfaces_blk = strong_text[capfaces_idx:capfaces_end]
    strong_tris = [
        (int(a), int(b), int(c))
        for (a, b, c) in re.findall(r"\(\s*(\d+),\s*(\d+),\s*(\d+)\s*\)", capfaces_blk)
    ]
    assert len(strong_tris) == 51

    c0 = [(vmap0[a], vmap0[b], vmap0[c]) for (a, b, c) in strong_tris]
    c1 = [(rho_perm[a], rho_perm[b], rho_perm[c]) for (a, b, c) in c0]
    c2 = list(cap2_tris)
    c3 = [(rho_perm[a], rho_perm[b], rho_perm[c]) for (a, b, c) in c2]
    all_tris = c0 + c1 + c2 + c3
    face_groups = [0] * 51 + [1] * 51 + [2] * 17 + [3] * 17
    assert len(all_tris) == 136

    de = set()
    adj = [set() for _ in range(70)]
    for a, b, c in all_tris:
        for u, v in ((a, b), (b, c), (c, a)):
            de.add((u, v))
            adj[u].add(v)
            adj[v].add(u)
    assert all((v, u) in de for (u, v) in de), "Tet70 surface not closed!"
    degs = [len(s) for s in adj]
    assert min(degs) == 4, f"Expected min deg 4, got {min(degs)}"

    un2 = vnorm2(u_vec)
    e3 = (0.0, 0.0, 1.0)
    rho_e3 = tuple(2.0 * vdot(u_vec, e3) / un2 * u_vec[i] - e3[i] for i in range(3))

    pts0_list = [pts0[i] for i in range(70)]
    dome_vecs_raw = [
        tuple(cap0z[j] * e3[k] + cap0z[rho_perm[j]] * rho_e3[k] for k in range(3))
        for j in range(70)
    ]

    # Demaine's waist-expansion transform (render_example_figures.py lines 918-932)
    p0, p1, p2, p3 = pts0_list[0], pts0_list[1], pts0_list[2], pts0_list[3]
    mid = vscale(0.5, vadd(p0, p3))
    ex = vsub(p3, p0)
    d_len = vnorm(ex)
    ex = vunit(ex)
    v12 = vsub(p2, p1)
    ey = vunit(vsub(v12, vscale(vdot(v12, ex), ex)))
    ez = vcross(ex, ey)

    def to_spindle(p):
        q = vsub(p, mid)
        return (
            vdot(q, ex) / (0.5 * d_len),
            vdot(q, ey) / (0.5 * d_len),
            vdot(q, ez) / (0.5 * d_len),
        )

    def dir_to_spindle(d):
        return (
            vdot(d, ex) / (0.5 * d_len),
            vdot(d, ey) / (0.5 * d_len),
            vdot(d, ez) / (0.5 * d_len),
        )

    q_base = [to_spindle(p) for p in pts0_list]
    yspan = max(p[1] for p in q_base) - min(p[1] for p in q_base)
    zspan = max(p[2] for p in q_base) - min(p[2] for p in q_base)
    scale_yz = 0.42 / max(yspan, zspan, 1e-12)
    q_expanded = [(p[0], p[1] * scale_yz, p[2] * scale_yz) for p in q_base]

    h_spindle = [dir_to_spindle(d) for d in dome_vecs_raw]
    h_scaled = [(d[0], d[1] * scale_yz, d[2] * scale_yz) for d in h_spindle]
    max_h = max(vnorm(d) for d in h_scaled) or 1.0
    h_norm = [vscale(0.015 / max_h, d) for d in h_scaled]

    strong_z = [cap0z[vmap0[i]] for i in range(28)]

    # Weak Cap 2 local complex (11 distinct vertices: rim 0,1,3 + interior 54..61; 17 triangles)
    weak_rim = [0, 1, 3]
    weak_int = sorted({v for tri in cap2_tris for v in tri} - set(weak_rim))
    weak_verts = weak_rim + weak_int
    assert len(weak_verts) == 11, f"Expected 11 vertices in Weak Cap 2, got {len(weak_verts)}"
    wmap = {gv: lv for lv, gv in enumerate(weak_verts)}
    wq = [pts0_list[gv] for gv in weak_verts]
    wnrm = vunit(vcross(vsub(wq[1], wq[0]), vsub(wq[2], wq[0])))
    if vdot(wnrm, vsub(pts0_list[2], wq[0])) > 0:
        wnrm = vscale(-1.0, wnrm)
    weak_z = [vdot(vsub(p, wq[0]), wnrm) for p in wq]
    weak_faces = []
    for ga, gb, gc in cap2_tris:
        la, lb, lc = wmap[ga], wmap[gb], wmap[gc]
        if vdot(vcross(vsub(wq[lb], wq[la]), vsub(wq[lc], wq[la])), wnrm) < 0:
            weak_faces.append((la, lc, lb))
        else:
            weak_faces.append((la, lb, lc))

    return {
        "pts0": pts0_list,
        "q_expanded": q_expanded,
        "h_norm": h_norm,
        "faces": all_tris,
        "face_groups": face_groups,
        "rim_edges": [(i, j) for i in range(4) for j in range(i + 1, 4)],
        "degrees": degs,
        "strong_faces": strong_tris,
        "strong_z": strong_z,
        "weak_faces": weak_faces,
        "weak_z": weak_z,
    }


# ---------------------------------------------------------------------------
# Crossing-free Tutte Spring Embedding (pure Python Gaussian elimination)
# ---------------------------------------------------------------------------

def extract_boundary_cycle(faces: list[tuple[int, int, int]]) -> list[int]:
    de = set()
    for f in faces:
        k = len(f)
        for i in range(k):
            de.add((f[i], f[(i + 1) % k]))
    nxt = {u: v for (u, v) in de if (v, u) not in de}
    start = min(nxt)
    cyc = [start]
    while nxt[cyc[-1]] != start:
        cyc.append(nxt[cyc[-1]])
    return cyc


def vertex_degrees(n: int, faces: list[tuple[int, int, int]]) -> list[int]:
    adj = [set() for _ in range(n)]
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)):
            adj[u].add(v)
            adj[v].add(u)
    return [len(s) for s in adj]


def _solve_linear(A: list[list[float]], b: list[float]) -> list[float]:
    m = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(M[r][col]))
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        diag = M[col][col]
        assert abs(diag) > 1e-14, "Singular Tutte Laplacian"
        inv = 1.0 / diag
        for j in range(col, m + 1):
            M[col][j] *= inv
        for r in range(m):
            if r != col and abs(M[r][col]) > 1e-18:
                f = M[r][col]
                for j in range(col, m + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][m] for i in range(m)]


def tutte_embedding(n: int, faces: list[tuple[int, int, int]]) -> list[tuple[float, float]]:
    cyc = extract_boundary_cycle(faces)
    n_rim = len(cyc)
    rim_set = set(cyc)
    adj = [set() for _ in range(n)]
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)):
            adj[u].add(v)
            adj[v].add(u)

    pos = [(0.0, 0.0)] * n
    if n_rim == 3:
        angles = [math.radians(210), math.radians(330), math.radians(90)]
    else:
        offset = math.pi / 2.0
        angles = [offset + 2.0 * math.pi * k / n_rim for k in range(n_rim)]
    for k, v in enumerate(cyc):
        pos[v] = (math.cos(angles[k]), math.sin(angles[k]))

    interior = [v for v in range(n) if v not in rim_set]
    m = len(interior)
    if m == 0:
        return pos
    idx_map = {v: i for i, v in enumerate(interior)}
    A = [[0.0] * m for _ in range(m)]
    bx = [0.0] * m
    by = [0.0] * m
    for v, i in idx_map.items():
        nbrs = adj[v]
        A[i][i] = float(len(nbrs))
        for u in nbrs:
            if u in idx_map:
                A[i][idx_map[u]] -= 1.0
            else:
                bx[i] += pos[u][0]
                by[i] += pos[u][1]
    sx = _solve_linear(A, bx)
    sy = _solve_linear(A, by)
    for v, i in idx_map.items():
        pos[v] = (sx[i], sy[i])

    areas = []
    for a, b, c in faces:
        xa, ya = pos[a]
        xb, yb = pos[b]
        xc, yc = pos[c]
        areas.append((xb - xa) * (yc - ya) - (yb - ya) * (xc - xa))
    pos_cnt = sum(1 for ar in areas if ar > 1e-12)
    neg_cnt = sum(1 for ar in areas if ar < -1e-12)
    assert pos_cnt == len(faces) or neg_cnt == len(faces), (
        f"Tutte embedding degenerate/flipped: pos={pos_cnt}, neg={neg_cnt}, total={len(faces)}"
    )
    return pos


# ---------------------------------------------------------------------------
# Pure-Python Incremental 3D Convex Hull
# ---------------------------------------------------------------------------

def convex_hull_3d(pts: list[tuple[float, float, float]]) -> list[tuple[int, int, int]]:
    """Compute exact 3D convex hull triangles of pts with outward orientation."""
    n = len(pts)
    assert n >= 4
    i0 = min(range(n), key=lambda i: (pts[i][0], pts[i][1], pts[i][2]))
    i1 = max(range(n), key=lambda i: vnorm2(vsub(pts[i], pts[i0])))
    d01 = vsub(pts[i1], pts[i0])
    i2 = max(range(n), key=lambda i: vnorm2(vcross(d01, vsub(pts[i], pts[i0]))))
    n012 = vcross(d01, vsub(pts[i2], pts[i0]))
    i3 = max(range(n), key=lambda i: abs(vdot(n012, vsub(pts[i], pts[i0]))))

    tet = (i0, i1, i2, i3)
    inside = (
        0.25 * (pts[i0][0] + pts[i1][0] + pts[i2][0] + pts[i3][0]),
        0.25 * (pts[i0][1] + pts[i1][1] + pts[i2][1] + pts[i3][1]),
        0.25 * (pts[i0][2] + pts[i1][2] + pts[i2][2] + pts[i3][2]),
    )

    def orient_face(a: int, b: int, c: int):
        pa, pb, pc = pts[a], pts[b], pts[c]
        cr = vcross(vsub(pb, pa), vsub(pc, pa))
        cent = ((pa[0] + pb[0] + pc[0]) / 3.0, (pa[1] + pb[1] + pc[1]) / 3.0, (pa[2] + pb[2] + pc[2]) / 3.0)
        if vdot(cr, vsub(cent, inside)) < 0:
            b, c = c, b
            cr = vscale(-1.0, cr)
        nu = vunit(cr)
        return (a, b, c, nu, vdot(nu, pts[a]))

    faces = [
        orient_face(i0, i1, i2),
        orient_face(i0, i1, i3),
        orient_face(i0, i2, i3),
        orient_face(i1, i2, i3),
    ]

    used_init = set(tet)
    for p in range(n):
        if p in used_init:
            continue
        pt = pts[p]
        vis = []
        keep = []
        for f in faces:
            if vdot(f[3], pt) - f[4] > 1e-11:
                vis.append(f)
            else:
                keep.append(f)
        if not vis:
            continue
        vis_edges = set()
        for a, b, c, _, _ in vis:
            vis_edges.add((a, b))
            vis_edges.add((b, c))
            vis_edges.add((c, a))
        for u, v in vis_edges:
            if (v, u) not in vis_edges:
                keep.append(orient_face(u, v, p))
        faces = keep

    tri_list = [(a, b, c) for (a, b, c, _, _) in faces]

    de = set()
    for a, b, c in tri_list:
        de.add((a, b))
        de.add((b, c))
        de.add((c, a))
    assert all((v, u) in de for (u, v) in de), "3D convex hull is not closed!"

    for a, b, c, nu, d_off in faces:
        max_viol = max(vdot(nu, pts[k]) - d_off for k in range(n) if k not in (a, b, c))
        assert max_viol < 1e-9, f"Convexity check failed: violation={max_viol}"

    return tri_list


# ---------------------------------------------------------------------------
# Exact Anti-Durer Geometry Builder
# ---------------------------------------------------------------------------

def sig(u: float, v: float) -> tuple[float, float, float]:
    d = 1.0 + u * u + v * v
    return (2.0 * u / d, 2.0 * v / d, (1.0 - u * u - v * v) / d)


def rot_cos(a: float) -> float:
    return (1.0 - a * a) / (1.0 + a * a)


def rot_sin(a: float) -> float:
    return 2.0 * a / (1.0 + a * a)


def rotate_y(a: float, x: tuple[float, float, float]) -> tuple[float, float, float]:
    c = rot_cos(a)
    s = rot_sin(a)
    return (c * x[0] + s * x[2], x[1], -s * x[0] + c * x[2])


def pole(a: float) -> tuple[float, float, float]:
    return (rot_sin(a), 0.0, rot_cos(a))


def squeeze_z(t: float, x: tuple[float, float, float]) -> tuple[float, float, float]:
    return (x[0], x[1], t * x[2])


def placed(a: float, t: float, x: tuple[float, float, float]) -> tuple[float, float, float]:
    return vadd(pole(a), vscale(t, rotate_y(a, squeeze_z(t, x))))


def sq_corner(i: int, j: int, k: int) -> tuple[int, int]:
    m = k % 4
    if m == 0:
        return (i, j)
    if m == 1:
        return (i + 1, j)
    if m == 2:
        return (i + 1, j + 1)
    return (i, j + 1)


def build_block_coarse(
    w: int,
    h_rect: int,
    hh: float,
    dd: float,
    a_param: float | None = None,
    t_param: float | None = None,
) -> dict:
    pts: list[tuple[float, float, float]] = []
    lat_idx: dict[tuple[int, int], int] = {}
    cen_idx: dict[tuple[int, int], int] = {}

    def xform(pt: tuple[float, float, float]) -> tuple[float, float, float]:
        if a_param is None or t_param is None:
            return pt
        return placed(a_param, t_param, pt)

    for i in range(w + 1):
        for j in range(h_rect + 1):
            u = hh * (i - 0.5 * w)
            v = hh * (j - 0.5 * h_rect)
            lat_idx[(i, j)] = len(pts)
            pts.append(xform(sig(u, v)))

    for i in range(w):
        for j in range(h_rect):
            u = hh * (i + 0.5 - 0.5 * w)
            v = hh * (j + 0.5 - 0.5 * h_rect)
            cen_idx[(i, j)] = len(pts)
            pts.append(xform(vscale(1.0 - dd, sig(u, v))))

    cells = []
    coarse_edges = set()
    for i in range(w):
        for j in range(h_rect):
            cid = cen_idx[(i, j)]
            for k in range(4):
                c1 = lat_idx[sq_corner(i, j, k)]
                c2 = lat_idx[sq_corner(i, j, k + 1)]
                p0, p1, p2 = pts[cid], pts[c1], pts[c2]
                if vdot(vcross(vsub(p1, p0), vsub(p2, p0)), p0) < 0:
                    tri = (cid, c2, c1)
                else:
                    tri = (cid, c1, c2)
                cells.append((tri, i, j, k))
                coarse_edges.add((min(cid, c1), max(cid, c1)))
                coarse_edges.add((min(cid, c2), max(cid, c2)))
                coarse_edges.add((min(c1, c2), max(c1, c2)))

    expected_c = 4 * w * h_rect
    expected_e = 6 * w * h_rect + w + h_rect
    assert len(cells) == expected_c
    assert len(coarse_edges) == expected_e
    return {
        "pts": pts,
        "cells": cells,
        "coarse_edges": coarse_edges,
    }


def subdivide_cells_with_barish(
    base_pts: list[tuple[float, float, float]],
    cells: list[tuple],
    tmpl_pts2: list[tuple[float, float]],
    tmpl_hs: list[float],
    tmpl_faces: list[tuple[int, int, int]],
    primary_color_fn,
    relief_ratio: float,
    extra_faces: list[tuple[int, int, int]] | None = None,
    extra_group: int = 4,
):
    pts_base = list(base_pts)
    hvecs = [(0.0, 0.0, 0.0)] * len(base_pts)
    zvals = [0.0] * len(base_pts)
    faces: list[tuple[int, int, int]] = []
    face_groups: list[int] = []
    fallback_nrms: list[tuple[float, float, float]] = []

    if extra_faces:
        # Interior reference point strictly inside the coarse convex hull
        c_ref = (
            sum(p[0] for p in base_pts) / len(base_pts),
            sum(p[1] for p in base_pts) / len(base_pts),
            sum(p[2] for p in base_pts) / len(base_pts),
        )
        for a, b, c in extra_faces:
            faces.append((a, b, c))
            face_groups.append(extra_group)
            pa, pb, pc = base_pts[a], base_pts[b], base_pts[c]
            nrm = vunit(vcross(vsub(pb, pa), vsub(pc, pa)))
            cent = ((pa[0] + pb[0] + pc[0]) / 3.0, (pa[1] + pb[1] + pc[1]) / 3.0, (pa[2] + pb[2] + pc[2]) / 3.0)
            if vdot(nrm, vsub(cent, c_ref)) < 0:
                nrm = vscale(-1.0, nrm)
            fallback_nrms.append(nrm)

    for cell in cells:
        tri = cell[0]
        i0, i1, i2 = tri
        p0, p1, p2 = base_pts[i0], base_pts[i1], base_pts[i2]
        a1 = vsub(p1, p0)
        a2 = vsub(p2, p0)
        nrm = vunit(vcross(a1, a2))
        edge_scale = 0.5 * (vnorm(a1) + vnorm(a2))

        local_map = [i0, i1, i2]
        for t_idx in range(3, 71):
            tx, ty = tmpl_pts2[t_idx]
            th = tmpl_hs[t_idx]
            b_pt = (
                p0[0] + tx * a1[0] + ty * a2[0],
                p0[1] + tx * a1[1] + ty * a2[1],
                p0[2] + tx * a1[2] + ty * a2[2],
            )
            hv = vscale(relief_ratio * edge_scale * th, nrm)
            g_idx = len(pts_base)
            pts_base.append(b_pt)
            hvecs.append(hv)
            zvals.append(th)
            local_map.append(g_idx)

        grp = primary_color_fn(cell)
        for fa, fb, fc in tmpl_faces:
            faces.append((local_map[fa], local_map[fb], local_map[fc]))
            face_groups.append(grp)
            fallback_nrms.append(nrm)

    pts_lifted = [vadd(pts_base[i], hvecs[i]) for i in range(len(pts_base))]
    return {
        "pts_base": pts_base,
        "hvecs": hvecs,
        "pts_lifted": pts_lifted,
        "zvals": zvals,
        "faces": faces,
        "face_groups": face_groups,
        "fallback_nrms": fallback_nrms,
    }


def build_closed_anti_durer_polyhedron(
    w: int,
    h_rect: int,
    hh: float,
    a_list: list[float],
    t_param: float,
    tmpl_pts2,
    tmpl_hs,
    tmpl_faces,
    relief_ratio: float = 0.055,
):
    """
    Build a closed, convex-hull-certified Anti-Durer polyhedron using m = len(a_list)
    replicated w x h_rect rectangular blocks plus the single auxiliary apexN point.
    """
    dd = 0.42 * (hh ** 2)
    all_coarse_pts: list[tuple[float, float, float]] = []
    all_cells = []  # (tri, block_id, ci, cj, ck)
    coarse_edges: set[tuple[int, int]] = set()

    for bi, av in enumerate(a_list):
        blk = build_block_coarse(w, h_rect, hh, dd, a_param=av, t_param=t_param)
        off = len(all_coarse_pts)
        all_coarse_pts.extend(blk["pts"])
        for (c0, c1, c2), ci, cj, ck in blk["cells"]:
            all_cells.append(((c0 + off, c1 + off, c2 + off), bi, ci, cj, ck))
        for u, v in blk["coarse_edges"]:
            coarse_edges.add((u + off, v + off))

    apex_n = (0.0, 0.6, -0.8)
    ext_idx = len(all_coarse_pts)
    all_coarse_pts.append(placed(a_list[0], t_param, apex_n))

    hull_tris = convex_hull_3d(all_coarse_pts)
    hull_set = {frozenset(tri) for tri in hull_tris}

    cell_sets = {frozenset(cell[0]) for cell in all_cells}
    missing = [cell[0] for cell in all_cells if frozenset(cell[0]) not in hull_set]
    assert not missing, f"{len(missing)} coarse cell triangles missing from convex hull!"

    exterior_tris = [tri for tri in hull_tris if frozenset(tri) not in cell_sets]
    assert any(ext_idx in tri for tri in exterior_tris), "apexN not on convex hull!"

    single_block = len(a_list) == 1
    block_palette = [0, 1, 3] if len(a_list) == 3 else [0, 1, 2, 3]

    def color_fn(cell):
        _, bi, ci, cj, ck = cell
        if single_block:
            return (2 * (ci + cj) + ck) % 4
        return block_palette[bi % len(block_palette)]

    mesh = subdivide_cells_with_barish(
        all_coarse_pts,
        all_cells,
        tmpl_pts2,
        tmpl_hs,
        tmpl_faces,
        color_fn,
        relief_ratio=relief_ratio,
        extra_faces=exterior_tris,
        extra_group=4,
    )

    cell_color_groups = [4] * len(exterior_tris)
    block_color_groups = [4] * len(exterior_tris)
    for _, bi, ci, cj, ck in all_cells:
        cell_color_groups.extend([(2 * (ci + cj) + ck) % 4] * 137)
        block_color_groups.extend([block_palette[bi % len(block_palette)]] * 137)

    return {
        "coarse_pts": all_coarse_pts,
        "coarse_cells": all_cells,
        "exterior_tris": exterior_tris,
        "coarse_edges": coarse_edges,
        "ext_idx": ext_idx,
        "mesh": mesh,
        "cell_color_groups": cell_color_groups,
        "block_color_groups": block_color_groups,
        "w": w,
        "h_rect": h_rect,
        "m": len(a_list),
    }


def build_protected_block_mesh(w: int, h_rect: int, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio: float = 0.095):
    hh = 0.16 if (w == 1 and h_rect == 3) else (0.18 if w <= 2 else 0.11)
    dd = 0.42 * (hh ** 2)
    blk = build_block_coarse(w, h_rect, hh, dd)
    mesh = subdivide_cells_with_barish(
        blk["pts"],
        blk["cells"],
        tmpl_pts2,
        tmpl_hs,
        tmpl_faces,
        lambda cell: (2 * (cell[1] + cell[2]) + cell[3]) % 4,
        relief_ratio=relief_ratio,
        extra_faces=None,
    )
    return {
        "coarse_pts": blk["pts"],
        "coarse_cells": blk["cells"],
        "coarse_edges": blk["coarse_edges"],
        "mesh": mesh,
    }


# ---------------------------------------------------------------------------
# Dual SVG (+ optional CoreGraphics/CoreText PNG) Canvas
# ---------------------------------------------------------------------------

class DualCanvas:
    def __init__(self, width: int, height: int, scale: int = 2):
        self.w = width
        self.h = height
        self.scale = scale
        self.cmds: list[tuple] = []
        self.fill_rect(0, 0, width, height, (1.0, 1.0, 1.0), 1.0)

    def fill_rect(self, x: float, y: float, w: float, h: float, rgb, alpha: float = 1.0, stroke_rgb=None, stroke_w: float = 0.0, rx: float = 0.0):
        self.cmds.append(("rect", x, y, w, h, rgb, alpha, stroke_rgb, stroke_w, rx))

    def polygon(self, pts: list[tuple[float, float]], fill_rgb, fill_alpha: float = 1.0, stroke_rgb=(0.06, 0.09, 0.16), stroke_alpha: float = 0.5, stroke_w: float = 0.4):
        self.cmds.append(("poly", pts, fill_rgb, fill_alpha, stroke_rgb, stroke_alpha, stroke_w))

    def line(self, x1: float, y1: float, x2: float, y2: float, rgb=(0.06, 0.09, 0.16), alpha: float = 1.0, width: float = 1.0):
        self.cmds.append(("line", x1, y1, x2, y2, rgb, alpha, width))

    def circle(self, cx: float, cy: float, r: float, fill_rgb, fill_alpha: float = 1.0, stroke_rgb=None, stroke_alpha: float = 1.0, stroke_w: float = 0.0):
        self.cmds.append(("circle", cx, cy, r, fill_rgb, fill_alpha, stroke_rgb, stroke_alpha, stroke_w))

    def text(self, x: float, y: float, s: str, size: float = 12.0, bold: bool = False, rgb=(0.06, 0.09, 0.16), align: str = "middle"):
        self.cmds.append(("text", x, y, s, size, bold, rgb, align))

    def save_svg(self, path: Path) -> None:
        lines = [
            '<?xml version="1.0" encoding="UTF-8"?>',
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}" height="{self.h}" viewBox="0 0 {self.w} {self.h}">',
            '  <style>',
            '    text { font-family: -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif; }',
            '  </style>',
        ]
        for cmd in self.cmds:
            kind = cmd[0]
            if kind == "rect":
                _, x, y, w, h, rgb, alpha, srgb, sw, rx = cmd
                st = f' stroke="{rgb_hex(srgb)}" stroke-width="{sw:.2f}"' if srgb else ""
                rx_attr = f' rx="{rx:.1f}" ry="{rx:.1f}"' if rx > 0 else ""
                op = f' fill-opacity="{alpha:.3f}"' if alpha < 0.999 else ""
                lines.append(f'  <rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}"{rx_attr} fill="{rgb_hex(rgb)}"{op}{st}/>')
            elif kind == "poly":
                _, pts, frgb, fa, srgb, sa, sw = cmd
                pstr = " ".join(f"{px:.2f},{py:.2f}" for (px, py) in pts)
                op = f' fill-opacity="{fa:.3f}"' if fa < 0.999 else ""
                if srgb and sw > 0:
                    sop = f' stroke-opacity="{sa:.3f}"' if sa < 0.999 else ""
                    lines.append(f'  <polygon points="{pstr}" fill="{rgb_hex(frgb)}"{op} stroke="{rgb_hex(srgb)}"{sop} stroke-width="{sw:.2f}" stroke-linejoin="round"/>')
                else:
                    lines.append(f'  <polygon points="{pstr}" fill="{rgb_hex(frgb)}"{op}/>')
            elif kind == "line":
                _, x1, y1, x2, y2, rgb, alpha, lw = cmd
                op = f' stroke-opacity="{alpha:.3f}"' if alpha < 0.999 else ""
                lines.append(f'  <line x1="{x1:.2f}" y1="{y1:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" stroke="{rgb_hex(rgb)}"{op} stroke-width="{lw:.2f}" stroke-linecap="round"/>')
            elif kind == "circle":
                _, cx, cy, r, frgb, fa, srgb, sa, sw = cmd
                op = f' fill-opacity="{fa:.3f}"' if fa < 0.999 else ""
                st = f' stroke="{rgb_hex(srgb)}" stroke-opacity="{sa:.3f}" stroke-width="{sw:.2f}"' if (srgb and sw > 0) else ""
                lines.append(f'  <circle cx="{cx:.2f}" cy="{cy:.2f}" r="{r:.2f}" fill="{rgb_hex(frgb)}"{op}{st}/>')
            elif kind == "text":
                _, x, y, s, size, bold, rgb, align = cmd
                esc = s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
                anchor = "middle" if align == "middle" else ("end" if align == "end" else "start")
                fw = ' font-weight="700"' if bold else ' font-weight="400"'
                lines.append(f'  <text x="{x:.2f}" y="{y:.2f}" font-size="{size:.2f}"{fw} text-anchor="{anchor}" fill="{rgb_hex(rgb)}">{esc}</text>')
        lines.append("</svg>\n")
        path.write_text("\n".join(lines), encoding="utf-8")

    def save_png(self, path: Path) -> None:
        import ctypes
        from ctypes import c_char_p, c_double, c_int, c_long, c_size_t, c_uint32, c_void_p, POINTER, byref

        CF = ctypes.CDLL("/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation")
        CG = ctypes.CDLL("/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics")
        CT = ctypes.CDLL("/System/Library/Frameworks/CoreText.framework/CoreText")

        CF.CFStringCreateWithCString.argtypes = [c_void_p, c_char_p, c_uint32]
        CF.CFStringCreateWithCString.restype = c_void_p
        CF.CFRelease.argtypes = [c_void_p]
        CF.CFRelease.restype = None
        CF.CFDictionaryCreate.argtypes = [c_void_p, POINTER(c_void_p), POINTER(c_void_p), c_long, c_void_p, c_void_p]
        CF.CFDictionaryCreate.restype = c_void_p
        CF.CFAttributedStringCreate.argtypes = [c_void_p, c_void_p, c_void_p]
        CF.CFAttributedStringCreate.restype = c_void_p

        CG.CGColorSpaceCreateDeviceRGB.argtypes = []
        CG.CGColorSpaceCreateDeviceRGB.restype = c_void_p
        CG.CGColorSpaceRelease.argtypes = [c_void_p]
        CG.CGBitmapContextCreate.argtypes = [c_void_p, c_size_t, c_size_t, c_size_t, c_size_t, c_void_p, c_uint32]
        CG.CGBitmapContextCreate.restype = c_void_p
        CG.CGContextRelease.argtypes = [c_void_p]
        CG.CGContextScaleCTM.argtypes = [c_void_p, c_double, c_double]
        CG.CGContextSetRGBFillColor.argtypes = [c_void_p, c_double, c_double, c_double, c_double]
        CG.CGContextSetRGBStrokeColor.argtypes = [c_void_p, c_double, c_double, c_double, c_double]
        CG.CGContextSetLineWidth.argtypes = [c_void_p, c_double]
        CG.CGContextSetLineJoin.argtypes = [c_void_p, c_int]
        CG.CGContextSetLineCap.argtypes = [c_void_p, c_int]
        CG.CGContextBeginPath.argtypes = [c_void_p]
        CG.CGContextMoveToPoint.argtypes = [c_void_p, c_double, c_double]
        CG.CGContextAddLineToPoint.argtypes = [c_void_p, c_double, c_double]
        CG.CGContextAddArc.argtypes = [c_void_p, c_double, c_double, c_double, c_double, c_double, c_int]
        CG.CGContextClosePath.argtypes = [c_void_p]
        CG.CGContextDrawPath.argtypes = [c_void_p, c_int]
        CG.CGContextSetTextPosition.argtypes = [c_void_p, c_double, c_double]

        CT.CTFontCreateWithName.argtypes = [c_void_p, c_double, c_void_p]
        CT.CTFontCreateWithName.restype = c_void_p
        CT.CTLineCreateWithAttributedString.argtypes = [c_void_p]
        CT.CTLineCreateWithAttributedString.restype = c_void_p
        CT.CTLineGetTypographicBounds.argtypes = [c_void_p, POINTER(c_double), POINTER(c_double), POINTER(c_double)]
        CT.CTLineGetTypographicBounds.restype = c_double
        CT.CTLineDraw.argtypes = [c_void_p, c_void_p]

        kCFStringEncodingUTF8 = 0x08000100
        kCGImageAlphaPremultipliedLast = 1
        kCGBitmapByteOrder32Big = 4 << 12

        pw = self.w * self.scale
        ph = self.h * self.scale
        bpr = pw * 4
        buf = (ctypes.c_ubyte * (bpr * ph))()
        cs = CG.CGColorSpaceCreateDeviceRGB()
        ctx = CG.CGBitmapContextCreate(buf, pw, ph, 8, bpr, cs, kCGImageAlphaPremultipliedLast | kCGBitmapByteOrder32Big)
        assert ctx
        CG.CGContextScaleCTM(ctx, float(self.scale), float(self.scale))
        CG.CGContextSetLineJoin(ctx, 1)
        CG.CGContextSetLineCap(ctx, 1)

        kKeyCB = ctypes.addressof(c_void_p.in_dll(CF, "kCFTypeDictionaryKeyCallBacks"))
        kValCB = ctypes.addressof(c_void_p.in_dll(CF, "kCFTypeDictionaryValueCallBacks"))
        kCTFontKey = c_void_p.in_dll(CT, "kCTFontAttributeName")
        kCTFgCtxKey = c_void_p.in_dll(CT, "kCTForegroundColorFromContextAttributeName")
        kCFTrue = c_void_p.in_dll(CF, "kCFBooleanTrue")

        font_cache = {}

        def get_font(bold: bool, size: float):
            key = (bold, round(size, 2))
            if key not in font_cache:
                fname = b"Helvetica-Bold" if bold else b"Helvetica"
                cfname = CF.CFStringCreateWithCString(None, fname, kCFStringEncodingUTF8)
                font = CT.CTFontCreateWithName(cfname, key[1], None)
                CF.CFRelease(cfname)
                font_cache[key] = font
            return font_cache[key]

        def qy(y: float) -> float:
            return float(self.h) - y

        for cmd in self.cmds:
            kind = cmd[0]
            if kind == "rect":
                _, x, y, w, h, rgb, alpha, srgb, sw, _rx = cmd
                CG.CGContextBeginPath(ctx)
                CG.CGContextMoveToPoint(ctx, x, qy(y))
                CG.CGContextAddLineToPoint(ctx, x + w, qy(y))
                CG.CGContextAddLineToPoint(ctx, x + w, qy(y + h))
                CG.CGContextAddLineToPoint(ctx, x, qy(y + h))
                CG.CGContextClosePath(ctx)
                CG.CGContextSetRGBFillColor(ctx, rgb[0], rgb[1], rgb[2], alpha)
                if srgb and sw > 0:
                    CG.CGContextSetRGBStrokeColor(ctx, srgb[0], srgb[1], srgb[2], 1.0)
                    CG.CGContextSetLineWidth(ctx, sw)
                    CG.CGContextDrawPath(ctx, 3)
                else:
                    CG.CGContextDrawPath(ctx, 0)
            elif kind == "poly":
                _, pts, frgb, fa, srgb, sa, sw = cmd
                if not pts:
                    continue
                CG.CGContextBeginPath(ctx)
                CG.CGContextMoveToPoint(ctx, pts[0][0], qy(pts[0][1]))
                for px, py in pts[1:]:
                    CG.CGContextAddLineToPoint(ctx, px, qy(py))
                CG.CGContextClosePath(ctx)
                CG.CGContextSetRGBFillColor(ctx, frgb[0], frgb[1], frgb[2], fa)
                if srgb and sw > 0:
                    CG.CGContextSetRGBStrokeColor(ctx, srgb[0], srgb[1], srgb[2], sa)
                    CG.CGContextSetLineWidth(ctx, sw)
                    CG.CGContextDrawPath(ctx, 3)
                else:
                    CG.CGContextDrawPath(ctx, 0)
            elif kind == "line":
                _, x1, y1, x2, y2, rgb, alpha, lw = cmd
                CG.CGContextBeginPath(ctx)
                CG.CGContextMoveToPoint(ctx, x1, qy(y1))
                CG.CGContextAddLineToPoint(ctx, x2, qy(y2))
                CG.CGContextSetRGBStrokeColor(ctx, rgb[0], rgb[1], rgb[2], alpha)
                CG.CGContextSetLineWidth(ctx, lw)
                CG.CGContextDrawPath(ctx, 2)
            elif kind == "circle":
                _, cx, cy, r, frgb, fa, srgb, sa, sw = cmd
                CG.CGContextBeginPath(ctx)
                CG.CGContextAddArc(ctx, cx, qy(cy), r, 0.0, 2.0 * math.pi, 0)
                CG.CGContextClosePath(ctx)
                CG.CGContextSetRGBFillColor(ctx, frgb[0], frgb[1], frgb[2], fa)
                if srgb and sw > 0:
                    CG.CGContextSetRGBStrokeColor(ctx, srgb[0], srgb[1], srgb[2], sa)
                    CG.CGContextSetLineWidth(ctx, sw)
                    CG.CGContextDrawPath(ctx, 3)
                else:
                    CG.CGContextDrawPath(ctx, 0)
            elif kind == "text":
                _, x, y, s, size, bold, rgb, align = cmd
                cfstr = CF.CFStringCreateWithCString(None, s.encode("utf-8"), kCFStringEncodingUTF8)
                font = get_font(bold, size)
                keys = (c_void_p * 2)(kCTFontKey, kCTFgCtxKey)
                vals = (c_void_p * 2)(font, kCFTrue)
                attrs = CF.CFDictionaryCreate(None, keys, vals, 2, kKeyCB, kValCB)
                astr = CF.CFAttributedStringCreate(None, cfstr, attrs)
                line = CT.CTLineCreateWithAttributedString(astr)
                asc, desc, lead = c_double(), c_double(), c_double()
                tw = CT.CTLineGetTypographicBounds(line, byref(asc), byref(desc), byref(lead))
                tx = x - 0.5 * tw if align == "middle" else (x - tw if align == "end" else x)
                CG.CGContextSetRGBFillColor(ctx, rgb[0], rgb[1], rgb[2], 1.0)
                CG.CGContextSetTextPosition(ctx, tx, qy(y))
                CT.CTLineDraw(line, ctx)
                CF.CFRelease(line)
                CF.CFRelease(astr)
                CF.CFRelease(attrs)
                CF.CFRelease(cfstr)

        for fptr in font_cache.values():
            CF.CFRelease(fptr)
        CG.CGContextRelease(ctx)
        CG.CGColorSpaceRelease(cs)

        raw = bytes(buf)
        rows = bytearray()
        for r in range(ph):
            rows.append(0)
            rows.extend(raw[r * bpr : (r + 1) * bpr])

        def png_chunk(tag: bytes, data: bytes) -> bytes:
            return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)

        ihdr = struct.pack(">IIBBBBB", pw, ph, 8, 6, 0, 0, 0)
        idat = zlib.compress(bytes(rows), 6)
        png_bytes = b"\x89PNG\r\n\x1a\n" + png_chunk(b"IHDR", ihdr) + png_chunk(b"IDAT", idat) + png_chunk(b"IEND", b"")
        path.write_bytes(png_bytes)


# ---------------------------------------------------------------------------
# Demaine Panel Renderers
# ---------------------------------------------------------------------------

def camera_basis(elev_deg: float, azim_deg: float):
    el = math.radians(elev_deg)
    az = math.radians(azim_deg)
    cam = (math.cos(el) * math.cos(az), math.cos(el) * math.sin(az), math.sin(el))
    up_ref = (0.0, 0.0, 1.0)
    right = vcross(up_ref, cam)
    if vnorm(right) < 1e-8:
        right = (1.0, 0.0, 0.0)
    else:
        right = vunit(right)
    up = vunit(vcross(cam, right))
    return right, up, cam


def render_3d_panel(
    canvas: DualCanvas,
    box: tuple[float, float, float, float],
    pts3: list[tuple[float, float, float]],
    faces: list[tuple[int, int, int]],
    face_groups: list[int],
    rim_edges: set[tuple[int, int]],
    elev_deg: float = 24.0,
    azim_deg: float = 34.0,
    closed_convex: bool = True,
    title: str = "",
    fallback_nrms: list[tuple[float, float, float]] | None = None,
    highlight_pts: list[tuple[int, str, tuple[float, float, float]]] | None = None,
    edge_lw_scale: float = 1.0,
    rim_lw: float = 1.65,
    min_tri_span: float = 0.20,
):
    bx, by, bw, bh = box
    if title:
        canvas.text(bx + 0.5 * bw, by + 16.0, title, size=13.0, bold=True, rgb=parse_hex_color("#1e293b"), align="middle")
    plot_top = by + 26.0
    plot_h = bh - 32.0

    n = len(pts3)
    xs3 = [p[0] for p in pts3]
    ys3 = [p[1] for p in pts3]
    zs3 = [p[2] for p in pts3]
    cx3 = 0.5 * (min(xs3) + max(xs3))
    cy3 = 0.5 * (min(ys3) + max(ys3))
    cz3 = 0.5 * (min(zs3) + max(zs3))
    centered = [(p[0] - cx3, p[1] - cy3, p[2] - cz3) for p in pts3]
    radius = max(vnorm(p) for p in centered) or 1.0
    P = [vscale(1.0 / radius, p) for p in centered]

    right, up, cam = camera_basis(elev_deg, azim_deg)
    light1 = vunit(vadd(vadd(vscale(-0.45, right), vscale(0.35, up)), vscale(0.82, cam)))

    proj_2d = [(vdot(p, right), vdot(p, up)) for p in P]
    depth = [vdot(p, cam) for p in P]

    xs = [q[0] for q in proj_2d]
    ys = [q[1] for q in proj_2d]
    mid_x = 0.5 * (min(xs) + max(xs))
    mid_y = 0.5 * (min(ys) + max(ys))
    span = max(max(xs) - min(xs), max(ys) - min(ys), 1e-6)
    sc = 0.88 * min(bw, plot_h) / span
    scx = bx + 0.5 * bw
    scy = plot_top + 0.5 * plot_h

    screen_pts = [(scx + (px - mid_x) * sc, scy - (py - mid_y) * sc) for (px, py) in proj_2d]

    items = []
    visible_rim: set[tuple[int, int]] = set()
    for fi, (a, b, c) in enumerate(faces):
        pa, pb, pc = P[a], P[b], P[c]
        cr = vcross(vsub(pb, pa), vsub(pc, pa))
        cr_len = vnorm(cr)
        if cr_len < 1e-12:
            if fallback_nrms is not None:
                nvec = fallback_nrms[fi]
            else:
                continue
        else:
            nvec = vscale(1.0 / cr_len, cr)
            if fallback_nrms is not None:
                if vdot(nvec, fallback_nrms[fi]) < 0:
                    nvec = fallback_nrms[fi]
            elif closed_convex:
                cent = ((pa[0] + pb[0] + pc[0]) / 3.0, (pa[1] + pb[1] + pc[1]) / 3.0, (pa[2] + pb[2] + pc[2]) / 3.0)
                if vdot(nvec, cent) < 0:
                    nvec = vscale(-1.0, nvec)
        if closed_convex:
            if vdot(nvec, cam) <= -1e-6:
                continue
        else:
            if vdot(nvec, cam) < 0:
                nvec = vscale(-1.0, nvec)

        for u, v in ((a, b), (b, c), (c, a)):
            e = (min(u, v), max(u, v))
            if e in rim_edges:
                visible_rim.add(e)

        sa, sb, sc_pt = screen_pts[a], screen_pts[b], screen_pts[c]
        txs = (sa[0], sb[0], sc_pt[0])
        tys = (sa[1], sb[1], sc_pt[1])
        if min_tri_span > 0.0 and (max(txs) - min(txs) < min_tri_span and max(tys) - min(tys) < min_tri_span):
            continue

        ndotl = max(0.0, vdot(nvec, light1))
        ndotc = max(0.0, vdot(nvec, cam))
        shade = 0.38 + 0.46 * ndotl + 0.16 * ndotc
        base = CAP_BASE_COLORS[face_groups[fi] % len(CAP_BASE_COLORS)]
        rgb = (
            max(0.0, min(1.0, base[0] * shade + 0.08 * (1.0 - base[0]) * ndotl)),
            max(0.0, min(1.0, base[1] * shade + 0.08 * (1.0 - base[1]) * ndotl)),
            max(0.0, min(1.0, base[2] * shade + 0.08 * (1.0 - base[2]) * ndotl)),
        )
        mean_d = (depth[a] + depth[b] + depth[c]) / 3.0
        items.append((mean_d, fi, (sa, sb, sc_pt), rgb))

    items.sort(key=lambda it: it[0])
    n_vis = len(items)
    edge_lw = max(0.24, (0.58 if n_vis < 300 else (0.36 if n_vis < 1200 else 0.24)) * edge_lw_scale)
    edge_alpha = 0.64 if n_vis < 300 else (0.48 if n_vis < 1200 else 0.36)

    for _, _, tri_scr, rgb in items:
        canvas.polygon(
            list(tri_scr),
            fill_rgb=rgb,
            fill_alpha=1.0,
            stroke_rgb=(0.06, 0.09, 0.16),
            stroke_alpha=edge_alpha,
            stroke_w=edge_lw,
        )

    for u, v in sorted(visible_rim):
        x1, y1 = screen_pts[u]
        x2, y2 = screen_pts[v]
        canvas.line(x1, y1, x2, y2, rgb=parse_hex_color("#0f172a"), alpha=0.94, width=rim_lw)

    if highlight_pts:
        for v_idx, lbl, offset_xy in highlight_pts:
            vx, vy = screen_pts[v_idx]
            lx = vx + offset_xy[0]
            ly = vy + offset_xy[1]
            canvas.line(vx, vy, lx, ly - 3.0, rgb=parse_hex_color("#0f172a"), alpha=0.85, width=0.9)
            canvas.circle(vx, vy, 3.6, fill_rgb=parse_hex_color("#dc2626"), stroke_rgb=(1.0, 1.0, 1.0), stroke_w=1.0)
            al = "start" if offset_xy[0] > 4 else ("end" if offset_xy[0] < -4 else "middle")
            canvas.text(lx + (4 if al == "start" else -4 if al == "end" else 0), ly, lbl, size=10.5, bold=True, rgb=parse_hex_color("#0f172a"), align=al)

    return screen_pts


def render_2d_cap_panel(
    canvas: DualCanvas,
    box: tuple[float, float, float, float],
    pts2: list[tuple[float, float]],
    faces: list[tuple[int, int, int]],
    z_vals: list[float],
    title: str = "",
    show_legend: bool = True,
):
    bx, by, bw, bh = box
    if title:
        canvas.text(bx + 0.5 * bw, by + 16.0, title, size=13.0, bold=True, rgb=parse_hex_color("#1e293b"), align="middle")
    plot_top = by + 26.0
    plot_h = bh - 32.0

    n = len(pts2)
    cyc = extract_boundary_cycle(faces)
    n_rim = len(cyc)
    rim_set = set(cyc)
    degs = vertex_degrees(n, faces)

    zmin, zmax = min(z_vals), max(z_vals)
    zn = [
        math.pow(max(0.0, min(1.0, (z - zmin) / max(zmax - zmin, 1e-30))), 0.75)
        for z in z_vals
    ]

    xs = [p[0] for p in pts2]
    ys = [p[1] for p in pts2]
    mid_x = 0.5 * (min(xs) + max(xs))
    mid_y = 0.5 * (min(ys) + max(ys))
    span = max(max(xs) - min(xs), max(ys) - min(ys), 1e-6)
    sc = 0.88 * min(bw, plot_h) / span
    scx = bx + 0.5 * bw
    scy = plot_top + 0.5 * plot_h

    screen_pts = [(scx + (px - mid_x) * sc, scy - (py - mid_y) * sc) for (px, py) in pts2]

    edge_lw = 0.72 if len(faces) < 160 else 0.45
    slate = parse_hex_color("#334155")
    navy = parse_hex_color("#0f172a")
    col4 = parse_hex_color("#1e3a8a")
    col3 = parse_hex_color("#dc2626")

    for a, b, c in faces:
        tm = (zn[a] + zn[b] + zn[c]) / 3.0
        rgb = height_cmap(tm)
        canvas.polygon(
            [screen_pts[a], screen_pts[b], screen_pts[c]],
            fill_rgb=rgb,
            fill_alpha=0.88,
            stroke_rgb=slate,
            stroke_alpha=0.88,
            stroke_w=edge_lw,
        )

    for i in range(n_rim):
        u, v = cyc[i], cyc[(i + 1) % n_rim]
        x1, y1 = screen_pts[u]
        x2, y2 = screen_pts[v]
        canvas.line(x1, y1, x2, y2, rgb=navy, alpha=1.0, width=2.0)

    for v in cyc:
        vx, vy = screen_pts[v]
        canvas.circle(vx, vy, 2.9, fill_rgb=navy, fill_alpha=0.92)

    int_idx = [v for v in range(n) if v not in rim_set]
    deg4 = [v for v in int_idx if degs[v] >= 4]
    deg3 = [v for v in int_idx if degs[v] == 3]
    r4 = 2.6 if n <= 75 else 2.2
    r3 = 2.8 if n <= 75 else 2.4
    for v in deg4:
        vx, vy = screen_pts[v]
        canvas.circle(vx, vy, r4, fill_rgb=col4, fill_alpha=0.82, stroke_rgb=(1.0, 1.0, 1.0), stroke_alpha=0.9, stroke_w=0.4)
    for v in deg3:
        vx, vy = screen_pts[v]
        canvas.circle(vx, vy, r3, fill_rgb=col3, fill_alpha=0.88, stroke_rgb=(1.0, 1.0, 1.0), stroke_alpha=0.9, stroke_w=0.4)

    if show_legend and (deg3 or deg4):
        leg_w = 88.0
        leg_h = 38.0 if (deg3 and deg4) else 22.0
        lx = bx + bw - leg_w - 14.0
        ly = by + bh - leg_h - 14.0
        canvas.fill_rect(lx, ly, leg_w, leg_h, (1.0, 1.0, 1.0), alpha=0.94, stroke_rgb=parse_hex_color("#cbd5e1"), stroke_w=0.8, rx=4.0)
        row_y = ly + 14.0
        if deg4:
            canvas.circle(lx + 14.0, row_y - 3.5, 3.4, fill_rgb=col4, stroke_rgb=(1.0, 1.0, 1.0), stroke_w=0.4)
            canvas.text(lx + 24.0, row_y, "deg \u2265 4", size=11.0, bold=False, rgb=navy, align="start")
            row_y += 16.0
        if deg3:
            canvas.circle(lx + 14.0, row_y - 3.5, 3.4, fill_rgb=col3, stroke_rgb=(1.0, 1.0, 1.0), stroke_w=0.4)
            canvas.text(lx + 24.0, row_y, "deg = 3", size=11.0, bold=False, rgb=navy, align="start")


# ---------------------------------------------------------------------------
# Figure Specifications & Generator
# ---------------------------------------------------------------------------

def render_three_panel_polyhedron(
    stem: str,
    suptitle: str,
    subtitle: str,
    poly_data: dict,
    block_data: dict,
    tmpl_faces,
    tmpl_hs,
    barish_tutte,
    poly_title: str,
    poly_elev: float,
    poly_azim: float,
    block_title: str,
    block_elev: float,
    block_azim: float,
    label_blocks: bool,
    png_dir: Path | None,
):
    W, H = 1350, 500
    cv = DualCanvas(W, H, scale=2)
    cv.text(0.5 * W, 28.0, suptitle, size=18.0, bold=True, rgb=parse_hex_color("#0f172a"), align="middle")
    cv.text(0.5 * W, 49.0, subtitle, size=12.2, bold=False, rgb=parse_hex_color("#475569"), align="middle")

    py, ph, pw = 68.0, 418.0, 430.0
    pm = poly_data["mesh"]
    apex_lbl = "apexN (\u03a8\u2081)" if label_blocks else "apexN"
    scr1 = render_3d_panel(
        cv,
        (16.0, py, pw, ph),
        pm["pts_lifted"],
        pm["faces"],
        pm["face_groups"],
        poly_data["coarse_edges"],
        elev_deg=poly_elev,
        azim_deg=poly_azim,
        closed_convex=True,
        title=poly_title,
        fallback_nrms=pm["fallback_nrms"],
        highlight_pts=[(poly_data["ext_idx"], apex_lbl, (14.0, 16.0))],
        edge_lw_scale=0.65,
        rim_lw=1.35,
    )
    if label_blocks:
        m_cnt = poly_data["m"]
        for bi in range(m_cnt):
            b_indices = [idx for (tri, b, _, _, _) in poly_data["coarse_cells"] if b == bi for idx in tri]
            b_pts = [scr1[i] for i in set(b_indices)]
            mx = sum(p[0] for p in b_pts) / len(b_pts)
            my = min(p[1] for p in b_pts) - 9.0
            cv.text(mx, my, f"Block {bi + 1}", size=10.5, bold=True, rgb=parse_hex_color("#1e293b"), align="middle")

    bm = block_data["mesh"]
    render_3d_panel(
        cv,
        (460.0, py, pw, ph),
        bm["pts_lifted"],
        bm["faces"],
        bm["face_groups"],
        block_data["coarse_edges"],
        elev_deg=block_elev,
        azim_deg=block_azim,
        closed_convex=False,
        title=block_title,
        fallback_nrms=bm["fallback_nrms"],
        edge_lw_scale=1.05,
        rim_lw=1.85,
    )

    render_2d_cap_panel(
        cv,
        (904.0, py, pw, ph),
        barish_tutte,
        tmpl_faces,
        tmpl_hs,
        title="One Cell: Barish Cap (71v, 137f, Tutte embedding)",
        show_legend=True,
    )

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    svg_path = OUT_DIR / f"{stem}.svg"
    cv.save_svg(svg_path)
    msg = f"Wrote {svg_path.relative_to(REPO_ROOT)} ({svg_path.stat().st_size} B)"
    if png_dir is not None:
        png_dir.mkdir(parents=True, exist_ok=True)
        png_path = png_dir / f"{stem}.png"
        cv.save_png(png_path)
        msg += f" + {png_path.name} ({png_path.stat().st_size} B)"
    print(msg)


def render_n1_demaine_figure(tet70_data: dict, png_dir: Path | None):
    W, H = 1350, 500
    cv = DualCanvas(W, H, scale=2)
    cv.text(
        0.5 * W,
        28.0,
        "Case n = 1: Demaine 70-Vertex Tetrahedron (2-Strong + 2-Weak Caps)",
        size=18.0,
        bold=True,
        rgb=parse_hex_color("#0f172a"),
        align="middle",
    )
    cv.text(
        0.5 * W,
        49.0,
        "V = 70 rational vertices,  F = 136 triangles,  min deg = 4,  K(P) \u2265 2 > 1",
        size=12.2,
        bold=False,
        rgb=parse_hex_color("#475569"),
        align="middle",
    )

    py, ph, pw = 68.0, 418.0, 430.0
    render_3d_panel(
        cv,
        (16.0, py, pw, ph),
        tet70_data["q_expanded"],
        tet70_data["faces"],
        tet70_data["face_groups"],
        set(tet70_data["rim_edges"]),
        elev_deg=24.0,
        azim_deg=-35.0,
        closed_convex=True,
        title="3D Tetrahedron (waist expanded)",
        edge_lw_scale=1.0,
        rim_lw=1.70,
        min_tri_span=0.0,
    )

    strong_faces = tet70_data["strong_faces"]
    strong_tutte = tutte_embedding(28, strong_faces)
    render_2d_cap_panel(
        cv,
        (460.0, py, pw, ph),
        strong_tutte,
        strong_faces,
        tet70_data["strong_z"],
        title="Strong Cap \u00d72 (28v, 51f, Tutte, min d = 4)",
        show_legend=True,
    )

    weak_faces = tet70_data["weak_faces"]
    weak_tutte = tutte_embedding(11, weak_faces)
    render_2d_cap_panel(
        cv,
        (904.0, py, pw, ph),
        weak_tutte,
        weak_faces,
        tet70_data["weak_z"],
        title="Weak Cap \u00d72 (11v, 17f, Tutte)",
        show_legend=True,
    )

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    stem = "polyhedron_n1_70v_demaine"
    svg_path = OUT_DIR / f"{stem}.svg"
    cv.save_svg(svg_path)
    msg = f"Wrote {svg_path.relative_to(REPO_ROOT)} ({svg_path.stat().st_size} B)"
    if png_dir is not None:
        png_dir.mkdir(parents=True, exist_ok=True)
        png_path = png_dir / f"{stem}.png"
        cv.save_png(png_path)
        msg += f" + {png_path.name} ({png_path.stat().st_size} B)"
    print(msg)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--png-dir", type=Path, default=None, help="Optional directory to also write 2x Retina PNG previews (macOS CoreGraphics)")
    args = parser.parse_args()

    tmpl_pts2, tmpl_hs, tmpl_faces = parse_barish_template()
    barish_tutte = tutte_embedding(71, tmpl_faces)
    tet70_data = parse_tet70()

    # 1. Case n = 2 (minimal budget: 1x3 block + apexN -> 828v, K >= 3)
    p_n2 = build_closed_anti_durer_polyhedron(1, 3, 0.16, [0.0], 0.55, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.06)
    b_1x3 = build_protected_block_mesh(1, 3, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.095)
    render_three_panel_polyhedron(
        "polyhedron_n2_828v",
        "Case n = 2: Convex Polyhedron Requiring at Least 3 Sheets (1\u00d73 Block + apexN)",
        "V = 828 rational vertices,  F = 1,652 faces (12 Barish cells + 8 exterior facets),  e = 22,  gain \u03b4 = 2,  K(P) \u2265 3 > 2",
        p_n2,
        b_1x3,
        tmpl_faces,
        tmpl_hs,
        barish_tutte,
        poly_title="Closed 3D Polyhedron (scale & relief exaggerated)",
        poly_elev=30.0,
        poly_azim=24.0,
        block_title="Protected 1\u00d73 Block (12 cells, e = 22, \u03b4 = 2)",
        block_elev=58.0,
        block_azim=18.0,
        label_blocks=False,
        png_dir=args.png_dir,
    )

    # 2. Case n = 3 (minimal budget: 2x2 block + apexN -> 1102v, K >= 5)
    p_n3 = build_closed_anti_durer_polyhedron(2, 2, 0.18, [0.0], 0.55, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.06)
    b_2x2 = build_protected_block_mesh(2, 2, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.095)
    render_three_panel_polyhedron(
        "polyhedron_n3_1102v",
        "Case n = 3: Convex Polyhedron Requiring at Least 4 Sheets (2\u00d72 Block + apexN)",
        "V = 1,102 rational vertices,  F = 2,200 faces (16 Barish cells + 8 exterior facets),  e = 28,  gain \u03b4 = 4,  K(P) \u2265 5 > 3",
        p_n3,
        b_2x2,
        tmpl_faces,
        tmpl_hs,
        barish_tutte,
        poly_title="Closed 3D Polyhedron (scale & relief exaggerated)",
        poly_elev=30.0,
        poly_azim=36.0,
        block_title="Protected 2\u00d72 Block (16 cells, e = 28, \u03b4 = 4)",
        block_elev=56.0,
        block_azim=-35.0,
        label_blocks=False,
        png_dir=args.png_dir,
    )

    # 3. Case n = 2 (sphere replication: m=2 of 1x2 blocks -> 1105v, K >= 3)
    p_n2_rep = build_closed_anti_durer_polyhedron(1, 2, 0.18, [0.36, -0.36], 0.50, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.05)
    b_1x2 = build_protected_block_mesh(1, 2, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.095)
    render_three_panel_polyhedron(
        "polyhedron_n2_2blocks_1105v",
        "Case n = 2 (Sphere Replication): Two Replicated 1\u00d72 Blocks + One Exterior Vertex",
        "m = 2 blocks of 1\u00d72 squares (16 Barish cells, e = 15/block, \u03b4 = 1/block),  V = 1,105 rational vertices,  K(P) \u2265 3 > 2",
        p_n2_rep,
        b_1x2,
        tmpl_faces,
        tmpl_hs,
        barish_tutte,
        poly_title="Closed 3D Polyhedron P\u2082 (m = 2 blocks, scale exaggerated)",
        poly_elev=30.0,
        poly_azim=82.0,
        block_title="Protected 1\u00d72 Block (8 cells, e = 15, \u03b4 = 1)",
        block_elev=58.0,
        block_azim=18.0,
        label_blocks=True,
        png_dir=args.png_dir,
    )

    # 4. Case n = 3 (sphere replication: m=3 of 1x2 blocks -> 1657v, K >= 4)
    p_n3_rep = build_closed_anti_durer_polyhedron(1, 2, 0.17, [0.44, 0.0, -0.44], 0.48, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.05)
    render_three_panel_polyhedron(
        "polyhedron_n3_3blocks_1657v",
        "Case n = 3 (Sphere Replication): Three Replicated 1\u00d72 Blocks + One Exterior Vertex",
        "m = 3 blocks of 1\u00d72 squares (24 Barish cells, e = 15/block, \u03b4 = 1/block),  V = 1,657 rational vertices,  K(P) \u2265 4 > 3",
        p_n3_rep,
        b_1x2,
        tmpl_faces,
        tmpl_hs,
        barish_tutte,
        poly_title="Closed 3D Polyhedron P\u2083 (m = 3 blocks, scale exaggerated)",
        poly_elev=30.0,
        poly_azim=82.0,
        block_title="Protected 1\u00d72 Block (8 cells, e = 15, \u03b4 = 1)",
        block_elev=58.0,
        block_azim=18.0,
        label_blocks=True,
        png_dir=args.png_dir,
    )

    # 5. Case n = 1 (Demaine 70v)
    render_n1_demaine_figure(tet70_data, png_dir=args.png_dir)


if __name__ == "__main__":
    main()

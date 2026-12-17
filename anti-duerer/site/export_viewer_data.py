#!/usr/bin/env python3
"""
Export compact 3D viewer JSON bundles for the Anti-Durer examples (including
n = 2, n = 3, multi-block replication, n = 1 Demaine 70v, and protected blocks)
plus barish_template.json into site/viewer/data/.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT = REPO_ROOT / "site" / "viewer" / "data"

sys.path.insert(0, str(REPO_ROOT / "figures"))
import render_example_figures as ref  # noqa: E402


def _box_params(base_pts):
    xs = [p[0] for p in base_pts]
    ys = [p[1] for p in base_pts]
    zs = [p[2] for p in base_pts]
    cx = 0.5 * (min(xs) + max(xs))
    cy = 0.5 * (min(ys) + max(ys))
    cz = 0.5 * (min(zs) + max(zs))
    centered = [(p[0] - cx, p[1] - cy, p[2] - cz) for p in base_pts]
    rad = max(ref.vnorm(p) for p in centered) or 1.0
    return cx, cy, cz, rad


def _normalize_with_box(pts, h_vecs, cx: float, cy: float, cz: float, rad: float):
    b_out = [
        [round((p[0] - cx) / rad, 5), round((p[1] - cy) / rad, 5), round((p[2] - cz) / rad, 5)]
        for p in pts
    ]
    h_out = [
        [round(h[0] / rad, 5), round(h[1] / rad, 5), round(h[2] / rad, 5)]
        for h in h_vecs
    ]
    return b_out, h_out


def _center_and_normalize_pair(base_pts, h_vecs):
    cx, cy, cz, rad = _box_params(base_pts)
    return _normalize_with_box(base_pts, h_vecs, cx, cy, cz, rad)


def _max_face_angle_deg(pts, faces):
    out = []
    for a, b, c in faces:
        pa, pb, pc = pts[a], pts[b], pts[c]
        e0 = ref.vnorm(ref.vsub(pb, pa))
        e1 = ref.vnorm(ref.vsub(pc, pb))
        e2 = ref.vnorm(ref.vsub(pa, pc))
        if min(e0, e1, e2) < 1e-12:
            out.append(60.0)
            continue

        def ang(u, v):
            return math.degrees(math.acos(max(-1.0, min(1.0, ref.vdot(u, v)))))

        a0 = ang(ref.vunit(ref.vsub(pb, pa)), ref.vunit(ref.vsub(pc, pa)))
        a1 = ang(ref.vunit(ref.vsub(pa, pb)), ref.vunit(ref.vsub(pc, pb)))
        a2 = 180.0 - a0 - a1
        out.append(round(max(a0, a1, a2), 2))
    return out


def _normalize_z(vals):
    mn, mx = min(vals), max(vals)
    sp = mx - mn
    if sp < 1e-30:
        return [0.0] * len(vals)
    return [round(max(0.0, min(1.0, (v - mn) / sp)) ** 0.75, 4) for v in vals]


def area_equalized_tutte_bary(n_verts: int, faces: list[tuple[int, int, int]]):
    """
    Compute a crossing-free, cumulative area-equalized Tutte spring embedding
    fixing rim vertices 0, 1, 2 at (0, 0), (1, 0), (0, 1), together with smooth
    bubble dome heights vanishing along the boundary.
    """
    pos = [(0.0, 0.0)] * n_verts
    pos[0], pos[1], pos[2] = (0.0, 0.0), (1.0, 0.0), (0.0, 1.0)
    interior = list(range(3, n_verts))
    m = len(interior)
    if m == 0:
        return pos, [0.0] * n_verts
    idx = {v: i for i, v in enumerate(interior)}

    edge_faces: dict[tuple[int, int], list[int]] = {}
    for fi, (a, b, c) in enumerate(faces):
        for u, v in ((a, b), (b, c), (c, a)):
            e = (min(u, v), max(u, v))
            edge_faces.setdefault(e, []).append(fi)
    w = {e: 1.0 for e in edge_faces}
    target_area = 0.5 / len(faces)

    for _ in range(40):
        A = [[0.0] * m for _ in range(m)]
        bx, by = [0.0] * m, [0.0] * m
        for (u, v), wt in w.items():
            if u in idx:
                i = idx[u]
                A[i][i] += wt
                if v in idx:
                    A[i][idx[v]] -= wt
                else:
                    bx[i] += wt * pos[v][0]
                    by[i] += wt * pos[v][1]
            if v in idx:
                j = idx[v]
                A[j][j] += wt
                if u in idx:
                    A[j][idx[u]] -= wt
                else:
                    bx[j] += wt * pos[u][0]
                    by[j] += wt * pos[u][1]
        sx = ref._solve_linear(A, bx)
        sy = ref._solve_linear(A, by)
        for v, i in idx.items():
            pos[v] = (sx[i], sy[i])
        areas = [
            0.5 * abs(
                (pos[b][0] - pos[a][0]) * (pos[c][1] - pos[a][1])
                - (pos[b][1] - pos[a][1]) * (pos[c][0] - pos[a][0])
            )
            for (a, b, c) in faces
        ]
        for e, fis in edge_faces.items():
            avg_a = sum(areas[fi] for fi in fis) / len(fis)
            w[e] = max(1e-6, min(1e6, w[e] * ((avg_a / target_area) ** 0.35)))

    signed = [
        (pos[b][0] - pos[a][0]) * (pos[c][1] - pos[a][1])
        - (pos[b][1] - pos[a][1]) * (pos[c][0] - pos[a][0])
        for (a, b, c) in faces
    ]
    assert all(ar > 1e-7 for ar in signed) or all(ar < -1e-7 for ar in signed), (
        f"Area-equalized Tutte degenerate: min={min(signed)}, max={max(signed)}"
    )

    bubble_hs = [0.0, 0.0, 0.0] + [
        (27.0 * max(0.0, u) * max(0.0, v) * max(0.0, 1.0 - u - v)) ** 0.65
        for (u, v) in pos[3:]
    ]
    return pos, bubble_hs


def _pack_polyhedron(
    model_id: str,
    group: str,
    title: str,
    metrics: str,
    claimed_v: int,
    poly_data: dict,
    svg_rel: str,
    lean_rel: str,
    cam_iso: list[float],
    tmpl_tutte_uv,
    tmpl_tutte_hs,
    tmpl_faces,
    relief_ratio: float,
) -> dict:
    pm = poly_data["mesh"]
    cx, cy, cz, rad = _box_params(pm["pts_base"])
    base, hv = _normalize_with_box(pm["pts_base"], pm["hvecs"], cx, cy, cz, rad)

    tutte_mesh = ref.subdivide_cells_with_barish(
        poly_data["coarse_pts"],
        poly_data["coarse_cells"],
        tmpl_tutte_uv,
        tmpl_tutte_hs,
        tmpl_faces,
        lambda cell: 0,
        relief_ratio=relief_ratio,
        extra_faces=poly_data["exterior_tris"],
        extra_group=4,
    )
    tutte_b, tutte_hv = _normalize_with_box(tutte_mesh["pts_base"], tutte_mesh["hvecs"], cx, cy, cz, rad)
    degs = ref.vertex_degrees(len(base), pm["faces"])
    return {
        "id": model_id,
        "group": group,
        "title": title,
        "metrics": metrics,
        "V": claimed_v,
        "F": len(pm["faces"]),
        "closed": True,
        "has_height_slider": True,
        "true_scale_visible": False,
        "height_label": "Cell Dome Relief",
        "default_height": 1.0,
        "n_rim": len(poly_data["coarse_pts"]),
        "cam_iso": cam_iso,
        "svg": svg_rel,
        "lean": lean_rel,
        "base_vertices": base,
        "height_vectors": hv,
        "tutte_vertices": tutte_b,
        "tutte_height_vectors": tutte_hv,
        "faces": [list(f) for f in pm["faces"]],
        "face_groups": pm["face_groups"],
        "cell_groups": poly_data["cell_color_groups"],
        "block_groups": poly_data["block_color_groups"],
        "z_norm": _normalize_z(pm["zvals"]),
        "face_max_angle": _max_face_angle_deg(pm["pts_lifted"], pm["faces"]),
        "rim_edges": [[u, v] for (u, v) in sorted(poly_data["coarse_edges"])],
        "degrees": degs,
    }


def _pack_block(
    model_id: str,
    group: str,
    title: str,
    metrics: str,
    claimed_v: int,
    blk_data: dict,
    svg_rel: str,
    lean_rel: str,
    tmpl_tutte_uv,
    tmpl_tutte_hs,
    tmpl_faces,
    relief_ratio: float,
) -> dict:
    bm = blk_data["mesh"]
    cx, cy, cz, rad = _box_params(bm["pts_base"])
    base, hv = _normalize_with_box(bm["pts_base"], bm["hvecs"], cx, cy, cz, rad)

    tutte_mesh = ref.subdivide_cells_with_barish(
        blk_data["coarse_pts"],
        blk_data["coarse_cells"],
        tmpl_tutte_uv,
        tmpl_tutte_hs,
        tmpl_faces,
        lambda cell: 0,
        relief_ratio=relief_ratio,
        extra_faces=None,
    )
    tutte_b, tutte_hv = _normalize_with_box(tutte_mesh["pts_base"], tutte_mesh["hvecs"], cx, cy, cz, rad)
    degs = ref.vertex_degrees(len(base), bm["faces"])
    return {
        "id": model_id,
        "group": group,
        "title": title,
        "metrics": metrics,
        "V": claimed_v,
        "F": len(bm["faces"]),
        "closed": False,
        "has_height_slider": True,
        "true_scale_visible": False,
        "height_label": "Cell Dome Relief",
        "default_height": 1.0,
        "n_rim": len(blk_data["coarse_pts"]),
        "cam_iso": [1.3, 1.9, -1.3],
        "svg": svg_rel,
        "lean": lean_rel,
        "base_vertices": base,
        "height_vectors": hv,
        "tutte_vertices": tutte_b,
        "tutte_height_vectors": tutte_hv,
        "faces": [list(f) for f in bm["faces"]],
        "face_groups": bm["face_groups"],
        "z_norm": _normalize_z(bm["zvals"]),
        "face_max_angle": _max_face_angle_deg(bm["pts_lifted"], bm["faces"]),
        "rim_edges": [[u, v] for (u, v) in sorted(blk_data["coarse_edges"])],
        "degrees": degs,
    }


def _build_tet70_tutte(tet70_data: dict):
    q_exp = tet70_data["q_expanded"]
    faces = tet70_data["faces"]
    fg = tet70_data["face_groups"]
    tutte_pts = list(q_exp)
    tutte_hvecs = [(0.0, 0.0, 0.0)] * len(q_exp)
    tet_cent = (
        0.25 * sum(q_exp[k][0] for k in range(4)),
        0.25 * sum(q_exp[k][1] for k in range(4)),
        0.25 * sum(q_exp[k][2] for k in range(4)),
    )

    for cap_id in range(4):
        cfaces = [faces[fi] for fi in range(len(faces)) if fg[fi] == cap_id]
        rim_g = sorted({v for f in cfaces for v in f if v < 4})
        assert len(rim_g) == 3
        r0, r1, r2 = rim_g
        p0, p1, p2 = q_exp[r0], q_exp[r1], q_exp[r2]
        nrm = ref.vunit(ref.vcross(ref.vsub(p1, p0), ref.vsub(p2, p0)))
        tri_cent = (
            (p0[0] + p1[0] + p2[0]) / 3.0,
            (p0[1] + p1[1] + p2[1]) / 3.0,
            (p0[2] + p1[2] + p2[2]) / 3.0,
        )
        if ref.vdot(nrm, ref.vsub(tri_cent, tet_cent)) < 0:
            r1, r2 = r2, r1
            p1, p2 = q_exp[r1], q_exp[r2]
            nrm = ref.vscale(-1.0, nrm)

        verts = [r0, r1, r2] + sorted({v for f in cfaces for v in f} - set(rim_g))
        lmap = {gv: lv for lv, gv in enumerate(verts)}
        lfaces = [(lmap[a], lmap[b], lmap[c]) for (a, b, c) in cfaces]
        bary_uv, bubble_hs = area_equalized_tutte_bary(len(verts), lfaces)

        a1 = ref.vsub(p1, p0)
        a2 = ref.vsub(p2, p0)
        edge_scale = 0.5 * (ref.vnorm(a1) + ref.vnorm(a2))
        for lv in range(3, len(verts)):
            gv = verts[lv]
            u, v = bary_uv[lv]
            tutte_pts[gv] = (
                p0[0] + u * a1[0] + v * a2[0],
                p0[1] + u * a1[1] + v * a2[1],
                p0[2] + u * a1[2] + v * a2[2],
            )
            tutte_hvecs[gv] = ref.vscale(0.08 * edge_scale * bubble_hs[lv], nrm)

    return tutte_pts, tutte_hvecs


def build_all_models() -> tuple[list[dict], list[tuple[float, float]], list[float]]:
    tmpl_pts2, tmpl_hs, tmpl_faces = ref.parse_barish_template()
    tmpl_tutte_uv, tmpl_tutte_hs = area_equalized_tutte_bary(71, tmpl_faces)
    tet70_data = ref.parse_tet70()

    models: list[dict] = []

    # 1. n = 2 minimal budget: 1x3 block + apexN (828v, K >= 3)
    p_n2 = ref.build_closed_anti_durer_polyhedron(1, 3, 0.16, [0.0], 0.55, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.06)
    models.append(_pack_polyhedron(
        "polyhedron_n2_828v",
        "Small-n Closed 3D Polyhedra",
        "n = 2: 1\u00d73 Block + apexN (828v, K \u2265 3)",
        "V = 828 rational vertices \u00b7 F = 1,652 faces \u00b7 12 Barish cells \u00b7 e = 22 \u00b7 gain \u03b4 = 2 \u00b7 scale exaggerated",
        828,
        p_n2,
        "figures/examples/polyhedron_n2_828v.svg",
        "AntiDurer/RectangleBound.lean",
        [2.05, 1.30, -1.10],
        tmpl_tutte_uv, tmpl_tutte_hs, tmpl_faces, 0.06,
    ))

    # 2. n = 3 minimal budget: 2x2 block + apexN (1102v, K >= 5)
    p_n3 = ref.build_closed_anti_durer_polyhedron(2, 2, 0.18, [0.0], 0.55, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.06)
    models.append(_pack_polyhedron(
        "polyhedron_n3_1102v",
        "Small-n Closed 3D Polyhedra",
        "n = 3: 2\u00d72 Block + apexN (1,102v, K \u2265 5)",
        "V = 1,102 rational vertices \u00b7 F = 2,200 faces \u00b7 16 Barish cells \u00b7 e = 28 \u00b7 gain \u03b4 = 4 \u00b7 scale exaggerated",
        1102,
        p_n3,
        "figures/examples/polyhedron_n3_1102v.svg",
        "AntiDurer/RectangleBound.lean",
        [1.80, 1.30, -1.40],
        tmpl_tutte_uv, tmpl_tutte_hs, tmpl_faces, 0.06,
    ))

    # 3. n = 1 Demaine Tet70ZeroDeg3 (70v, K >= 2)
    cx1, cy1, cz1, rad1 = _box_params(tet70_data["q_expanded"])
    n1_b, n1_hv = _normalize_with_box(tet70_data["q_expanded"], tet70_data["h_norm"], cx1, cy1, cz1, rad1)
    tet70_t_pts, tet70_t_hvecs = _build_tet70_tutte(tet70_data)
    n1_tb, n1_thv = _normalize_with_box(tet70_t_pts, tet70_t_hvecs, cx1, cy1, cz1, rad1)
    n1_lifted = [ref.vadd(tet70_data["q_expanded"][i], tet70_data["h_norm"][i]) for i in range(70)]
    models.append({
        "id": "polyhedron_n1_70v_demaine",
        "group": "Small-n Closed 3D Polyhedra",
        "title": "n = 1: Demaine Tet70ZeroDeg3 (70v, K \u2265 2)",
        "metrics": "V = 70 rational vertices \u00b7 F = 136 triangles \u00b7 min deg = 4 \u00b7 2-Strong (28v) + 2-Weak (11v) caps (waist expanded)",
        "V": 70,
        "F": 136,
        "closed": True,
        "has_height_slider": True,
        "true_scale_visible": False,
        "height_label": "Cap Dome Relief",
        "default_height": 0.0,
        "n_rim": 4,
        "cam_iso": [1.85, 1.05, 1.30],
        "svg": "figures/examples/polyhedron_n1_70v_demaine.svg",
        "lean": "Durer/Champions/Tet70ZeroDeg3.lean",
        "base_vertices": n1_b,
        "height_vectors": n1_hv,
        "tutte_vertices": n1_tb,
        "tutte_height_vectors": n1_thv,
        "faces": [list(f) for f in tet70_data["faces"]],
        "face_groups": tet70_data["face_groups"],
        "z_norm": _normalize_z([ref.vnorm(h) for h in tet70_data["h_norm"]]),
        "face_max_angle": _max_face_angle_deg(n1_lifted, tet70_data["faces"]),
        "rim_edges": [[u, v] for (u, v) in tet70_data["rim_edges"]],
        "degrees": tet70_data["degrees"],
    })

    # 4. n = 2 sphere replication: m = 2 of 1x2 blocks (1105v, K >= 3)
    p_n2_rep = ref.build_closed_anti_durer_polyhedron(1, 2, 0.18, [0.36, -0.36], 0.50, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.05)
    models.append(_pack_polyhedron(
        "polyhedron_n2_2blocks_1105v",
        "Sphere-Replicated 3D Polyhedra",
        "n = 2: 2 \u00d7 (1\u00d72) Replicated Blocks (1,105v, K \u2265 3)",
        "m = 2 blocks of 1\u00d72 squares \u00b7 16 Barish cells \u00b7 F = 2,206 faces \u00b7 V = 1,105 rational vertices \u00b7 scale exaggerated",
        1105,
        p_n2_rep,
        "figures/examples/polyhedron_n2_2blocks_1105v.svg",
        "AntiDurer/RectangleBound.lean",
        [0.45, 1.35, -2.35],
        tmpl_tutte_uv, tmpl_tutte_hs, tmpl_faces, 0.05,
    ))

    # 5. n = 3 sphere replication: m = 3 of 1x2 blocks (1657v, K >= 4)
    p_n3_rep = ref.build_closed_anti_durer_polyhedron(1, 2, 0.17, [0.44, 0.0, -0.44], 0.48, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.05)
    models.append(_pack_polyhedron(
        "polyhedron_n3_3blocks_1657v",
        "Sphere-Replicated 3D Polyhedra",
        "n = 3: 3 \u00d7 (1\u00d72) Replicated Blocks (1,657v, K \u2265 4)",
        "m = 3 blocks of 1\u00d72 squares \u00b7 24 Barish cells \u00b7 F = 3,310 faces \u00b7 V = 1,657 rational vertices \u00b7 scale exaggerated",
        1657,
        p_n3_rep,
        "figures/examples/polyhedron_n3_3blocks_1657v.svg",
        "AntiDurer/RectangleBound.lean",
        [0.45, 1.35, -2.35],
        tmpl_tutte_uv, tmpl_tutte_hs, tmpl_faces, 0.05,
    ))

    # 6. m = 3 of 2x2 blocks (3304v, K >= 13)
    p3_2x2 = ref.build_closed_anti_durer_polyhedron(2, 2, 0.17, [0.42, 0.0, -0.42], 0.48, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.045)
    models.append(_pack_polyhedron(
        "polyhedron_p3_2x2_3304v",
        "Sphere-Replicated 3D Polyhedra",
        "n = 12: 3 \u00d7 (2\u00d72) Replicated Blocks (3,304v, K \u2265 13)",
        "m = 3 blocks of 2\u00d72 squares \u00b7 48 Barish cells \u00b7 F = 6,604 faces \u00b7 V = 3,304 rational vertices \u00b7 scale exaggerated",
        3304,
        p3_2x2,
        "figures/examples/polyhedron_n3_1102v.svg",
        "AntiDurer/RectangleBound.lean",
        [0.45, 1.35, -2.35],
        tmpl_tutte_uv, tmpl_tutte_hs, tmpl_faces, 0.045,
    ))

    # 7. Protected 1x3 Block (827v)
    b1x3 = ref.build_protected_block_mesh(1, 3, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.095)
    models.append(_pack_block(
        "block_1x3_827v",
        "Protected Rectangular Blocks & Caps",
        "Protected 1\u00d73 Block (12 cells, \u03b4 = 2)",
        "c = 12 cells (1,644 faces) \u00b7 e = 22 coarse interface edges \u00b7 V = 827 vertices \u00b7 sheet gain \u03b4 = 2c \u2212 e = 2",
        827,
        b1x3,
        "figures/examples/polyhedron_n2_828v.svg",
        "AntiDurer/RectangleCombinatorics.lean",
        tmpl_tutte_uv, tmpl_tutte_hs, tmpl_faces, 0.095,
    ))

    # 8. Protected 2x2 Block (1101v)
    b2x2 = ref.build_protected_block_mesh(2, 2, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.095)
    models.append(_pack_block(
        "block_2x2_1101v",
        "Protected Rectangular Blocks & Caps",
        "Protected 2\u00d72 Block (16 cells, \u03b4 = 4)",
        "c = 16 cells (2,192 faces) \u00b7 e = 28 coarse interface edges \u00b7 V = 1,101 vertices \u00b7 sheet gain \u03b4 = 2c \u2212 e = 4",
        1101,
        b2x2,
        "figures/examples/polyhedron_n3_1102v.svg",
        "AntiDurer/RectangleCombinatorics.lean",
        tmpl_tutte_uv, tmpl_tutte_hs, tmpl_faces, 0.095,
    ))

    # 9. Protected 4x4 Block Patch64 (4393v, gain = 24)
    b4x4 = ref.build_protected_block_mesh(4, 4, tmpl_pts2, tmpl_hs, tmpl_faces, relief_ratio=0.065)
    models.append(_pack_block(
        "block_4x4_4393v",
        "Protected Rectangular Blocks & Caps",
        "Protected 4\u00d74 Block Patch64 (64 cells, \u03b4 = 24)",
        "c = 64 cells (8,768 faces) \u00b7 e = 104 coarse edges \u00b7 V = 4,393 vertices \u00b7 asymptotic bound 4393\u2308n/24\u2309 + 1",
        4393,
        b4x4,
        "figures/protected_blocks.svg",
        "AntiDurer/Patch64.lean",
        tmpl_tutte_uv, tmpl_tutte_hs, tmpl_faces, 0.065,
    ))

    # 10. Barish 71v Cell (with area-equalized Tutte toggle)
    bar_pts3 = [(p[0], p[1], 0.0) for p in tmpl_pts2]
    bar_h3 = [(0.0, 0.0, 0.28 * h) for h in tmpl_hs]
    eq0 = (-0.5 * math.sqrt(3.0) * 0.52, -0.26, 0.0)
    eq1 = (0.5 * math.sqrt(3.0) * 0.52, -0.26, 0.0)
    eq2 = (0.0, 0.52, 0.0)
    bar_tutte3 = [
        (
            eq0[0] + u * (eq1[0] - eq0[0]) + v * (eq2[0] - eq0[0]),
            eq0[1] + u * (eq1[1] - eq0[1]) + v * (eq2[1] - eq0[1]),
            0.0,
        )
        for (u, v) in tmpl_tutte_uv
    ]
    bar_tutte_h3 = [(0.0, 0.0, 0.28 * bh) for bh in tmpl_tutte_hs]
    bar_b, bar_hv = _center_and_normalize_pair(bar_pts3, bar_h3)
    bar_t, bar_thv = _center_and_normalize_pair(bar_tutte3, bar_tutte_h3)
    models.append({
        "id": "cap_barish_71v",
        "group": "Protected Rectangular Blocks & Caps",
        "title": "Barish Certified 71-Vertex Cell (137 faces)",
        "metrics": "V = 71 (n_rim = 3) \u00b7 F = 137 triangles \u00b7 min deg_int = 3 \u00b7 overlaps in every connected development",
        "V": 71,
        "F": 137,
        "closed": False,
        "has_height_slider": True,
        "true_scale_visible": False,
        "height_label": "Normalized Z Dome",
        "default_height": 0.45,
        "default_tutte": True,
        "n_rim": 3,
        "cam_iso": [1.5, 1.85, 1.6],
        "svg": "figures/examples/polyhedron_n2_828v.svg",
        "lean": "FlatDurer/Coordinates.lean",
        "base_vertices": bar_b,
        "tutte_vertices": bar_t,
        "height_vectors": bar_hv,
        "tutte_height_vectors": bar_thv,
        "faces": [list(f) for f in tmpl_faces],
        "face_groups": [0] * 137,
        "z_norm": _normalize_z(tmpl_hs),
        "face_max_angle": _max_face_angle_deg([ref.vadd(bar_tutte3[i], bar_tutte_h3[i]) for i in range(71)], tmpl_faces),
        "rim_edges": [[0, 1], [1, 2], [2, 0]],
        "degrees": ref.vertex_degrees(71, tmpl_faces),
    })

    return models, tmpl_tutte_uv, tmpl_tutte_hs


def main() -> None:
    out_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_OUT
    out_dir.mkdir(parents=True, exist_ok=True)
    tmpl_pts2, tmpl_hs, tmpl_faces = ref.parse_barish_template()
    models, tmpl_tutte_uv, tmpl_tutte_hs = build_all_models()
    (out_dir / "barish_template.json").write_text(
        json.dumps({
            "pts2": [list(p) for p in tmpl_pts2],
            "hs": list(tmpl_hs),
            "faces": [list(f) for f in tmpl_faces],
            "tutte_pts2": [[round(p[0], 6), round(p[1], 6)] for p in tmpl_tutte_uv],
            "tutte_hs": [round(float(h), 6) for h in tmpl_tutte_hs],
        }, separators=(",", ":")),
        encoding="utf-8",
    )
    manifest = []
    for m in models:
        (out_dir / f"{m['id']}.json").write_text(
            json.dumps(m, separators=(",", ":")),
            encoding="utf-8",
        )
        manifest.append({
            "id": m["id"],
            "group": m["group"],
            "title": m["title"],
            "V": m["V"],
            "F": m["F"],
        })
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Exported {len(manifest)} viewer models + barish_template.json (with area-equalized Tutte) to {out_dir}")


if __name__ == "__main__":
    main()

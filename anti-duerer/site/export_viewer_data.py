#!/usr/bin/env python3
"""
Export compact 3D viewer JSON bundles for the Anti-Durer examples (including
n = 2, n = 3, multi-block replication, n = 1 Demaine 70v, and protected blocks)
into site/viewer/data/<id>.json plus site/viewer/data/manifest.json.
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


def _center_and_normalize_pair(base_pts, h_vecs):
    xs = [p[0] for p in base_pts]
    ys = [p[1] for p in base_pts]
    zs = [p[2] for p in base_pts]
    cx = 0.5 * (min(xs) + max(xs))
    cy = 0.5 * (min(ys) + max(ys))
    cz = 0.5 * (min(zs) + max(zs))
    centered = [(p[0] - cx, p[1] - cy, p[2] - cz) for p in base_pts]
    rad = max(ref.vnorm(p) for p in centered) or 1.0
    b_out = [[round(p[0] / rad, 5), round(p[1] / rad, 5), round(p[2] / rad, 5)] for p in centered]
    h_out = [[round(h[0] / rad, 5), round(h[1] / rad, 5), round(h[2] / rad, 5)] for h in h_vecs]
    return b_out, h_out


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
) -> dict:
    pm = poly_data["mesh"]
    base, hv = _center_and_normalize_pair(pm["pts_base"], pm["hvecs"])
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
) -> dict:
    bm = blk_data["mesh"]
    base, hv = _center_and_normalize_pair(bm["pts_base"], bm["hvecs"])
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
        "faces": [list(f) for f in bm["faces"]],
        "face_groups": bm["face_groups"],
        "z_norm": _normalize_z(bm["zvals"]),
        "face_max_angle": _max_face_angle_deg(bm["pts_lifted"], bm["faces"]),
        "rim_edges": [[u, v] for (u, v) in sorted(blk_data["coarse_edges"])],
        "degrees": degs,
    }


def build_all_models() -> list[dict]:
    tmpl_pts2, tmpl_hs, tmpl_faces = ref.parse_barish_template()
    barish_tutte = ref.tutte_embedding(71, tmpl_faces)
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
    ))

    # 3. n = 1 Demaine Tet70ZeroDeg3 (70v, K >= 2)
    n1_b, n1_hv = _center_and_normalize_pair(tet70_data["q_expanded"], tet70_data["h_norm"])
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
    ))

    # 10. Barish 71v Cell (with Tutte toggle)
    bar_pts3 = [(p[0], p[1], 0.0) for p in tmpl_pts2]
    bar_h3 = [(0.0, 0.0, 0.28 * h) for h in tmpl_hs]
    bar_tutte3 = [(0.5 * p[0] + 0.5, 0.5 * p[1] + 0.5, 0.0) for p in barish_tutte]
    bar_b, bar_hv = _center_and_normalize_pair(bar_pts3, bar_h3)
    bar_t, _ = _center_and_normalize_pair(bar_tutte3, bar_h3)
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
        "faces": [list(f) for f in tmpl_faces],
        "face_groups": [0] * 137,
        "z_norm": _normalize_z(tmpl_hs),
        "face_max_angle": _max_face_angle_deg([ref.vadd(bar_tutte3[i], bar_h3[i]) for i in range(71)], tmpl_faces),
        "rim_edges": [[0, 1], [1, 2], [2, 0]],
        "degrees": ref.vertex_degrees(71, tmpl_faces),
    })

    return models


def main() -> None:
    out_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_OUT
    out_dir.mkdir(parents=True, exist_ok=True)
    tmpl_pts2, tmpl_hs, tmpl_faces = ref.parse_barish_template()
    (out_dir / "barish_template.json").write_text(
        json.dumps({
            "pts2": [list(p) for p in tmpl_pts2],
            "hs": list(tmpl_hs),
            "faces": [list(f) for f in tmpl_faces],
        }, separators=(",", ":")),
        encoding="utf-8",
    )
    models = build_all_models()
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
    print(f"Exported {len(manifest)} viewer models to {out_dir}")


if __name__ == "__main__":
    main()

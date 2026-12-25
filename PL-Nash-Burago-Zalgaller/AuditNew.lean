module

public import PolyhedralSubdivision
public import SimplicialRefinement
public import SimultaneousJoin
public import FlatLemma
public import FacePreparation
public import StripMixing
public import SkeletonInduction

@[expose] public section

#print axioms PL.common_open_cover_of_locallyInjective
#print axioms PL.linearIsometry_extend
#print axioms PL.affineIsometry_extend
#print axioms PL.northwest_corner_exists
#print axioms PL.northwest_corner_unique
#print axioms PL.negCut_cover
#print axioms PL.single_hyperplane_refinement
#print axioms PL.finite_hyperplane_refinement
#print axioms PL.piecewiseAffine_isometry_of_hyperplanes
#print axioms PL.proper_localHomeo_bijective_of_singleton_fiber
#print axioms PL.join_comparison
#print axioms PL.join_isometry_formula
#print axioms PL.smooth_join_deriv_bounds
#print axioms PL.isClosed_polyhedralCone
#print axioms PL.vi_unique_solution_of_stronglyMonotone
#print axioms PL.vi_lipschitz_stability
#print axioms PL.lemma3_extension
#print axioms PL.lemma3_strict_short
#print axioms PL.flat_coord_identity
#print axioms PL.null_graph_flatQ
#print axioms PL.flat_short_iff_flatQ_nonneg
#print axioms PL.brehm_ray_exact
#print axioms PL.brehm_cone_polar_exact
#print axioms PL.secant_numerical_margin
#print axioms PL.tubular_center_norm_sq
#print axioms PL.tubular_full_norm_sq
#print axioms PL.corrugation_H_bounds
#print axioms PL.corrugation_leading_metric
#print axioms PL.contact_gradient_identity
#print axioms PL.mixing_derivative_defect
#print axioms PL.partial_smooth_join_deficit
#print axioms PL.independent_height_separation
#print axioms PL.markBoundSeq_mono

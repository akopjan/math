import TangentGeometry
import SectorBounds
import NormalTransport
import JoinCoverage
import SmoothJoinLocal
import IncidentFan
import CompactShort
import ActiveFrame
import SmoothGlobal
import PLJoinCoercive
import PLJoinLocal
import ActiveGeometry
import PLTangentFan
import FaceStepBase
import JoinNormalization
import SolutionAssembly
import PieceSecant
import MaximalCommit

#print axioms PL.tangentSector_eq_cone
#print axioms PL.regularExterior_isOpen
#print axioms PL.finite_sector_secant_lower
#print axioms PL.projection_transport_injective
#print axioms PL.continuous_projection_transport
#print axioms PL.continuous_gramSchmidtNormed
#print axioms PL.continuous_orthonormal_projection_transport
#print axioms PL.compact_join_domain_on
#print axioms PL.relative_coverage_of_local
#print axioms PL.lemma3_relative_extension
#print axioms PL.local_vi_of_strictDeriv
#print axioms PL.markedJoin_of_smooth_vi
#print axioms PL.smoothJoinVI_strictDeriv
#print axioms PL.local_coverage_from_joinVI
#print axioms PL.smoothJoin_local_coverage
#print axioms PL.sum_extend_weights
#print axioms PL.MarkedJoin.extend_active
#print axioms PL.MarkedJoin.unshift
#print axioms PL.MarkedJoin.local_exists_of_shifted
#print axioms PL.MarkedJoin.smooth_local_exists
#print axioms PL.SkeletonState.incident_secant_lower
#print axioms PL.SkeletonState.incident_deriv_agree
#print axioms PL.lipschitzOn_of_finite_closed_cover
#print axioms PL.short_on_compact_buffer
#print axioms PL.flat_approx_short_on_compact
#print axioms PL.exists_isometry_on_span_of_gram
#print axioms PL.exists_isometry_on_span_of_dist
#print axioms PL.exists_mass_vector
#print axioms PL.MarkedJoin.smooth_local_exists_rigid
#print axioms PL.lemma3_smooth_relative_extension
#print axioms PL.coercive_id_sub_contraction
#print axioms PL.strongMono_of_finite_closed_cover
#print axioms PL.local_pl_vi_of_contracting_pieces
#print axioms PL.pl_join_model_solver
#print axioms PL.pl_join_local_coverage
#print axioms PL.MarkedJoin.pl_local_exists
#print axioms PL.affineIndependent_chart_of_faithful
#print axioms PL.convexHull_mem_affineSpan_subface
#print axioms PL.exists_mark_mass_functional
#print axioms PL.Polyhedron.chart_vertices_independent
#print axioms PL.Polyhedron.chart_not_mem_subface_span
#print axioms PL.SkeletonState.active_mass_functional
#print axioms PL.SkeletonState.smooth_local_coverage_interior
#print axioms PL.exists_homogeneous_tangent_fan
#print axioms PL.exists_tangent_fan_of_affine_cover
#print axioms PL.MarkedJoin.pl_local_exists_of_affine_cover
#print axioms PL.lemma3_pl_relative_extension
#print axioms PL.SkeletonState.base
#print axioms PL.faceStep_isolated_vertex
#print axioms PL.stripExtension_at_vertex
#print axioms PL.piecewiseAffine_secant_deviation
#print axioms PL.piecewiseAffine_secant_lower
#print axioms PL.SkeletonState.commit_maximal_fold

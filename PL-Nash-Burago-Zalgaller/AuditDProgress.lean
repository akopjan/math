module

public import PolarContactBridge
public import ReserveShortControl
public import JoinSlopeLimit
public import DFlatApprox
public import ExteriorReserveInside
public import StableActiveLists
public import ContactDomainOverlap
public import MatrixJoinAffine
public import NormalizedContactColumns
public import PreparedDContact

@[expose] public section

#print axioms PL.polar_defect_comparison
#print axioms PL.polar_longitudinal_difference
#print axioms PL.polar_contact_relative_bound
#print axioms PL.polar_T_bound_of_metric
#print axioms PL.constraint_of_diffContact
#print axioms PL.short_on_reserve_of_local_rigid
#print axioms PL.MaximalExteriorFamily.approx_of_rigid_neighborhood
#print axioms PL.joinedMatrix
#print axioms PL.joinedMatrix_tendsto
#print axioms PL.joinedMatrix_eventual_slope
#print axioms PL.exists_DFlatOutput
#print axioms PL.exists_DFlatOutput_inside
#print axioms PL.exists_maximal_exterior_family_inside
#print axioms PL.uniform_open_admissible_property
#print axioms PL.MaximalExteriorFamily.uniform_old_active_list
#print axioms PL.compact_contact_loci_thickening
#print axioms PL.SkeletonState.closed_contact_domains_bound
#print axioms PL.contact_list_overlap_bound
#print axioms PL.joinedMatrix_affine_extension
#print axioms PL.contactColumns
#print axioms PL.contactColumns_orthonormal
#print axioms PL.contactColumns_continuousOn
#print axioms PL.contact_projection_matches
#print axioms PL.PreparedFaceState.fullDim_T_bound
#print axioms PL.PreparedFaceState.fullDim_constraint
#print axioms PL.PreparedFaceState.polar_at

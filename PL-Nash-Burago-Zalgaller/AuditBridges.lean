module

public import JoinedSlope
public import ShortExtension
public import JoinSecantTransfer
public import ContactMetricCorrection
public import ControlledExterior
public import ProjectiveCorrugationChart
public import FaceGluing
public import ContactFrameFixed
public import BoundedCorrection
public import FlatSlopeTransfer
public import SeparationSequence

@[expose] public section

#print axioms PL.joinedSlope_normalized
#print axioms PL.joinedSlope_from_eq6
#print axioms PL.ShortGraph
#print axioms PL.ShortGraph.exists_value
#print axioms PL.extend_short_on_subset
#print axioms PL.MarkedJoin.affine_eval
#print axioms PL.affine_piece_join_controlled
#print axioms PL.joined_secant_of_controlled_classes
#print axioms PL.full_defect_cross_of_contact
#print axioms PL.contact_complement_metric_correction
#print axioms PL.MaximalExteriorFamily.approx_of_short_on_reserve
#print axioms PL.projectiveChart
#print axioms PL.projectiveChartInv
#print axioms PL.projectiveChart_height
#print axioms PL.projectiveChartInv_height
#print axioms PL.projectiveChart_left_inv
#print axioms PL.projectiveChart_right_inv
#print axioms PL.projectiveChart_smooth
#print axioms PL.projectiveChartInv_smooth
#print axioms PL.projectiveChart_phase
#print axioms PL.pullback_rank_one_error
#print axioms PL.FaceRigidRepresentation.agrees
#print axioms PL.Polyhedron.glue_short_faces
#print axioms PL.contact_frame_extend_fixed
#print axioms PL.contact_frame_inner_of_dist
#print axioms PL.continuous_contact_frame_fixed
#print axioms PL.bounded_mark_correction_isometric_cover
#print axioms PL.matrix_isometricLinear
#print axioms PL.flat_constraint_joinedSlope
#print axioms PL.uniform_separation_of_no_limit_collision
#print axioms PL.MaximalExteriorFamily.Approx.weaken
#print axioms PL.MaximalExteriorFamily.separation_from_sequence

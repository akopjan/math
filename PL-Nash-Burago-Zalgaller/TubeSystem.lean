module

public import TubeCover
public import PolyhedralBridge

@[expose] public section

/-! The new exterior maps, the old and the new marks and the fold of the prepared face form
a system of joins, and this system is a skeleton state as soon as its map is locally
injective. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

/-- A short map which is isometric on a set is affine on its convex hull. -/
theorem affine_on_hull {n N : ℕ} {U : PL.𝔼 n → PL.𝔼 N} {C : Set (PL.𝔼 n)} {A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N}
    (hA : Isometry A) (hC : ∀ x ∈ C, U x = A x)
    (hU : ∀ x ∈ convexHull ℝ C, ∀ c ∈ C, ‖U x-U c‖ ≤ ‖x-c‖) : ∀ x ∈ convexHull ℝ C, U x = A x := by
  intro x hx
  set w := U x-A x with hw
  let S : Set (PL.𝔼 n) := {z | ‖w‖^2+2*⟪w,A x-A z⟫ ≤ 0}
  have hS : Convex ℝ S := by
    intro z hz z' hz' a b ha hb hab
    have h1 : A (a • z+b • z') = a • A z+b • A z' := Convex.combo_affine_apply hab
    have h2 : A x-(a • A z+b • A z') = a • (A x-A z)+b • (A x-A z') := by
      have : A x = a • A x+b • A x := by rw [← add_smul,hab,one_smul]
      conv_lhs => rw [this]
      simp only [smul_sub]; abel
    change ‖w‖^2+2*⟪w,A x-A (a • z+b • z')⟫ ≤ 0
    rw [h1,h2,inner_add_right,inner_smul_right,inner_smul_right]
    have hz : ‖w‖^2+2*⟪w,A x-A z⟫ ≤ 0 := hz
    have hz' : ‖w‖^2+2*⟪w,A x-A z'⟫ ≤ 0 := hz'
    have h3 := mul_le_mul_of_nonneg_left hz ha
    have h4 := mul_le_mul_of_nonneg_left hz' hb
    have h5 : ‖w‖^2 = a*‖w‖^2+b*‖w‖^2 := by rw [← add_mul,hab,one_mul]
    rw [h5]; nlinarith
  have h1 : C ⊆ S := fun c hc => by
    have h2 := hU x hx c hc
    rw [hC c hc] at h2
    have h3 : ‖x-c‖ = ‖A x-A c‖ := by rw [← dist_eq_norm,← dist_eq_norm,hA.dist_eq]
    have h4 : U x-A c = w+(A x-A c) := by rw [hw]; abel
    rw [h3,h4] at h2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_add_sq_real] at h5
    change ‖w‖^2+2*⟪w,A x-A c⟫ ≤ 0
    linarith
  have h2 : ‖w‖^2+2*⟪w,A x-A x⟫ ≤ 0 := convexHull_min h1 hS hx
  rw [sub_self,inner_zero_right,mul_zero,add_zero] at h2
  have h3 : ‖w‖ = 0 := by
    have := sq_nonneg ‖w‖
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 this)
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

namespace Tube.Step
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ} {D : Tube P lam T s}
  (E : D.Step)

/-- Every point of the face lies in the hull of a rigid set of marks. -/
theorem fold_strip {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) : ∃ I : Set (P.state.faceMarks τ ⊕ E.Z.S.V),
    (∀ l ∈ I, ∀ l' ∈ I, ‖E.Z.S.vals l-E.Z.S.vals l'‖ = ‖E.Z.S.pts l-E.Z.S.pts l'‖) ∧
    D.C.pt (org X τ) (X.chart τ x) 0 ∈ convexHull ℝ (E.Z.S.pts '' I) := by
  classical
  obtain ⟨J,h1,h2,h3⟩ := E.cov_ax x hx
  let R := E.Z.S.run
  have hyD : J.y ∈ D.f.D := Family.core_D (D.core₁ _ (D.B₁_cl (D.B₀_B₁ h1)) (by rw [h2]) (by rw [h2]; exact D.r₀_pos.le))
  have hy : J.y ∈ R.adm := by
    refine ⟨by rw [E.Z.S.run_D]; exact hyD,(E.Z.S.run_H _).mpr (by rw [D.hν]; exact h2),?_⟩
    rw [E.Z.S.run_U,E.Z.S.run_p,E.Z.S.run_q]; exact J.admissible
  obtain ⟨f₀,hf₀⟩ := R.forms_nonempty (R.adm_nhds hy)
  have hiso := R.form_isom hf₀
  -- strip marks and marks of the face
  let I₀ : Set (P.state.faceMarks τ ⊕ E.Z.S.V) :=
    {l | (∀ i, l = Sum.inl i → 0 < J.weight (some i)) ∧ ∀ a, l = Sum.inr a → a.1 ∈ R.cell J.y}
  have hUR : R.U = E.Z.S.U := E.Z.S.run_U
  have hcell (a) (ha : a ∈ R.cell J.y) : (∀ b ∈ R.cell J.y, ‖E.Z.S.U a-E.Z.S.U b‖ = ‖a-b‖) ∧
      ∀ i, 0 < J.weight (some i) → ‖E.Z.S.U a-D.S.q i‖ = ‖a-D.S.p i‖ := by
    refine ⟨fun b hb => ?_,fun i hi => ?_⟩
    · rw [← hUR,ha.2.1 f₀ hf₀,hb.2.1 f₀ hf₀,← dist_eq_norm,← dist_eq_norm,hiso.dist_eq]
    · have h4 : i ∈ R.act J.y := by
        change ‖R.U J.y-R.q i‖ = ‖J.y-R.p i‖
        rw [hUR,E.Z.S.run_p,E.Z.S.run_q]; exact J.contact i hi
      have h5 := ha.2.2 h4
      change ‖R.U a-R.q i‖ = ‖a-R.p i‖ at h5
      rwa [hUR,E.Z.S.run_p,E.Z.S.run_q] at h5
  have hrig : ∀ l ∈ I₀, ∀ l' ∈ I₀, ‖E.Z.S.vals l-E.Z.S.vals l'‖ = ‖E.Z.S.pts l-E.Z.S.pts l'‖ := by
    rintro (i | a) hl (j | b) hl'
    · exact (J.rigid i j (hl.1 i rfl) (hl'.1 j rfl)).symm
    · change ‖D.S.q i-E.Z.S.U b.1‖ = ‖D.S.p i-b.1‖
      rw [norm_sub_rev,norm_sub_rev (D.S.p i)]
      exact (hcell _ (hl'.2 b rfl)).2 i (hl.1 i rfl)
    · exact (hcell _ (hl.2 a rfl)).2 j (hl'.1 j rfl)
    · exact (hcell _ (hl.2 a rfl)).1 _ (hl'.2 b rfl)
  have hhull : J.point ∈ convexHull ℝ (E.Z.S.pts '' I₀) := by
    have hc := convex_convexHull ℝ (E.Z.S.pts '' I₀)
    have h4 : J.y ∈ convexHull ℝ (E.Z.S.pts '' I₀) := by
      refine convexHull_mono ?_ (R.mem_hull hy)
      rintro a ⟨ha,hac⟩
      exact ⟨Sum.inr ⟨a,E.Z.S.mem_V.mpr ha⟩,⟨fun i hi => (by cases hi),fun b hb => by
        rw [← Sum.inr.inj hb]; exact hac⟩,rfl⟩
    have h5 : J.point = ∑ i ∈ Finset.univ.filter (fun i => 0 < J.weight i), J.weight i • J.source i := by
      change ∑ i, J.weight i • J.source i = _
      symm
      refine Finset.sum_filter_of_ne (p := fun i => 0 < J.weight i) fun i _ hi => ?_
      exact lt_of_le_of_ne (J.nonneg i) fun h => hi (by rw [← h,zero_smul])
    have h6 : ∑ i ∈ Finset.univ.filter (fun i => 0 < J.weight i), J.weight i = 1 := by
      rw [← J.total]
      exact Finset.sum_filter_of_ne fun i _ hi => lt_of_le_of_ne (J.nonneg i) (Ne.symm hi)
    rw [h5]
    refine hc.sum_mem (fun i _ => J.nonneg i) h6 fun i hi => ?_
    have hi := (Finset.mem_filter.mp hi).2
    cases i with
    | none => exact h4
    | some i =>
      exact subset_convexHull ℝ _ ⟨Sum.inl i,⟨fun j hj => by rw [← Sum.inl.inj hj]; exact hi,
        fun b hb => by cases hb⟩,rfl⟩
  exact ⟨I₀,hrig,h3 ▸ hhull⟩

/-- The fold is affine on finitely many polytopes which cover the face. -/
theorem fold_piece {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) : ∃ I : Set E.Ix,
    (∀ i ∈ I, E.pnt i ∈ simplex τ.val) ∧
    (∀ i ∈ I, ∀ j ∈ I, ‖E.val i-E.val j‖ = ‖X.chart τ (E.pnt i)-X.chart τ (E.pnt j)‖) ∧
    X.chart τ x ∈ convexHull ℝ ((fun i => X.chart τ (E.pnt i)) '' I) := by
  obtain ⟨I₀,hrig,hhull⟩ := E.fold_strip hx
  refine ⟨E.ixs '' I₀,?_,?_,?_⟩
  · rintro _ ⟨l,_,rfl⟩; exact (E.ixs_spec l).1
  · rintro _ ⟨l,hl,rfl⟩ _ ⟨l',hl',rfl⟩
    obtain ⟨a1,a2,a3⟩ := E.ixs_spec l
    obtain ⟨b1,b2,b3⟩ := E.ixs_spec l'
    have h4 := hrig l hl l' hl'
    rw [a3,b3,a2,b2,D.C.pt_dist (o := org X τ) (chart_mem_plane a1) (chart_mem_plane b1)] at h4
    exact h4
  · let ψ : PL.𝔼 τ.val.card →ᵃ[ℝ] PL.𝔼 n :=
      D.C.E.toLinearMap.toAffineMap+AffineMap.const ℝ (PL.𝔼 τ.val.card) (org X τ)
    have hψ (W) : ψ W = D.C.ft (org X τ) W := by
      change D.C.E W+org X τ = org X τ+D.C.E W
      exact add_comm _ _
    have h4 : ψ (D.C.pt (org X τ) (X.chart τ x) 0) ∈ convexHull ℝ (ψ '' (E.Z.S.pts '' I₀)) := by
      rw [← AffineMap.image_convexHull]; exact mem_image_of_mem _ hhull
    have h5 : ψ (D.C.pt (org X τ) (X.chart τ x) 0) = X.chart τ x := by
      rw [hψ]; exact D.C.ft_pt (chart_mem_plane hx) 0
    have h6 : ψ '' (E.Z.S.pts '' I₀) = (fun i => X.chart τ (E.pnt i)) '' (E.ixs '' I₀) := by
      rw [image_image,image_image]
      refine image_congr fun l _ => ?_
      obtain ⟨a1,a2,_⟩ := E.ixs_spec l
      change ψ (E.Z.S.pts l) = X.chart τ (E.pnt (E.ixs l))
      rw [hψ,a2]; exact D.C.ft_pt (chart_mem_plane a1) 0
    rw [← h5,← h6]; exact h4

/-- The fold is isometric on the cells of finitely many hyperplanes. -/
theorem fold_isom (hle : n ≤ N) (P' : C(X,PL.𝔼 N)) (hP' : ∀ x : X, x.val ∈ simplex τ.val → P' x = E.fold x.val) :
    ∃ H : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ), ∀ s : H → Bool,
      let C := {x ∈ simplex τ.val | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
      C.Nonempty → ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧
        ∀ x : X, x.val ∈ C → P' x = A (X.chart τ x.val) := by
  classical
  let U : PL.𝔼 n → PL.𝔼 N := fun s => E.Z.S.P (D.C.pt (org X τ) s 0)
  have hUc : Continuous U := E.Z.S.lipP.continuous.comp
    (D.C.pt_continuous.comp (continuous_id.prodMk continuous_const))
  have hUe (x : PL.𝔼 X.m) : E.fold x = U (X.chart τ x) := rfl
  let Rig (I : Set E.Ix) : Prop := (∀ i ∈ I, E.pnt i ∈ simplex τ.val) ∧
    ∀ i ∈ I, ∀ j ∈ I, ‖E.val i-E.val j‖ = ‖X.chart τ (E.pnt i)-X.chart τ (E.pnt j)‖
  let c (I : Set E.Ix) : Set (PL.𝔼 n) := (fun i => X.chart τ (E.pnt i)) '' I
  have haff (I : Set E.Ix) : ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧ (Rig I → ∀ y ∈ convexHull ℝ (c I), U y = A y) := by
    by_cases hI : Rig I
    · obtain ⟨A,hA,hA'⟩ := affine_isometry_of_isometric_set hle U (c I) (by
        rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
        change ‖E.fold (E.pnt i)-E.fold (E.pnt j)‖ = _
        rw [E.fold_pnt (hI.1 i hi),E.fold_pnt (hI.1 j hj)]
        exact hI.2 i hi j hj)
      refine ⟨A,hA,fun _ => affine_on_hull hA hA' ?_⟩
      rintro y hy _ ⟨i,hi,rfl⟩
      have h1 : convexHull ℝ (c I) ⊆ X.chart τ '' simplex τ.val :=
        convexHull_min (by rintro _ ⟨i,hi,rfl⟩; exact mem_image_of_mem _ (hI.1 i hi))
          ((convex_convexHull ℝ _).affine_image (X.chart τ))
      obtain ⟨x,hx,rfl⟩ := h1 hy
      exact E.fold_short hx (hI.1 i hi)
    · obtain ⟨A,hA,_⟩ := affine_isometry_of_isometric_set hle U ∅ (by simp)
      exact ⟨A,hA,fun h => (hI h).elim⟩
  choose A hA hA' using haff
  refine hyperplanes_for_simplex_isom X τ P' U hUc.continuousOn (fun x hx => (hP' x hx).trans (hUe _))
    (fun I : Set E.Ix => if Rig I then convexHull ℝ (c I) else ∅) A ?_ fun I => ?_
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨I,h1,h2,h3⟩ := E.fold_piece hx
    refine mem_iUnion.mpr ⟨I,?_⟩
    rw [if_pos (show Rig I from ⟨h1,h2⟩)]; exact h3
  · by_cases hI : Rig I
    · rw [if_pos hI]
      exact ⟨((toFinite (c I)).isCompact_convexHull (𝕜 := ℝ)).isClosed,convex_convexHull ℝ _,hA I,hA' I hI⟩
    · rw [if_neg hI]
      exact ⟨isClosed_empty,convex_empty,hA I,fun y hy => hy.elim⟩

/-- The number of marks. -/
abbrev M : ℕ := Fintype.card E.Ix

/-- The list of marks. -/
def enum : Fin E.M ≃ E.Ix := (Fintype.equivFin E.Ix).symm

theorem ne_of {σ : X.K.faces} (hσ : σ.val ∉ E.S') : σ.val ≠ τ.val ∧ σ.val ∉ P.state.S :=
  ⟨fun h => hσ (h ▸ Finset.mem_insert_self _ _),fun h => hσ (Finset.mem_insert_of_mem h)⟩

/-- The system of joins. -/
def sys : JoinSystem X N (Fin E.M) where
  S := E.S'
  S_sub := fun σ hσ => by
    rcases Finset.mem_insert.mp hσ with rfl | h
    · exact τ.property
    · exact P.state.S_sub σ h
  g := E.g
  g_short := fun σ hσ x hx y hy => E.g_short hσ hx hy
  p := fun i => E.pnt (E.enum i)
  p_mem := fun i => E.pnt_mem (E.enum i)
  V := E.V
  E := E.Adm
  compact := fun σ hσ => E.Adm_compact (E.ne_of hσ).2
  cont := fun σ hσ y hy =>
    (E.point_data (E.ne_of hσ).2 (E.ne_of hσ).1 hy).1.1.continuousAt.continuousWithinAt
  image := fun σ hσ y hy => E.Adm_image (E.ne_of hσ).2 (E.ne_of hσ).1 hy
  adm := fun σ hσ y hy i hi => by
    rw [E.g_pnt]; exact E.Adm_marks (E.ne_of hσ).2 (E.ne_of hσ).1 hy (E.enum i) hi
  short := fun σ hσ y hy z hz => by
    rcases eq_or_ne y z with rfl | hne
    · rw [sub_self,sub_self,norm_zero,norm_zero]
    · exact (E.pair (E.ne_of hσ).2 hy hz hne).le
  compat := fun σ θ hσ hθ x hx hx' h1 h2 => E.compat (E.ne_of hσ).2 (E.ne_of hσ).1 (E.ne_of hθ).2
    (E.ne_of hθ).1 hx hx' (E.zc_near (E.ne_of hσ).2 h1).self_of_nhds (E.zc_near (E.ne_of hθ).2 h2).self_of_nhds
  trace := fun σ ρ hσ hρ hsub x hx h => (E.trace (E.ne_of hσ).2 (E.ne_of hρ).1 hsub hx).mp h
  marks_short := fun σ hσ i j hi hj => by
    rw [E.g_pnt (E.enum i)]
    exact E.mark_near hσ (E.enum i) hi hj (E.pnt_mem _)
  mark_near := fun σ hσ i hi x hx h => by
    rw [E.g_pnt (E.enum i)]
    exact E.mark_near hσ (E.enum i) hi hx h
  base := fun σ hσ => by
    obtain ⟨x,hx,_,h⟩ := E.Adm_image (E.ne_of hσ).2 (E.ne_of hσ).1 (E.bary (E.ne_of hσ).2 (E.ne_of hσ).1).1
    exact ⟨x,hx,h⟩
  cover := fun σ hσ x hx hxS => by
    classical
    obtain ⟨y,hy,κ₀,_,φ,ρ,w,h1,h2,h3,h4,h5,h6⟩ := E.covered hσ hx hxS
    obtain ⟨J,k1,k2,k3,_⟩ := exists_join (fun i : Fin E.M => E.pnt (E.enum i) ∈ simplex σ.val)
      (fun i => X.chart σ (E.pnt (E.enum i))) (fun i => E.g (E.pnt (E.enum i))) (E.V σ) y
      (φ := fun l => E.enum.symm (φ l)) (E.enum.symm.injective.comp h1) h2 h3 h4
      (fun l hl => by
        rw [Equiv.apply_symm_apply,E.g_pnt]; exact h5 l hl)
      (fun i hi => by
        rw [E.g_pnt]; exact E.Adm_marks (E.ne_of hσ).2 (E.ne_of hσ).1 hy (E.enum i) hi)
      (fun i j hi hj hc hc' => by
        rw [E.g_pnt] at hc hc' ⊢
        rw [E.g_pnt]
        exact E.rigid hσ hy _ _ hi hj hc hc')
    refine ⟨J,?_,by rw [k1]; exact hy,k2⟩
    rw [k3,h6]
    simp only [Equiv.apply_symm_apply]

theorem sys_defect {σ : X.K.faces} {i : Fin E.M} {y : PL.𝔼 n} :
    contactDefect X σ (E.sys.V σ) (E.sys.mark i) y = 0 ↔
      ‖E.V σ y-E.val (E.enum i)‖ = ‖y-X.chart σ (E.pnt (E.enum i))‖ := by
  rw [← E.g_pnt]; exact JoinSystem.defect_zero

/-- The old marks among a set of new ones. -/
def oldI (I : Finset (Fin E.M)) : Finset (Fin P.state.numMarks) := I.preimage (fun k => E.enum.symm (Sum.inl k))
  (E.enum.symm.injective.comp Sum.inl_injective).injOn

theorem mem_oldI {I : Finset (Fin E.M)} {k : Fin P.state.numMarks} :
    k ∈ E.oldI I ↔ ∃ i ∈ I, E.enum i = Sum.inl k := by
  unfold oldI
  rw [Finset.mem_preimage]
  constructor
  · exact fun h => ⟨_,h,E.enum.apply_symm_apply _⟩
  · rintro ⟨i,hi,he⟩; rw [← he,E.enum.symm_apply_apply]; exact hi

theorem oldI_set {I : Finset (Fin E.M)} (h : ∀ i ∈ I, ∃ k, E.enum i = Sum.inl k) {Y : Type*}
    (f : PL.𝔼 X.m → Y) : {v | ∃ i ∈ I, v = f (E.sys.mark i).p} =
      {v | ∃ k ∈ E.oldI I, v = f (P.state.marks k).p} := by
  ext v; constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨k,hk⟩ := h i hi
    refine ⟨k,E.mem_oldI.mpr ⟨i,hi,hk⟩,?_⟩
    change f (E.pnt (E.enum i)) = _
    rw [hk]; rfl
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨i,hi,he⟩ := E.mem_oldI.mp hk
    refine ⟨i,hi,?_⟩
    change _ = f (E.pnt (E.enum i))
    rw [he]; rfl

/-- At points of the old kind all active marks are old. -/
theorem old_active {σ : X.K.faces} {y : PL.𝔼 n} (h2 : E.V σ y = P.state.extMap σ y)
    (h3 : ∀ a, E.pnt (Sum.inr a) ∈ simplex σ.val →
        ‖E.V σ y-E.val (Sum.inr a)‖ < ‖y-X.chart σ (E.pnt (Sum.inr a))‖) (j : E.Ix)
    (hj : E.pnt j ∈ simplex σ.val) (hc : ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖) :
    ∃ k, j = Sum.inl k ∧ (P.state.marks k).p ∈ simplex σ.val ∧
      contactDefect X σ (P.state.extMap σ) (P.state.marks k) y = 0 := by
  rcases j with k | a
  · exact ⟨k,rfl,hj,contactDefect_zero_iff.mpr (by rw [← h2]; exact hc)⟩
  · exact absurd hc (h3 a hj).ne

/-- Active marks in the tube as marks of the strip. -/
theorem T_strip {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ E.T σ h) (j : E.Ix)
    (hj : E.pnt j ∈ simplex σ.val) (hc : ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖) :
    E.pnt j ∈ simplex τ.val ∧ ∃ l, E.Z.S.pts l = D.C.pt (org X τ) (X.chart τ (E.pnt j)) 0 ∧
      E.Z.S.vals l = E.val j ∧
      ‖E.Z.Vt (D.cof σ h) D.C y-E.Z.S.vals l‖ = ‖stp D.C σ y-E.Z.S.pts l‖ := by
  have hj' := E.T_active h hy j hj hc
  obtain ⟨l,h1,h2⟩ := E.to_strip hj'
  refine ⟨hj',l,h1,h2,?_⟩
  rw [E.T_val h hy,stp_mark_dist D.C h.subset (E.T_at h hy).pos hj'] at hc
  rw [h1,h2]; exact hc

/-- The number of active marks. -/
theorem card_active {σ : X.K.faces} (hσ : σ.val ∉ E.S') {y : PL.𝔼 n} (hy : y ∈ E.Adm σ) (F : Finset E.Ix)
    (hF : ∀ j ∈ F, E.pnt j ∈ simplex σ.val ∧ ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖) :
    F.card ≤ P.state.maxActiveMarks+2^(s+P.state.maxActiveMarks) := by
  classical
  rw [← Finset.card_toLeft_add_card_toRight]
  obtain ⟨hne,hσ'⟩ := E.ne_of hσ
  rcases E.kinds hσ' hne hy with ⟨h1,h2,_,h3⟩ | ⟨h,h1,_,_⟩
  · refine Nat.add_le_add ?_ ?_
    · refine le_trans (Finset.card_le_card fun k hk => ?_) (P.state.activeMarks_card_le σ hσ' y h1)
      obtain ⟨a1,a2⟩ := hF _ (Finset.mem_toLeft.mp hk)
      obtain ⟨k',b1,b2,b3⟩ := E.old_active h2.self_of_nhds h3 _ a1 a2
      obtain rfl := Sum.inl.inj b1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b2,b3⟩
    · have : F.toRight = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        obtain ⟨a1,a2⟩ := hF _ (Finset.mem_toRight.mp ha)
        exact absurd a2 (h3 a a1).ne
      rw [this,Finset.card_empty]; exact Nat.zero_le _
  · have hA := E.T_at h h1
    obtain ⟨t,ht,_,ho⟩ := hA.out D.hν D.am0 D.am1 h1.2.2.2.2
    refine Nat.add_le_add ?_ ?_
    · obtain ⟨t',ht',hact⟩ := ho.act
      rw [D.hA] at ht'
      refine le_trans (Finset.card_le_card fun k hk => ?_)
        (P.state.activeMarks_card_le τ D.notS (D.C.ft (org X τ) t') ht'.2)
      obtain ⟨a1,a2⟩ := hF _ (Finset.mem_toLeft.mp hk)
      obtain ⟨b1,l,b2,b3,b4⟩ := E.T_strip h h1 _ a1 a2
      let i : P.state.faceMarks τ := ⟨k,mem_faceMarks b1⟩
      have b5 : ‖E.Z.Vt (D.cof σ h) D.C y-D.S.q i‖ = ‖stp D.C σ y-D.S.p i‖ := by
        rw [b2,b3] at b4
        rw [D.hp,D.hq]; exact b4
      have b6 := hact i b5
      rw [D.hF,D.hp,D.hq] at b6
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b1,(P.axis_contact D.C ht'.1 i).mp b6⟩
    · obtain ⟨z,hz,hcom⟩ := ho.common
      have h4 := E.Z.S.count t ht z hz (F.toRight.image Subtype.val) (fun a ha => by
        obtain ⟨a',_,rfl⟩ := Finset.mem_image.mp ha
        exact E.Z.S.mem_V.mp a'.2) (fun a ha => by
        obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
        refine hcom a'.1 a'.2 ?_
        obtain ⟨a1,a2⟩ := hF _ (Finset.mem_toRight.mp ha')
        obtain ⟨b1,l,b2,b3,b4⟩ := E.T_strip h h1 _ a1 a2
        obtain ⟨b5,b6,b7⟩ := E.ixs_spec (Sum.inr a')
        rw [b2,b3] at b4
        have b8 : E.Z.S.pts (Sum.inr a') = a'.1 := rfl
        rw [b8] at b6
        have b6' : a'.1 = D.C.pt (org X τ) (X.chart τ (E.pnt (Sum.inr a'))) 0 := b6
        rw [← b6'] at b4
        exact b4)
      rw [Finset.card_image_of_injective _ Subtype.val_injective,D.hm] at h4
      exact h4

end Tube.Step
end PL
module

public import JoinCoverage
public import JoinNormalization
public import SmoothJoinLocal

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped BigOperators Classical
namespace PL

/-- Only the marks contained in the chosen face are relevant. This finite
indexing set keeps admissibility meaningful at boundary points. -/
def SkeletonState.faceMarks {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis) (σ : X.K.faces) :
    Finset (Fin st.numMarks) :=
  Finset.univ.filter (fun i => (st.marks i).p ∈ simplex σ.val)

theorem SkeletonState.faceMarks_mem {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis) (σ : X.K.faces)
    (i : st.faceMarks σ) : (st.marks i.val).p ∈ simplex σ.val :=
  (Finset.mem_filter.mp i.property).2

/-- Barycenter belongs to the simplex; in the inductive state it is
admissible, hence outside every previously processed face. -/
theorem SkeletonState.barycenter_admissible {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    faceBarycenter σ.val ∈ simplex σ.val ∧
    X.chart σ (faceBarycenter σ.val) ∈ st.extAdm σ := by
  have hcard : 0 < (σ.val.card : ℝ) := by
    exact_mod_cast (X.K.nonempty_of_mem_faces σ.property).card_pos
  have hb : faceBarycenter σ.val ∈ simplex σ.val := by
    unfold faceBarycenter simplex
    apply Finset.centerMass_id_mem_convexHull
    · intro _ _; positivity
    · simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_inv_cancel₀ hcard.ne']
      norm_num
  have hh := st.barycenter_strict_adm σ hσ
  refine ⟨hb,?_⟩
  rw [st.extAdm_eq σ hσ]
  exact ⟨hh.1,⟨mem_image_of_mem _ hb,fun i hi => (hh.2.1 i hi).le⟩⟩

/-- Unprocessed points are dense throughout an unprocessed simplex.
The segment to a strictly admissible barycenter has no processed point
except possibly its far endpoint. -/
theorem SkeletonState.dense_unprocessed_in_face {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    simplex σ.val ⊆ closure {x ∈ simplex σ.val | ∀ ω ∈ st.S, x ∉ simplex ω} := by
  classical
  obtain ⟨hb,hba⟩ := st.barycenter_admissible σ hσ
  let b := faceBarycenter σ.val
  intro x hx
  have hsub : openSegment ℝ x b ⊆ {x ∈ simplex σ.val | ∀ ω ∈ st.S, x ∉ simplex ω} := by
    intro z hz
    obtain ⟨a,c,ha,hc,hs,rfl⟩ := hz
    have hconv : a • x+c • b ∈ simplex σ.val :=
      (convex_convexHull ℝ _ ) hx hb ha.le hc.le hs
    refine ⟨hconv,?_⟩
    intro ω hω hzω
    let p : Fin 2 → PL.𝔼 X.m := ![x,b]
    let w : Fin 2 → ℝ := ![a,c]
    have hw : ∀ i, 0 ≤ w i := by
      intro i; fin_cases i
      · exact ha.le
      · exact hc.le
    have ht : ∑ i,w i = 1 := by simpa [w,Fin.sum_univ_two] using hs
    have hp : ∀ i, p i ∈ simplex σ.val := by
      intro i; fin_cases i
      · exact hx
      · exact hb
    have hpt : ∑ i, w i • p i ∈ simplex σ.val ∩ simplex ω := by
      simpa [p,w,Fin.sum_univ_two] using (show a • x+c • b ∈ simplex σ.val ∩ simplex ω from ⟨hconv,hzω⟩)
    have h := positive_weight_mem_common_face X σ ⟨ω,st.S_sub ω hω⟩ p w hw ht hp hpt 1 hc
    exact st.extAdm_disjoint_S σ hσ b hb hba ω hω h.2
  exact closure_mono hsub (segment_subset_closure_openSegment (left_mem_segment ℝ x b))

/-- The actual old state supplies a marked join with all its face marks
at every unprocessed point. Inactive marks outside the face are removed
from the finite list, not subjected to extraneous inequalities. -/
theorem SkeletonState.old_join_repr {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S) (x : X)
    (hx : x.val ∈ simplex σ.val) (hnot : ∀ ω ∈ st.S, x.val ∉ simplex ω) :
    ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (st.extMap σ),
      J.y ∈ st.extAdm σ ∧ 0 < J.weight none ∧ J.point = X.chart σ x.val ∧ J.image = st.P x := by
  classical
  obtain ⟨y,r,w,hy,hr,hn,hact,ht,hxj,hPj⟩ := st.P_join_repr σ hσ x hx hnot
  let I := st.faceMarks σ
  have hz : ∀ i ∉ I, w i = 0 := by
    intro i hi
    by_contra h
    have hp := (hact i (lt_of_le_of_ne (hn i) (Ne.symm h))).1
    exact hi (by simp [I,SkeletonState.faceMarks,hp])
  have hsum (G : Type) [AddCommMonoid G] [Module ℝ G] (g : Fin st.numMarks → G) :
      ∑ i, w i • g i = ∑ i : I, w i.val • g i.val :=
    sum_extend_weights I w (fun i => w i.val) (fun _ => rfl) hz g
  have hsum1 : ∑ i, w i = ∑ i : I,w i.val := by simpa using hsum ℝ (fun _ => (1:ℝ))
  have hc (i : I) : ‖st.extMap σ y-(st.marks i.val).q‖ ≤ ‖y-X.chart σ (st.marks i.val).p‖ := by
    have ha := ((st.extAdm_eq σ hσ) ▸ hy).2.2 i.val (st.faceMarks_mem σ i)
    unfold contactDefect at ha
    rw [dist_eq_norm,dist_eq_norm] at ha
    nlinarith [norm_nonneg (st.extMap σ y-(st.marks i.val).q),norm_nonneg (y-X.chart σ (st.marks i.val).p)]
  have he (i : I) (hi : 0 < w i.val) :
      ‖st.extMap σ y-(st.marks i.val).q‖ = ‖y-X.chart σ (st.marks i.val).p‖ := by
    have hh := (hact i.val hi).2
    unfold contactDefect at hh
    rw [dist_eq_norm,dist_eq_norm] at hh
    nlinarith [norm_nonneg (st.extMap σ y-(st.marks i.val).q),norm_nonneg (y-X.chart σ (st.marks i.val).p)]
  have hrigid (i j : I) (hi : 0 < w i.val) (hj : 0 < w j.val) :
      ‖X.chart σ (st.marks i.val).p-X.chart σ (st.marks j.val).p‖ =
        ‖(st.marks i.val).q-(st.marks j.val).q‖ := by
    let A := Finset.univ.filter fun i : Fin st.numMarks =>
      (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) y = 0
    have hi' : i.val ∈ A := by simp [A,hact i.val hi]
    have hj' : j.val ∈ A := by simp [A,hact j.val hj]
    obtain ⟨_,_,_,_,hh⟩ := st.active_in_processed_face σ hσ y hy ⟨i.val,hi'⟩
    simpa [dist_eq_norm] using (hh i.val hi' j.val hj').symm
  let J : MarkedJoin (fun i : I => X.chart σ (st.marks i.val).p)
      (fun i : I => (st.marks i.val).q) (st.extMap σ) :=
    { y := y
      weight := fun i => i.elim r (fun j => w j.val)
      nonneg := fun i => by cases i with
        | none => exact hr.le
        | some i => exact hn i.val
      total := by
        rw [Fintype.sum_option]
        change r + ∑ i : I, w i.val = 1
        rw [← hsum1]
        exact ht
      admissible := hc
      contact := he
      rigid := hrigid }
  refine ⟨J,hy,hr,?_,?_⟩
  · unfold MarkedJoin.point barycenter
    rw [Fintype.sum_option]
    change r • y + (∑ i : I, w i.val • X.chart σ (st.marks i.val).p) = _
    rw [← hsum (PL.𝔼 n) (fun i => X.chart σ (st.marks i).p)]
    exact hxj.symm
  · unfold MarkedJoin.image barycenter
    rw [Fintype.sum_option]
    change r • st.extMap σ y + (∑ i : I, w i.val • (st.marks i.val).q) = _
    rw [← hsum (PL.𝔼 N) (fun i => (st.marks i).q)]
    exact hPj.symm

/-- The compact old join graph also covers the processed boundary of an
unprocessed face. The same mark list and exterior map can therefore be
used for uniform comparison with a new flat fold on the entire face. -/
theorem SkeletonState.old_join_repr_closed {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S) (x : X)
    (hx : x.val ∈ simplex σ.val) :
    ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (st.extMap σ),
      J.y ∈ st.extAdm σ ∧ J.point = X.chart σ x.val ∧ J.image = st.P x := by
  classical
  let p : st.faceMarks σ → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : st.faceMarks σ → PL.𝔼 N := fun i => (st.marks i.val).q
  let U := st.extMap σ
  let K := st.extAdm σ
  let D := {z : PL.𝔼 n | ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = z}
  obtain ⟨c,hc,hc',hshort⟩ := st.extMap_strict_short σ hσ
  have hU : LipschitzOnWith ⟨c,hc⟩ U K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    exact hshort u (st.extAdm_sub σ hσ hu) v (st.extAdm_sub σ hσ hv)
  have hD : IsClosed D :=
    (compact_join_domain_on p q U K (st.extAdm_compact σ hσ) hU.continuousOn).isClosed
  have hsub : {z ∈ simplex σ.val | ∀ ω ∈ st.S, z ∉ simplex ω} ⊆ (X.chart σ) ⁻¹' D := by
    rintro z ⟨hz,hnot⟩
    let z' : X := ⟨z,X.K.convexHull_subset_space σ.property hz⟩
    obtain ⟨J,hJy,_,hJp,_⟩ := st.old_join_repr σ hσ z' hz hnot
    exact ⟨J,hJy,hJp⟩
  have hcov := closure_minimal hsub (hD.preimage (X.chart σ).continuous_of_finiteDimensional)
  obtain ⟨J,hJy,hJp⟩ := hcov (st.dense_unprocessed_in_face σ hσ hx)
  refine ⟨J,hJy,hJp,?_⟩
  have hy : J.y ∈ (X.chart σ) '' simplex σ.val := by
    have hh : J.y ∈ st.extAdm σ := hJy
    rw [st.extAdm_eq σ hσ] at hh
    exact hh.2.1
  obtain ⟨y,hy,hyJ⟩ := hy
  let y' : X := ⟨y,X.K.convexHull_subset_space σ.property hy⟩
  apply J.realized_by_short (st.P x)
  intro i _
  rw [hJp]
  cases i with
  | none =>
    have hP := st.P_short σ y' x hy hx
    have hyadm : X.chart σ y ∈ st.extAdm σ := by rw [hyJ]; exact hJy
    have hmap := st.P_eq_extMap σ hσ y' hy hyadm
    rw [hmap,dist_eq_norm,dist_eq_norm] at hP
    simpa [MarkedJoin.source,MarkedJoin.target,U,y',hyJ] using hP
  | some i =>
    have hP := st.P_short σ ⟨(st.marks i.val).p,(st.marks i.val).mem_space⟩ x
      (st.faceMarks_mem σ i) hx
    rw [← st.marks_eq_P i.val,dist_eq_norm,dist_eq_norm] at hP
    simpa [MarkedJoin.source,MarkedJoin.target,p,q] using hP

/-- All marks belonging to a face are short with respect to each other,
including marks which are never simultaneously active. -/
theorem SkeletonState.face_marks_short {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (i j : st.faceMarks σ) :
    ‖(st.marks i.val).q-(st.marks j.val).q‖ ≤
      ‖X.chart σ (st.marks i.val).p-X.chart σ (st.marks j.val).p‖ := by
  have h := st.P_short σ ⟨(st.marks i.val).p,(st.marks i.val).mem_space⟩
    ⟨(st.marks j.val).p,(st.marks j.val).mem_space⟩ (st.faceMarks_mem σ i) (st.faceMarks_mem σ j)
  simpa only [← st.marks_eq_P,dist_eq_norm] using h

/-- A new exterior point outside the old processed faces cannot have
positive mass in a join representing a processed point. This is purely
a simplex-face argument and works independently of the exterior map. -/
theorem SkeletonState.new_join_zero_mass_on_processed {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (U : PL.𝔼 n → PL.𝔼 N)
    (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) U)
    (x y : PL.𝔼 X.m) (hx : x ∈ simplex σ.val) (hy : y ∈ simplex σ.val)
    (hJp : J.point = X.chart σ x) (hJy : J.y = X.chart σ y)
    (ω : Finset (PL.𝔼 X.m)) (hω : ω ∈ st.S) (hxω : x ∈ simplex ω)
    (hyω : y ∉ simplex ω) : J.weight none = 0 := by
  classical
  let p : Option (st.faceMarks σ) → PL.𝔼 X.m :=
    fun i => i.elim y (fun j => (st.marks j.val).p)
  have hp (i : Option (st.faceMarks σ)) : p i ∈ simplex σ.val := by
    cases i with
    | none => exact hy
    | some i => exact st.faceMarks_mem σ i
  have hsrc : ∀ i, X.chart σ (p i) = J.source i := by
    intro i; cases i with
    | none => exact hJy.symm
    | some _ => rfl
  have hsum := Finset.map_affineCombination (s := Finset.univ) p J.weight J.total (X.chart σ)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ J.total,
    Finset.affineCombination_eq_linear_combination _ _ _ J.total] at hsum
  have hsource : X.chart σ (∑ i,J.weight i • p i) = X.chart σ x := by
    rw [hsum]
    simpa only [Function.comp_apply,hsrc,MarkedJoin.point,barycenter] using hJp
  have hcv : ∑ i,J.weight i • p i ∈ simplex σ.val :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => J.nonneg i) J.total (fun i _ => hp i)
  have he := X.faithful σ hcv hx hsource
  by_contra hn
  have hh := positive_weight_mem_common_face X σ ⟨ω,st.S_sub ω hω⟩
    p J.weight J.nonneg J.total hp (by rw [he]; exact ⟨hx,hxω⟩) none
    (lt_of_le_of_ne (J.nonneg none) (Ne.symm hn))
  exact hyω hh.2

/-- Removing processed faces from a simplex leaves a convex set, because
no positive barycentric weight can enter a proper face from outside it. -/
theorem SkeletonState.convex_unprocessed_in_face {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) :
    Convex ℝ {x ∈ simplex σ.val | ∀ ω ∈ st.S, x ∉ simplex ω} := by
  classical
  intro x hx y hy a b ha hb hs
  have hcv : a • x+b • y ∈ simplex σ.val :=
    (convex_convexHull ℝ _) hx.1 hy.1 ha hb hs
  refine ⟨hcv,?_⟩
  intro ω hω hmem
  let p : Fin 2 → PL.𝔼 X.m := ![x,y]
  let w : Fin 2 → ℝ := ![a,b]
  have hn : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i
    · exact ha
    · exact hb
  have ht : ∑ i,w i = 1 := by simpa [w,Fin.sum_univ_two] using hs
  have hp : ∀ i, p i ∈ simplex σ.val := by
    intro i; fin_cases i
    · exact hx.1
    · exact hy.1
  have hpt : ∑ i,w i • p i ∈ simplex σ.val ∩ simplex ω := by
    simpa [p,w,Fin.sum_univ_two] using (show a • x+b • y ∈ simplex σ.val ∩ simplex ω from ⟨hcv,hmem⟩)
  by_cases hapos : 0 < a
  · have h := positive_weight_mem_common_face X σ ⟨ω,st.S_sub ω hω⟩ p w hn ht hp hpt 0 hapos
    exact hx.2 ω hω h.2
  · have hbpos : 0 < b := by linarith
    have h := positive_weight_mem_common_face X σ ⟨ω,st.S_sub ω hω⟩ p w hn ht hp hpt 1 hbpos
    exact hy.2 ω hω h.2

/-- The local continuation theorem only has to be applied outside the
processed faces. Compactness then gives coverage of the whole old face,
including the boundary. -/
theorem SkeletonState.new_join_coverage_of_local {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (U : PL.𝔼 n → PL.𝔼 N) (D : Set (PL.𝔼 n)) (hD : IsCompact D)
    (hU : ContinuousOn U D)
    (hbase : X.chart σ (faceBarycenter σ.val) ∈ D)
    (hbadm : ∀ i : st.faceMarks σ,
      ‖U (X.chart σ (faceBarycenter σ.val))-(st.marks i.val).q‖ ≤
        ‖X.chart σ (faceBarycenter σ.val)-X.chart σ (st.marks i.val).p‖)
    (hloc : ∀ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) U,
      J.y ∈ D → J.point ∈ X.chart σ '' {z ∈ simplex σ.val | ∀ ω ∈ st.S, z ∉ simplex ω} →
      ∃ V : Set (PL.𝔼 n), IsOpen V ∧ J.point ∈ V ∧
        ∀ x ∈ (X.chart σ '' {z ∈ simplex σ.val | ∀ ω ∈ st.S, z ∉ simplex ω}) ∩ V,
          ∃ L : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
            (fun i : st.faceMarks σ => (st.marks i.val).q) U, L.y ∈ D ∧ L.point = x) :
    ∀ x ∈ X.chart σ '' simplex σ.val,
      ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) U, J.y ∈ D ∧ J.point = x := by
  classical
  let p : st.faceMarks σ → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : st.faceMarks σ → PL.𝔼 N := fun i => (st.marks i.val).q
  let S := {z ∈ simplex σ.val | ∀ ω ∈ st.S, z ∉ simplex ω}
  let C := X.chart σ '' S
  let A := {x : PL.𝔼 n | ∃ J : MarkedJoin p q U, J.y ∈ D ∧ J.point = x}
  have hA := (compact_join_domain_on p q U D hD hU).isClosed
  have hC : IsPreconnected C := ((st.convex_unprocessed_in_face σ).affine_image (X.chart σ)).isPreconnected
  obtain ⟨hb,hba⟩ := st.barycenter_admissible σ hσ
  have hbS : faceBarycenter σ.val ∈ S := ⟨hb,st.extAdm_disjoint_S σ hσ _ hb hba⟩
  let J : MarkedJoin p q U :=
    { y := X.chart σ (faceBarycenter σ.val)
      weight := fun i => i.elim 1 (fun _ => 0)
      nonneg := fun i => by cases i <;> norm_num
      total := by rw [Fintype.sum_option]; simp
      admissible := hbadm
      contact := fun i hi => (lt_irrefl _ hi).elim
      rigid := fun i j hi _ => (lt_irrefl _ hi).elim }
  have hJp : J.point = X.chart σ (faceBarycenter σ.val) := by simp [J,MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]
  have hcov : C ⊆ A := relative_coverage_of_local C A hC hA
      ⟨J.point,by rw [hJp]; exact mem_image_of_mem _ hbS,⟨J,hbase,rfl⟩⟩ (by
        rintro x ⟨hx,J,hJy,rfl⟩
        exact hloc J hJy hx)
  have hsub : S ⊆ (X.chart σ) ⁻¹' A := fun x hx => hcov (mem_image_of_mem _ hx)
  have hcl := closure_minimal hsub (hA.preimage (X.chart σ).continuous_of_finiteDimensional)
  rintro x ⟨y,hy,rfl⟩
  exact hcl (st.dense_unprocessed_in_face σ hσ hy)

/-- A single positive radius makes the barycenter strictly admissible for
all face marks under arbitrary target perturbation. -/
theorem SkeletonState.barycenter_perturbation_gap {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : PL.𝔼 N,
      ‖q - st.extMap σ (X.chart σ (faceBarycenter σ.val))‖ < δ →
      ∀ i : st.faceMarks σ, ‖q - (st.marks i.val).q‖ <
        ‖X.chart σ (faceBarycenter σ.val) - X.chart σ (st.marks i.val).p‖ := by
  classical
  let b := X.chart σ (faceBarycenter σ.val)
  let F := st.extMap σ b
  let g : st.faceMarks σ → ℝ := fun i =>
    ‖b-X.chart σ (st.marks i.val).p‖ - ‖F-(st.marks i.val).q‖
  have hg (i : st.faceMarks σ) : 0 < g i := by
    have h := (st.barycenter_strict_adm σ hσ).2.1 i.val (st.faceMarks_mem σ i)
    change (1/2:ℝ)*(dist F (st.marks i.val).q ^ 2 - dist b (X.chart σ (st.marks i.val).p) ^ 2) < 0 at h
    rw [dist_eq_norm,dist_eq_norm] at h
    dsimp [g]
    nlinarith [norm_nonneg (F-(st.marks i.val).q),norm_nonneg (b-X.chart σ (st.marks i.val).p)]
  by_cases hne : (univ : Set (st.faceMarks σ)).Nonempty
  · obtain ⟨i,_,hmin⟩ := Set.exists_min_image univ g (Set.toFinite _) hne
    refine ⟨g i,hg i,fun q hq j => ?_⟩
    have hm := hmin j (mem_univ _)
    have ht : ‖q-(st.marks j.val).q‖ ≤ ‖q-F‖ + ‖F-(st.marks j.val).q‖ := by
      calc
        _ = ‖(q-F)+(F-(st.marks j.val).q)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    change ‖q-F‖ < g i at hq
    change ‖q-(st.marks j.val).q‖ < ‖b-X.chart σ (st.marks j.val).p‖
    dsimp [g] at hm hq
    linarith
  · exact ⟨1,zero_lt_one,fun q hq i => (hne ⟨i,mem_univ _⟩).elim⟩

end PL

module

public import FaceGluing
public import OldFaceCoverage
public import ActiveGeometry

@[expose] public section

noncomputable section
open Set Metric Topology Geometry
open scoped BigOperators
namespace PL

/-- A fixed limiting old contact list in one unprocessed simplex.
Every convex combination of its exterior point and marks has the
prescribed old image, including on the processed boundary. -/
structure OldActiveConfig {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (ι : Type*) where
  unprocessed : σ.val ∉ st.S
  y : X
  y_face : y.val ∈ simplex σ.val
  y_adm : X.chart σ y.val ∈ st.extAdm σ
  idx : ι → Fin st.numMarks
  mark_face : ∀ i, (st.marks (idx i)).p ∈ simplex σ.val
  mark_active : ∀ i, contactDefect X σ (st.extMap σ) (st.marks (idx i)) (X.chart σ y.val) = 0

namespace OldActiveConfig

variable {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} {σ : X.K.faces} {ι : Type*} [Fintype ι]

def p (G : OldActiveConfig st σ ι) (i : ι) : PL.𝔼 X.m := (st.marks (G.idx i)).p
def q (G : OldActiveConfig st σ ι) (i : ι) : PL.𝔼 N := (st.marks (G.idx i)).q
def Y (G : OldActiveConfig st σ ι) : PL.𝔼 N := st.extMap σ (X.chart σ G.y.val)

def point (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ) : PL.𝔼 X.m :=
  r • G.y.val + ∑ i,a i • G.p i

theorem point_mem (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) : G.point r a ∈ simplex σ.val := by
  let p' : Option ι → PL.𝔼 X.m := fun i => i.elim G.y.val G.p
  let w : Option ι → ℝ := fun i => i.elim r a
  have hw : ∑ i,w i = 1 := by rw [Fintype.sum_option]; exact hv.2.2
  have hn (i : Option ι) : 0 ≤ w i := by cases i with
    | none => exact hv.1
    | some i => exact hv.2.1 i
  have hp (i : Option ι) : p' i ∈ simplex σ.val := by cases i with
    | none => exact G.y_face
    | some i => exact G.mark_face i
  have h := (convex_convexHull ℝ _).sum_mem (fun i _ => hn i) hw (fun i _ => hp i)
  simpa [point,p',w,Fintype.sum_option,simplex] using h

def pointX (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) : X :=
  ⟨G.point r a,X.K.convexHull_subset_space σ.property (G.point_mem r a hv)⟩

theorem map_point (G : OldActiveConfig st σ ι) (B : PL.𝔼 X.m →ᵃ[ℝ] PL.𝔼 n)
    (r : ℝ) (a : ι → ℝ) (hv : JoinSide.Valid r a) :
    B (G.point r a) = r • B G.y.val + ∑ i,a i • B (G.p i) := by
  let p' : Option ι → PL.𝔼 X.m := fun i => i.elim G.y.val G.p
  let w : Option ι → ℝ := fun i => i.elim r a
  have hw : ∑ i,w i = 1 := by rw [Fintype.sum_option]; exact hv.2.2
  have h := Finset.map_affineCombination (s := Finset.univ) p' w hw B
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw] at h
  simpa [point,p',w,Fintype.sum_option,Function.comp_def] using h

theorem image_point (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) :
    st.P (G.pointX r a hv) = r • G.Y + ∑ i,a i • G.q i := by
  exact st.realize_active_join σ G.unprocessed G.idx (G.pointX r a hv) G.y
    (G.point_mem r a hv) G.y_face G.y_adm G.mark_face G.mark_active r a hv
    (G.map_point (X.chart σ) r a hv)

theorem positive_outside (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) (hr : 0 < r) :
    ∀ ω ∈ st.S, G.point r a ∉ simplex ω := by
  exact st.positive_join_outside_processed σ G.unprocessed G.p a G.y.val G.y_face G.y_adm
    r hr hv G.mark_face

/-- Zero exterior mass lies in a single processed face, not merely
in the union of the processed faces. -/
theorem zero_processed (G : OldActiveConfig st σ ι) (a : ι → ℝ)
    (hv : JoinSide.Valid 0 a) : ∃ ω ∈ st.S, G.point 0 a ∈ simplex ω := by
  classical
  have hsum : ∑ i,a i = 1 := by simpa using hv.2.2
  have hne : Nonempty ι := by
    by_contra hn
    haveI : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hsum
  let i₀ := Classical.choice hne
  let I := Finset.univ.filter (fun i : Fin st.numMarks =>
      (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ G.y.val) = 0)
  have hI (i : ι) : G.idx i ∈ I := by simp [I,G.mark_face i,G.mark_active i]
  obtain ⟨ω,hω,_,hpts,_⟩ := st.active_in_processed_face σ G.unprocessed _ G.y_adm ⟨G.idx i₀,hI i₀⟩
  refine ⟨ω,hω,?_⟩
  simp only [point,zero_smul,zero_add]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hv.2.1 i) hsum (fun i _ => hpts _ (hI i))

/-- A positive-mass representation on a maximal minimal-unprocessed
simplex cannot be contained in a different simplex. -/
theorem face_eq_of_positive_maximal (G : OldActiveConfig st σ ι)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val)
    (r : ℝ) (a : ι → ℝ) (hv : JoinSide.Valid r a) (hr : 0 < r)
    (θ : X.K.faces) (hθ : G.point r a ∈ simplex θ.val) : θ = σ := by
  let ω := σ.val ∩ θ.val
  have hω : G.point r a ∈ simplex ω := by
    unfold ω simplex
    rw [Finset.coe_inter]
    exact X.K.inter_subset_convexHull σ.property θ.property ⟨G.point_mem r a hv,hθ⟩
  have hne : ω.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_,hω⟩)
  have hf : ω ∈ X.K.faces := X.K.down_closed σ.property Finset.inter_subset_left hne
  have he : ω = σ.val := by
    by_contra hn
    have hp : ω ⊂ σ.val := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,hn⟩
    exact G.positive_outside r a hv hr ω (hbdry ω hp (hf)) hω
  apply Subtype.ext
  exact hmax θ.val θ.property (he ▸ Finset.inter_subset_right)

/-- Realize any convex combination as a MarkedJoin with all indices
taken from a fixed exact active list. -/
def toJoin (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) :
    MarkedJoin (fun i => X.chart σ (G.p i)) G.q (st.extMap σ) := by
  classical
  have hcontact (i : ι) : ‖G.Y-G.q i‖ = ‖X.chart σ G.y.val-X.chart σ (G.p i)‖ := by
    have h := G.mark_active i
    unfold contactDefect at h
    rw [dist_eq_norm,dist_eq_norm] at h
    change 1/2*(‖G.Y-G.q i‖^2-‖X.chart σ G.y.val-X.chart σ (G.p i)‖^2)=0 at h
    nlinarith [norm_nonneg (G.Y-G.q i),norm_nonneg (X.chart σ G.y.val-X.chart σ (G.p i))]
  let I := Finset.univ.filter (fun i : Fin st.numMarks =>
      (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ G.y.val) = 0)
  have hI (i : ι) : G.idx i ∈ I := by simp [I,G.mark_face i,G.mark_active i]
  have hpair (i j : ι) : ‖X.chart σ (G.p i)-X.chart σ (G.p j)‖ = ‖G.q i-G.q j‖ := by
    obtain ⟨_,_,_,_,h⟩ := st.active_in_processed_face σ G.unprocessed _ G.y_adm ⟨G.idx i,hI i⟩
    simpa [p,q,dist_eq_norm] using (h _ (hI i) _ (hI j)).symm
  exact ⟨X.chart σ G.y.val,fun i => i.elim r a,
    fun i => by cases i with
      | none => exact hv.1
      | some i => exact hv.2.1 i,
    by rw [Fintype.sum_option]; exact hv.2.2,
    fun i => (hcontact i).le,fun i _ => hcontact i,fun i j _ _ => hpair i j⟩

theorem toJoin_point (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) :
    (G.toJoin r a hv).point = X.chart σ (G.point r a) := by
  rw [G.map_point _ r a hv]
  simp [toJoin,MarkedJoin.point,barycenter,MarkedJoin.source,Fintype.sum_option]

/-- The exterior mass is determined by any affine source configuration
once the exterior point and its exact active marks are fixed. -/
theorem mass_of_point (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) (ell : PL.𝔼 n →ₗ[ℝ] ℝ)
    (hell : ∀ i, ell (X.chart σ (G.p i)-X.chart σ G.y.val)=1) :
    ell (X.chart σ (G.point r a)-X.chart σ G.y.val) = 1-r := by
  rw [G.map_point _ r a hv,map_sub,map_add,map_smul,map_sum]
  have h (i : ι) : ell (X.chart σ (G.p i)) = 1+ell (X.chart σ G.y.val) := by
    have hh := hell i
    rw [map_sub] at hh
    linarith
  simp_rw [map_smul,h]
  simp only [smul_eq_mul]
  rw [← Finset.sum_mul,show ∑ i,a i = 1-r from by linarith [hv.2.2]]
  ring

/-- Exact old source uniqueness in a single simplex. It holds even
if the two finite active lists have different sizes and ranks. -/
theorem sameFace_unique {κ : Type*} [Fintype κ]
    (G : OldActiveConfig st σ ι) (H : OldActiveConfig st σ κ)
    (r : ℝ) (a : ι → ℝ) (s : ℝ) (b : κ → ℝ)
    (ha : JoinSide.Valid r a) (hb : JoinSide.Valid s b) (hr : 0 < r)
    (he : G.point r a = H.point s b) : r=s ∧ G.y=H.y := by
  have hs : 0 < s := by
    by_contra hn
    have hs0 : s=0 := le_antisymm (le_of_not_gt hn) hb.1
    subst s
    obtain ⟨ω,hω,hw⟩ := H.zero_processed b hb
    exact G.positive_outside r a ha hr ω hω (he.symm ▸ hw)
  let J := G.toJoin r a ha
  let K := H.toJoin s b hb
  have hyG : G.Y = st.P G.y := (st.P_eq_extMap σ G.unprocessed G.y G.y_face G.y_adm).symm
  have hyH : H.Y = st.P H.y := (st.P_eq_extMap σ H.unprocessed H.y H.y_face H.y_adm).symm
  have hcross : ∀ i j, 0 < J.weight i → 0 < K.weight j →
      ‖J.target i-K.target j‖ ≤ ‖J.source i-K.source j‖ := by
    intro i j _ _
    cases i with
    | none =>
      cases j with
      | none =>
        have h := st.P_short σ G.y H.y G.y_face H.y_face
        simpa [J,K,toJoin,MarkedJoin.target,MarkedJoin.source,dist_eq_norm,← hyG,← hyH,Y] using h
      | some j =>
        have h := st.P_short σ G.y ⟨(st.marks (H.idx j)).p,(st.marks (H.idx j)).mem_space⟩ G.y_face (H.mark_face j)
        rw [← hyG,← st.marks_eq_P (H.idx j),dist_eq_norm,dist_eq_norm] at h
        exact h
    | some i =>
      cases j with
      | none =>
        have h := st.P_short σ ⟨(st.marks (G.idx i)).p,(st.marks (G.idx i)).mem_space⟩ H.y (G.mark_face i) H.y_face
        rw [← hyH,← st.marks_eq_P (G.idx i),dist_eq_norm,dist_eq_norm] at h
        exact h
      | some j =>
        have h := st.P_short σ ⟨(st.marks (G.idx i)).p,(st.marks (G.idx i)).mem_space⟩
          ⟨(st.marks (H.idx j)).p,(st.marks (H.idx j)).mem_space⟩ (G.mark_face i) (H.mark_face j)
        rw [← st.marks_eq_P (G.idx i),← st.marks_eq_P (H.idx j),dist_eq_norm,dist_eq_norm] at h
        exact h
  obtain ⟨c,hc,hc1,hshort⟩ := st.extMap_strict_short σ G.unprocessed
  have hstrict : J.y ≠ K.y → ‖st.extMap σ J.y-st.extMap σ K.y‖ < ‖J.y-K.y‖ := by
    intro h
    have hh := hshort _ (st.extAdm_sub σ G.unprocessed G.y_adm) _
      (st.extAdm_sub σ H.unprocessed H.y_adm)
    rw [dist_eq_norm,dist_eq_norm] at hh
    exact hh.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr h)) hc1)
  have hjk : J.point=K.point := by
    rw [G.toJoin_point r a ha,H.toJoin_point s b hb,he]
  have hy := MarkedJoin.exterior_unique_distinct J K hcross hstrict hr hs hjk
  have hyy : G.y=H.y := Subtype.ext (X.faithful σ G.y_face H.y_face hy)
  obtain ⟨ell,hell⟩ := st.active_mass_functional σ G.unprocessed _ G.y_adm
  have hG := G.mass_of_point r a ha ell (fun i => hell _ (G.mark_face i) (G.mark_active i))
  have hH := H.mass_of_point s b hb ell (fun j => by
    rw [← hyy]
    exact hell _ (H.mark_face j) (by rw [hyy]; exact H.mark_active j))
  rw [he,hyy] at hG
  exact ⟨by linarith,hyy⟩

/-- If either of two old configurations belongs to a maximal
minimal-unprocessed face, equality of their source points with positive
first mass implies that the faces, exterior points and masses coincide. -/
theorem maximal_source_unique {κ : Type*} [Fintype κ] {θ : X.K.faces}
    (G : OldActiveConfig st σ ι) (H : OldActiveConfig st θ κ)
    (hmax : (∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
      (∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) ∨
      (∀ ω, ω ⊂ θ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
      (∀ ω ∈ X.K.faces, θ.val ⊆ ω → ω = θ.val))
    (r : ℝ) (a : ι → ℝ) (s : ℝ) (b : κ → ℝ)
    (ha : JoinSide.Valid r a) (hb : JoinSide.Valid s b) (hr : 0 < r)
    (he : G.point r a = H.point s b) : σ=θ ∧ r=s ∧ G.y=H.y := by
  have hs : 0 < s := by
    by_contra hn
    have hs0 : s=0 := le_antisymm (le_of_not_gt hn) hb.1
    subst s
    obtain ⟨ω,hω,hw⟩ := H.zero_processed b hb
    exact G.positive_outside r a ha hr ω hω (he.symm ▸ hw)
  have hface : σ=θ := by
    rcases hmax with hg | hh
    · exact (G.face_eq_of_positive_maximal hg.1 hg.2 r a ha hr θ (he.symm ▸ H.point_mem s b hb)).symm
    · exact H.face_eq_of_positive_maximal hh.1 hh.2 s b hb hs σ (he ▸ G.point_mem r a ha)
  subst θ
  exact ⟨rfl,G.sameFace_unique H r a s b ha hb hr he⟩


end OldActiveConfig
end PL

module

public import JoinedFaceCommit
public import OldFaceCoverage
public import Lemma3Global

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped Classical BigOperators
namespace PL

/-- The remaining geometric input for the maximal-face step. No global fold,
boundary values, uniform error of the joined map, affine joined cells,
or updated skeleton are requested as fields. All will follow from the
exterior candidate. -/
structure MaximalExteriorCandidate {n N : ℕ} {X : Polyhedron n}
    (σ : X.K.faces) {axis : Option (Finset (PL.𝔼 X.m))}
    (st : SkeletonState X N axis) (O : X → Set X) (δ : ℝ) where
  U : PL.𝔼 n → PL.𝔼 N
  D : Set (PL.𝔼 n)
  numPieces : ℕ
  Q : Fin numPieces → Set (PL.𝔼 n)
  short : LipschitzOnWith 1 U D
  rigid : ∀ a, ∀ y ∈ Q a, ∀ z ∈ Q a, ‖U y-U z‖ = ‖y-z‖
  pieces_cover : D ⊆ ⋃ a, Q a
  located : ∀ y ∈ D, ∃ z ∈ simplex σ.val,
    X.chart σ z = y ∧ (∀ ω ∈ st.S, z ∉ simplex ω) ∧ y ∈ st.extDom σ
  c : ℝ
  c_nonneg : 0 ≤ c
  c_lt : c < 1
  old_short : ∀ y ∈ st.extDom σ, ∀ z ∈ st.extDom σ,
    dist (st.extMap σ y) (st.extMap σ z) ≤ c * dist y z
  approx : ∀ y ∈ D, ‖U y-st.extMap σ y‖ ≤ δ/2*Real.sqrt (1-c^2)
  covered : ∀ x ∈ X.chart σ '' simplex σ.val,
    ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) U,
      J.y ∈ D ∧ J.point = x
  separate : ∀ W : PL.𝔼 n → PL.𝔼 N,
    (∀ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) U,
        J.y ∈ D → J.point ∈ X.chart σ '' simplex σ.val → W J.point = J.image) →
    ∀ i (x y : X), x ∈ O i → y ∈ O i →
      (x.val ∈ simplex σ.val ∨ y.val ∈ simplex σ.val) →
      faceReplacement st.P σ W x = faceReplacement st.P σ W y → x = y

/-- All parts of D after the exterior construction, including agreement
on the entire old boundary and uniform error control. -/
theorem maximal_commit_of_exterior_candidates {n N : ℕ} (hle : n ≤ N)
    {X : Polyhedron n} (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces)
    (st : SkeletonState X N (some τ)) (hτnot : τ ∉ st.S)
    (hmax : ∀ θ ∈ X.K.faces, τ ⊆ θ → θ = τ)
    (hbdry : ∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ st.S)
    (O : X → Set X) (hopen : ∀ i, IsOpen (O i)) (hself : ∀ i, i ∈ O i)
    (hold : ∀ i, (O i).InjOn st.P)
    (hcand : ∀ δ : ℝ, 0 < δ → Nonempty (MaximalExteriorCandidate ⟨τ,hτ⟩ st O δ))
    (tol : ℝ) (htol : 0 < tol) :
    ∃ st' : SkeletonState X N, st'.S = insert τ st.S ∧
      st'.maxActiveMarks = st.maxActiveMarks ∧ st'.η₀ = st.η₀ ∧
      ‖st'.P-st.P‖ < tol ∧ (IsEmbedding st.P → IsEmbedding st'.P) := by
  classical
  let σ : X.K.faces := ⟨τ,hτ⟩
  let p : st.faceMarks σ → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : st.faceMarks σ → PL.𝔼 N := fun i => (st.marks i.val).q
  have hcover : (univ : Set X) ⊆ ⋃ i, O i := fun x _ => mem_iUnion.mpr ⟨x,hself x⟩
  obtain ⟨δ,hδ,hrun⟩ := maximal_commit_joined_candidate hle τ hτ st hτnot hmax hbdry
    O hopen hcover hold tol htol
  obtain ⟨d⟩ := hcand δ hδ
  have hm : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖ := st.face_marks_short σ
  obtain ⟨W,hW,hWeq⟩ := covered_join_map p q d.U (X.chart σ '' simplex τ)
    d.D hm d.short d.covered
  have hrep : ∀ x ∈ X.chart σ '' simplex τ, ∃ J : MarkedJoin p q d.U,
    J.y ∈ ⋃ a,d.Q a ∧ J.point = x ∧ J.image = W x := by
    intro x hx
    obtain ⟨J,hy,he⟩ := d.covered x hx
    refine ⟨J,d.pieces_cover hy,he,?_⟩
    exact ((he ▸ hWeq J hy (he.symm ▸ hx)) : W x = J.image).symm
  have hfix : ∀ θ : X.K.faces, θ.val ≠ τ → ∀ x : X,
    x.val ∈ simplex τ → x.val ∈ simplex θ.val → W (X.chart σ x.val) = st.P x := by
    intro θ hθ x hx hxθ
    let ω := τ ∩ θ.val
    have hxω : x.val ∈ simplex ω := by
      unfold simplex ω
      rw [Finset.coe_inter]
      exact X.K.inter_subset_convexHull hτ θ.property ⟨hx,hxθ⟩
    have hωne : ω.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_,hxω⟩)
    have hωface : ω ∈ X.K.faces := X.K.down_closed hτ Finset.inter_subset_left hωne
    have hωproper : ω ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
      fun h => hθ (hmax θ.val θ.property (h ▸ Finset.inter_subset_right))⟩
    have hω : ω ∈ st.S := hbdry ω hωproper hωface
    obtain ⟨J,hJy,hJp⟩ := d.covered (X.chart σ x.val) (mem_image_of_mem _ hx)
    obtain ⟨y,hy,he,hnot,_⟩ := d.located J.y hJy
    have hz := st.new_join_zero_mass_on_processed σ d.U J x.val y hx hy hJp he.symm ω hω hxω (hnot ω hω)
    have hj := J.image_at_boundary hz (st.P x) (by
      intro i hi
      rw [hJp]
      have h := st.P_short σ ⟨(st.marks i.val).p,(st.marks i.val).mem_space⟩ x
        (st.faceMarks_mem σ i) hx
      simpa only [← st.marks_eq_P,dist_eq_norm,p,q] using h)
    have hWJ := hWeq J hJy (hJp.symm ▸ mem_image_of_mem _ hx)
    rw [hJp] at hWJ
    exact hWJ.trans hj
  have hclose : ∀ x : X, x.val ∈ simplex τ → ‖W (X.chart σ x.val)-st.P x‖ ≤ δ/2 := by
    intro x hx
    obtain ⟨J,hJy,hJp⟩ := d.covered (X.chart σ x.val) (mem_image_of_mem _ hx)
    obtain ⟨L,hLy,hLp,hLim⟩ := st.old_join_repr_closed σ hτnot x hx
    have hJdom := (d.located J.y hJy).choose_spec.2.2.2
    have hLdom := st.extAdm_sub σ hτnot hLy
    have hc : 0 < 1-d.c^2 := by nlinarith [d.c_nonneg,d.c_lt]
    have hc' := Real.sqrt_pos.2 hc
    have hWJ := hWeq J hJy (hJp.symm ▸ mem_image_of_mem _ hx)
    rw [hJp] at hWJ
    rw [hWJ,← hLim]
    have h := markedJoin_uniform_comparison J L (hJp.trans hLp.symm) hm d.c
      (δ/2*Real.sqrt (1-d.c^2)) d.c_nonneg d.c_lt (by positivity)
      (by simpa [dist_eq_norm] using d.old_short J.y hJdom L.y hLdom) (d.approx J.y hJy)
    rwa [mul_div_cancel_right₀ _ hc'.ne'] at h
  exact hrun p q d.U W hW d.Q d.rigid hrep hfix hclose (d.separate W hWeq)

end PL

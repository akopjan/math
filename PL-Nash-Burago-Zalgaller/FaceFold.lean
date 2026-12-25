module

public import FaceBoundary
public import BrehmExtension

@[expose] public section

open Set Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL
noncomputable section

/-- Relative finite PL folding of a single face. The construction works
for the restriction alone, independently of the smoothing on cofaces.
It prescribes no transverse regularity or injectivity. -/
theorem relative_face_fold_supported {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (τ : Finset (PL.𝔼 X.m)) (hτface : τ ∈ X.K.faces) (hτ : τ ∉ st.S)
    (hv : τ.card ≠ 1) (D : Set X) (hD : IsClosed D)
    (hDτ : ∀ x ∈ D, x.val ∈ simplex τ → ∃ ω ∈ st.S, x.val ∈ simplex ω)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ fold : StripExtensionData X st τ tol,
      (∀ x ∈ D, fold.foldMap x = st.P x) ∧
      (∀ x y : X, x.val ∈ simplex τ → y.val ∈ simplex τ →
        dist (fold.foldMap x) (fold.foldMap y) ≤
          dist (X.chart ⟨τ,hτface⟩ x.val) (X.chart ⟨τ,hτface⟩ y.val)) := by
  classical
  let σ : X.K.faces := ⟨τ,hτface⟩
  let K := X.chart σ '' simplex τ
  have hn : 0 < n := by
    by_contra! hn'
    have hzero : n = 0 := by omega
    have hcard : τ.card ≠ 0 := (Finset.card_pos.mpr (X.K.nonempty_of_mem_faces hτface)).ne'
    have htwo : 1 < τ.card := by omega
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp htwo
    have he : X.chart σ u = X.chart σ v := by
      ext i
      have hi := i.isLt
      omega
    exact huv (X.faithful σ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv) he)
  have hK : IsCompact K := (τ.finite_toSet.isCompact_convexHull ℝ).image (X.chart σ).continuous_of_finiteDimensional
  have hc : Convex ℝ K := (convex_convexHull ℝ _).affine_image (X.chart σ)
  let inv (y : K) : X := ⟨y.property.choose,X.K.convexHull_subset_space hτface y.property.choose_spec.1⟩
  have hinv (y : K) : (inv y).val ∈ simplex τ ∧ X.chart σ (inv y).val = y.val := y.property.choose_spec
  let f (y : PL.𝔼 n) : PL.𝔼 N := if hy : y ∈ K then st.P (inv ⟨y,hy⟩) else 0
  have hf' (y : K) : f y.val = st.P (inv y) := by simp [f,y.property]
  have hf (x : X) (hx : x.val ∈ simplex τ) : f (X.chart σ x.val) = st.P x := by
    let y : K := ⟨X.chart σ x.val,mem_image_of_mem _ hx⟩
    change f y.val = st.P x
    rw [hf']
    have he : inv y = x := Subtype.ext (X.faithful σ (hinv y).1 hx (hinv y).2)
    rw [he]
  have hfshort : LipschitzOnWith 1 f K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [NNReal.coe_one,one_mul,hf' ⟨y,hy⟩,hf' ⟨z,hz⟩]
    simpa only [(hinv ⟨y,hy⟩).2,(hinv ⟨z,hz⟩).2] using
      st.P_short σ (inv ⟨y,hy⟩) (inv ⟨z,hz⟩) (hinv ⟨y,hy⟩).1 (hinv ⟨z,hz⟩).1
  obtain ⟨M,hM,hSamples⟩ := processed_face_samples X st σ hτ
  let M' := M.image (X.chart σ)
  have hM' (y) (hy : y ∈ M') : y ∈ K := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact mem_image_of_mem _ (hM hx)
  let δ := tol/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨U,hU,hUI,hUclose,C,Q,A,hcov,hQA⟩ :=
    approximate_short_with_marks hn hcodim.le K hK hc f hfshort M' hM' δ hδ
  have hb (ω) (hω : ω ∈ st.S) (x : X) (hx : x.val ∈ simplex τ) (hxω : x.val ∈ simplex ω) :
      U (X.chart σ x.val) = st.P x :=
    hSamples U hU (fun x hx => (hUI _ (Finset.mem_image_of_mem _ hx)).trans (hf x (hM hx))) ω hω x hx hxω
  let T : Set X := {x | x.val ∈ simplex τ}
  let S₀ : Set X := ⋃ ω ∈ st.S, {x : X | x.val ∈ simplex ω}
  let S : Set X := S₀ ∪ D
  have hT : IsClosed T := (τ.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  have hS₀ : IsClosed S₀ := isClosed_biUnion_finset (fun ω _ =>
    (ω.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val)
  have hS : IsClosed S := hS₀.union hD
  let d (x : X) : PL.𝔼 N := if x ∈ T then U (X.chart σ x.val)-st.P x else 0
  have hdT (x : X) (hx : x ∈ T) : d x = U (X.chart σ x.val)-st.P x := if_pos hx
  have hdS (x : X) (hx : x ∈ S) : d x = 0 := by
    by_cases hxT : x ∈ T
    · have h : ∃ ω ∈ st.S, x.val ∈ simplex ω := by
        rcases hx with hx | hx
        · obtain ⟨ω,hω,hxω⟩ := mem_iUnion₂.mp hx
          exact ⟨ω,hω,hxω⟩
        · exact hDτ x hx hxT
      obtain ⟨ω,hω,hxω⟩ := h
      rw [hdT x hxT,hb ω hω x hxT hxω,sub_self]
    · exact if_neg hxT
  have hdcontT : ContinuousOn d T := by
    apply ContinuousOn.congr _ hdT
    apply ContinuousOn.sub _ st.P.continuous.continuousOn
    exact hU.continuousOn.comp ((X.chart σ).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn
      (fun x hx => mem_image_of_mem _ hx)
  have hdcontS : ContinuousOn d S := continuousOn_const.congr hdS
  have hdB (x : X) (hx : x ∈ T ∪ S) : ‖d x‖ ≤ δ := by
    rcases hx with hx | hx
    · rw [hdT x hx,← hf x hx]
      exact hUclose _ (mem_image_of_mem _ hx)
    · rw [hdS x hx,norm_zero]; exact hδ.le
  obtain ⟨g,hg,hgb⟩ := extend_small_variation (T ∪ S) (hT.union hS) d
    (hdcontT.union_of_isClosed hdcontS hT hS) δ hδ hdB
  let P : C(X, PL.𝔼 N) := st.P + g
  have hPτ (x : X) (hx : x.val ∈ simplex τ) : P x = U (X.chart σ x.val) := by
    change st.P x + g x = _
    rw [hg x (Or.inl hx),hdT x hx]
    abel
  have hPS (ω) (hω : ω ∈ st.S) (x : X) (hx : x.val ∈ simplex ω) : P x = st.P x := by
    have hxS : x ∈ S := Or.inl (mem_iUnion₂.mpr ⟨ω,hω,hx⟩)
    change st.P x + g x = _
    rw [hg x (Or.inr hxS),hdS x hxS,add_zero]
  have hPclose : ‖P-st.P‖ < tol := by
    have h : ‖P-st.P‖ ≤ δ := (ContinuousMap.norm_le _ hδ.le).mpr (fun x => by
      change ‖st.P x+g x-st.P x‖ ≤ δ
      rw [add_sub_cancel_left]; exact hgb x)
    exact h.trans_lt (by dsimp [δ]; linarith)
  obtain ⟨H,hH⟩ := hyperplanes_for_simplex_isom X σ P U hU.continuousOn hPτ Q A hcov hQA
  obtain ⟨V,hV,_⟩ := finite_face_cut_vertices X σ H
  let Vnew := V.filter (fun v => ∀ ω ∈ st.S, v ∉ simplex ω)
  have hVnew (v : Vnew) : v.val ∈ simplex τ := hV (Finset.mem_filter.mp v.property).1
  let marks : Finset (SkeletonMark X N) := Vnew.attach.image fun v =>
    ⟨v.val,X.K.convexHull_subset_space hτface (hVnew v),
      P ⟨v.val,X.K.convexHull_subset_space hτface (hVnew v)⟩⟩
  refine ⟨{ foldMap := P
            fold_close := hPclose
            newHyperplanes := H
            fold_on_processed := hPS
            fold_isom := ?_
            newMarks := marks
            newMarks_in_tau := ?_
            newMarks_image := ?_ },?_,?_⟩
  · intro hτ' s C hne
    exact hH s hne
  · intro m hm
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
    exact hVnew v
  · intro m hm
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
    rfl
  · intro x hx
    change st.P x + g x = _
    rw [hg x (Or.inr (Or.inr hx)),hdS x (Or.inr hx),add_zero]
  · intro x y hx hy
    change dist (P x) (P y) ≤ _
    rw [hPτ x hx,hPτ y hy]
    simpa using hU.dist_le_mul _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)

/-- Relative exact PL folding with no extra support constraints. -/
theorem relative_face_fold {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (τ : Finset (PL.𝔼 X.m)) (hτface : τ ∈ X.K.faces) (hτ : τ ∉ st.S)
    (tol : ℝ) (htol : 0 < tol) :
    Nonempty (StripExtensionData X st τ tol) := by
  classical
  by_cases hv : τ.card = 1
  · exact stripExtension_at_vertex hcodim X st τ hτface hv tol htol
  · obtain ⟨fold,_,_⟩ := relative_face_fold_supported hcodim X st τ hτface hτ hv
      ∅ isClosed_empty (by simp) tol htol
    exact ⟨fold⟩

/-- Maximal face: a relative fold can be confined to the maximal
simplex, preserving every other face exactly and retaining shortness.
This reduces the maximal-face construction to the injectivity control. -/
theorem maximal_face_fold_except_injectivity {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (τ : Finset (PL.𝔼 X.m)) (hτface : τ ∈ X.K.faces) (hτ : τ ∉ st.S)
    (hcard : 2 ≤ τ.card)
    (hmax : ∀ ω ∈ X.K.faces, τ ⊆ ω → ω = τ)
    (hbdry : ∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ st.S)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ fold : StripExtensionData X st τ tol,
      (∀ σ : X.K.faces, σ.val ≠ τ → ∀ x : X, x.val ∈ simplex σ.val → fold.foldMap x = st.P x) ∧
      (∀ x y : X, x.val ∈ simplex τ → y.val ∈ simplex τ →
        dist (fold.foldMap x) (fold.foldMap y) ≤
          dist (X.chart ⟨τ,hτface⟩ x.val) (X.chart ⟨τ,hτface⟩ y.val)) := by
  classical
  let F := {ω ∈ X.K.faces | ω ≠ τ}
  let D : Set X := ⋃ ω ∈ F, {x : X | x.val ∈ simplex ω}
  have hD : IsClosed D := (X.finite.subset (fun _ h => h.1) : F.Finite).isClosed_biUnion
    (fun ω _ => (ω.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtypeVal)
  have hDτ (x : X) (hx : x ∈ D) (hxτ : x.val ∈ simplex τ) :
      ∃ ω ∈ st.S, x.val ∈ simplex ω := by
    obtain ⟨ω,hω,hxω⟩ := mem_iUnion₂.mp hx
    let η := τ ∩ ω
    have hxη : x.val ∈ simplex η := by
      unfold simplex η
      rw [Finset.coe_inter]
      exact X.K.inter_subset_convexHull hτface hω.1 ⟨hxτ,hxω⟩
    have hηne : η.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x.val,hxη⟩)
    have hηface : η ∈ X.K.faces := X.K.down_closed hτface Finset.inter_subset_left hηne
    have hηproper : η ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun he => by
      have hs : τ ⊆ ω := he ▸ Finset.inter_subset_right
      exact hω.2 (hmax ω hω.1 hs)⟩
    exact ⟨η,hbdry η hηproper hηface,hxη⟩
  obtain ⟨fold,hfix,hshort⟩ := relative_face_fold_supported hcodim X st τ hτface hτ (by omega)
    D hD hDτ tol htol
  exact ⟨fold,fun σ hσ x hx => hfix x (mem_iUnion₂.mpr ⟨σ.val,⟨σ.property,hσ⟩,hx⟩),hshort⟩

/-- The face-restriction part of §8, with the unchanged StripExtensionData
interface. The transverse wedge and injectivity remain part of the
subsequent transition. -/
theorem faceStep_lemma3_extension {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) (st₀ : SkeletonState X N)
    (τ : Finset (PL.𝔼 X.m))
    (hτ_face : τ ∈ X.K.faces) (hτ_notS : τ ∉ st₀.S)
    (hτ_bdry : ∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st₀.S)
    (hcoface : ∃ σ ∈ X.K.faces, τ ⊂ σ)
    {ζ tol : ℝ} (prep : PreparedFaceState X st₀ τ hτ_face ζ tol)
    (tol₂ : ℝ) (htol₂ : 0 < tol₂) :
    Nonempty (StripExtensionData X prep.state τ tol₂) := by
  exact relative_face_fold hcodim X prep.state τ hτ_face (by simpa [prep.same_S] using hτ_notS) tol₂ htol₂

end
end PL

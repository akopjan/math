module

public import FaceStepBase
public import Correction
public import PolyhedralBridge
public import Mathlib.Topology.TietzeExtension

@[expose] public section

open Set Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL
noncomputable section

/-- A finite set of samples in the already processed boundary is enough
to enforce exact agreement with the old map there. -/
theorem processed_face_samples {n N : ℕ} (X : Polyhedron n)
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (τ : X.K.faces) (hτ : τ.val ∉ st.S) :
    ∃ M : Finset (PL.𝔼 X.m), (↑M : Set (PL.𝔼 X.m)) ⊆ simplex τ.val ∧
      ∀ (U : PL.𝔼 n → PL.𝔼 N),
        LipschitzOnWith 1 U (X.chart τ '' simplex τ.val) →
        (∀ x : X, x.val ∈ M → U (X.chart τ x.val) = st.P x) →
        ∀ ω ∈ st.S, ∀ x : X, x.val ∈ simplex τ.val →
          x.val ∈ simplex ω → U (X.chart τ x.val) = st.P x := by
  classical
  let B : SimplicialComplex ℝ (PL.𝔼 X.m) :=
    { faces := {ω | ω ∈ st.S ∧ ω ⊆ τ.val}
      isRelLowerSet_faces := by
        intro ω hω
        exact ⟨X.K.nonempty_of_mem_faces (st.S_sub _ hω.1),
          fun η hη hne => ⟨st.S_down _ hω.1 _ hη (X.K.down_closed (st.S_sub _ hω.1) hη hne),hη.trans hω.2⟩⟩
      indep := fun h => X.K.indep (st.S_sub _ h.1)
      inter_subset_convexHull := fun h₁ h₂ =>
        X.K.inter_subset_convexHull (st.S_sub _ h₁.1) (st.S_sub _ h₂.1) }
  have hBfin : B.faces.Finite := st.S.finite_toSet.subset (fun _ h => h.1)
  obtain ⟨T,hTfin,hTspace,hTsub,hTsign⟩ :=
    finite_hyperplane_refinement B hBfin st.S_hyperplanes
  let M := hTfin.toFinset.biUnion id
  have hMT (v) (hv : v ∈ M) : ∃ η ∈ T.faces, v ∈ simplex η := by
    obtain ⟨η,hη,hvη⟩ := Finset.mem_biUnion.mp hv
    exact ⟨η,hTfin.mem_toFinset.mp hη,subset_convexHull ℝ _ hvη⟩
  have hM : (↑M : Set (PL.𝔼 X.m)) ⊆ simplex τ.val := by
    intro v hv
    obtain ⟨η,hη,hvη⟩ := hMT v hv
    obtain ⟨ω,hω,hsub⟩ := hTsub η hη
    exact convexHull_mono (Finset.coe_subset.mpr hω.2) (hsub hvη)
  refine ⟨M,hM,?_⟩
  intro U hU hmarks ω hω x hxτ hxω
  have hxinter : x.val ∈ simplex (τ.val ∩ ω) := by
    have h := X.K.inter_subset_convexHull τ.property (st.S_sub _ hω) ⟨hxτ,hxω⟩
    simpa [simplex,Finset.coe_inter] using h
  have hne : (τ.val ∩ ω).Nonempty := by
    exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x.val,hxinter⟩)
  have hface : τ.val ∩ ω ∈ X.K.faces := X.K.down_closed τ.property Finset.inter_subset_left hne
  have hS : τ.val ∩ ω ∈ st.S := st.S_down _ hω _ Finset.inter_subset_right hface
  have hxB : x.val ∈ B.space :=
    B.mem_space_iff.mpr ⟨τ.val ∩ ω,⟨hS,Finset.inter_subset_left⟩,hxinter⟩
  rw [← hTspace] at hxB
  obtain ⟨η,hη,hxη⟩ := T.mem_space_iff.mp hxB
  obtain ⟨θ,hθ,hsub⟩ := hTsub η hη
  let θ' : X.K.faces := ⟨θ,st.S_sub _ hθ.1⟩
  let s : st.S_hyperplanes → Bool := fun h => decide (∀ x ∈ simplex η, h.1 x ≤ 0)
  have hCsub : simplex η ⊆ {v ∈ simplex θ'.val |
      ∀ h : st.S_hyperplanes, if s h then h.1 v ≤ 0 else 0 ≤ h.1 v} := by
    intro v hv
    refine ⟨hsub hv,fun h => ?_⟩
    dsimp [s]
    split_ifs with hle
    · exact (of_decide_eq_true hle) v hv
    · rcases hTsign η hη h.1 h.2 with h1 | h2
      · exact absurd (decide_eq_true h1) hle
      · exact h2 v hv
  have hηne : (simplex η).Nonempty := ⟨x.val,hxη⟩
  obtain ⟨A,hA,hAeq⟩ := st.S_isom θ' hθ.1 s (hηne.mono hCsub)
  obtain ⟨ι,_,a,z,han,has,hz,hxz⟩ := mem_convexHull_iff_exists_fintype.mp hxη
  have hzθ (i : ι) : z i ∈ simplex θ := hsub (subset_convexHull ℝ _ (hz i))
  have hzτ (i : ι) : z i ∈ simplex τ.val := convexHull_mono (Finset.coe_subset.mpr hθ.2) (hzθ i)
  let v (i : ι) : X := ⟨z i,X.K.convexHull_subset_space τ.property (hzτ i)⟩
  have hvM (i : ι) : (v i).val ∈ M := Finset.mem_biUnion.mpr ⟨η,hTfin.mem_toFinset.mpr hη,hz i⟩
  have hav (i : ι) : U (X.chart τ (z i)) = A (X.chart θ' (z i)) :=
    (hmarks (v i) (hvM i)).trans (hAeq (v i) (hCsub (subset_convexHull ℝ _ (hz i))))
  have hdist (i j : ι) : ‖X.chart τ (z i)-X.chart τ (z j)‖ =
      ‖A (X.chart θ' (z i))-A (X.chart θ' (z j))‖ := by
    simp only [← dist_eq_norm,hA.dist_eq]
    exact X.compatible τ θ' _ ⟨hzτ i,hzθ i⟩ _ ⟨hzτ j,hzθ j⟩
  have hsum (φ : PL.𝔼 X.m →ᵃ[ℝ] PL.𝔼 n) :
      barycenter a (fun i => φ (z i)) = φ x.val := by
    have hm := Finset.map_affineCombination (s := Finset.univ) z a has φ
    rw [Finset.affineCombination_eq_linear_combination _ _ _ has,
      Finset.affineCombination_eq_linear_combination _ _ _ has,hxz] at hm
    simpa [barycenter,Function.comp_def] using hm.symm
  have hsum' : barycenter a (fun i => A (X.chart θ' (z i))) = A (X.chart θ' x.val) := by
    have hm := Finset.map_affineCombination (s := Finset.univ) z a has (A.comp (X.chart θ'))
    rw [Finset.affineCombination_eq_linear_combination _ _ _ has,
      Finset.affineCombination_eq_linear_combination _ _ _ has,hxz] at hm
    simpa [barycenter,Function.comp_def] using hm.symm
  have hshort (i : ι) : ‖U (X.chart τ x.val)-A (X.chart θ' (z i))‖ ≤
      ‖barycenter a (fun j => X.chart τ (z j))-X.chart τ (z i)‖ := by
    rw [hsum (X.chart τ),← hav i]
    simpa [dist_eq_norm] using hU.dist_le_mul _ (mem_image_of_mem _ hxτ) _ (mem_image_of_mem _ (hzτ i))
  have h := rigid_barycenter a (fun i => X.chart τ (z i)) (fun i => A (X.chart θ' (z i)))
    has han hdist (U (X.chart τ x.val)) hshort
  rw [hsum'] at h
  exact h.trans (hAeq x (hCsub hxη)).symm

end
end PL

namespace PL
noncomputable section

/-- Extend a bounded variation prescribed on a closed set, without
increasing its uniform norm. -/
theorem extend_small_variation {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    {N : ℕ} (D : Set Y) (hD : IsClosed D) (f : Y → PL.𝔼 N)
    (hf : ContinuousOn f D) (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ x ∈ D, ‖f x‖ ≤ δ) :
    ∃ g : C(Y, PL.𝔼 N), (∀ x ∈ D, g x = f x) ∧ ∀ x, ‖g x‖ ≤ δ := by
  let e := PiLp.homeomorph 2 (fun _ : Fin N => ℝ)
  letI : TietzeExtension (PL.𝔼 N) :=
    TietzeExtension.of_retract e.toContinuousMap e.symm.toContinuousMap (by ext1 x; exact e.symm_apply_apply x)
  let f' : C(D, PL.𝔼 N) := ⟨fun x => f x.val, continuousOn_iff_continuous_restrict.mp hf⟩
  obtain ⟨g,hg⟩ := f'.exists_restrict_eq hD
  let R (v : PL.𝔼 N) : PL.𝔼 N := (δ / max δ ‖v‖) • v
  have hR : Continuous R := by
    have hscalar : Continuous (fun v : PL.𝔼 N => δ / max δ ‖v‖) :=
      continuous_const.div (continuous_const.max continuous_norm) (fun v => ne_of_gt (hδ.trans_le (le_max_left _ _)))
    exact hscalar.smul continuous_id
  have hRid (v : PL.𝔼 N) (hv : ‖v‖ ≤ δ) : R v = v := by
    simp [R,max_eq_left hv,hδ.ne',div_self]
  have hRb (v : PL.𝔼 N) : ‖R v‖ ≤ δ := by
    rw [show R v = (δ / max δ ‖v‖) • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (hδ.trans_le (le_max_left _ _))).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le)
  refine ⟨⟨R ∘ g,hR.comp g.continuous⟩,?_,fun x => hRb (g x)⟩
  intro x hx
  have h := congrArg (fun k : C(D, PL.𝔼 N) => k ⟨x,hx⟩) hg
  change g x = f x at h
  change R (g x) = f x
  rw [h,hRid _ (hb _ hx)]

end
end PL

namespace PL
noncomputable section

/-- Refine a single face by its finite arrangement of affine cuts.
The vertices of that refinement suffice to span each resulting simplex. -/
theorem finite_face_cut_vertices {n : ℕ} (X : Polyhedron n)
    (τ : X.K.faces) (H : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ)) :
    ∃ V : Finset (PL.𝔼 X.m), (↑V : Set (PL.𝔼 X.m)) ⊆ simplex τ.val ∧
      ∀ x ∈ simplex τ.val, ∃ η : Finset (PL.𝔼 X.m), η ⊆ V ∧ x ∈ simplex η ∧
        ∀ h ∈ H, (∀ y ∈ simplex η, h y ≤ 0) ∨ (∀ y ∈ simplex η, 0 ≤ h y) := by
  classical
  let B : SimplicialComplex ℝ (PL.𝔼 X.m) :=
    { faces := {ω | ω ∈ X.K.faces ∧ ω ⊆ τ.val}
      isRelLowerSet_faces := by
        intro ω hω
        exact ⟨X.K.nonempty_of_mem_faces hω.1,fun η hη hne =>
          ⟨X.K.down_closed hω.1 hη hne,hη.trans hω.2⟩⟩
      indep := fun h => X.K.indep h.1
      inter_subset_convexHull := fun h₁ h₂ => X.K.inter_subset_convexHull h₁.1 h₂.1 }
  have hBfin : B.faces.Finite := X.finite.subset (fun _ h => h.1)
  have hBspace : B.space = simplex τ.val := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨ω,hω,hyω⟩ := B.mem_space_iff.mp hy
      exact convexHull_mono (Finset.coe_subset.mpr hω.2) hyω
    · intro y hy
      exact B.mem_space_iff.mpr ⟨τ.val,⟨τ.property,Subset.rfl⟩,hy⟩
  obtain ⟨T,hTfin,hTspace,hTsub,hTsign⟩ := finite_hyperplane_refinement B hBfin H
  let V := hTfin.toFinset.biUnion id
  refine ⟨V,?_,?_⟩
  · intro v hv
    obtain ⟨η,hη,hvη⟩ := Finset.mem_biUnion.mp hv
    have hvT : v ∈ T.space := T.subset_space (hTfin.mem_toFinset.mp hη) hvη
    rwa [hTspace,hBspace] at hvT
  · intro x hx
    have hxT : x ∈ T.space := by rw [hTspace,hBspace]; exact hx
    obtain ⟨η,hη,hxη⟩ := T.mem_space_iff.mp hxT
    exact ⟨η,fun v hv => Finset.mem_biUnion.mpr ⟨η,hTfin.mem_toFinset.mpr hη,hv⟩,
      hxη,hTsign η hη⟩

end
end PL

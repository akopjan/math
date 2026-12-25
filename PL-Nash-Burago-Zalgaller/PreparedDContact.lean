module

public import TangentGeometry
public import PolarContactBridge
public import FaceStepBase

@[expose] public section

noncomputable section
open Matrix Set
open scoped RealInnerProductSpace
namespace PL

/-- At every admissible point of a full-dimensional prepared face,
the derivative has the small Cayley defect required by the flat
lemma. Notice that the input defect is only longitudinal; the
full-dimensional hypothesis is used exactly once. -/
theorem PreparedFaceState.fullDim_T_bound {n N : ℕ} {X : Polyhedron n}
    {st : SkeletonState X N} {τ : Finset (PL.𝔼 X.m)}
    {hτ : τ ∈ X.K.faces} {ζ tol : ℝ}
    (prep : PreparedFaceState X st τ hτ ζ tol) (hζ : 0 ≤ ζ)
    (hfull : (affineSpan ℝ ((X.chart ⟨τ,hτ⟩) '' (τ : Set (PL.𝔼 X.m)))).direction = ⊤)
    (y : PL.𝔼 n) (hy : y ∈ prep.state.extAdm ⟨τ,hτ⟩)
    (P : PolarData n N)
    (hP : ∀ x : PL.𝔼 n, fderiv ℝ (prep.state.extMap ⟨τ,hτ⟩) y x =
      P.J.toEuclideanLin (P.S.toEuclideanLin x)) :
    ∀ x : PL.𝔼 n, ‖P.T.toEuclideanLin x‖ ≤ 2*ζ*‖x‖ := by
  apply polar_T_bound_of_metric P ζ hζ
  intro x
  have h := prep.defect_bound y hy x (by rw [hfull]; trivial)
  rw [hP] at h
  change ‖x‖^2-‖(matrix_isometricLinear P.J P.hJ) (P.S.toEuclideanLin x)‖^2 ≤ _ at h
  rw [(matrix_isometricLinear P.J P.hJ).norm_map] at h
  exact h

/-- All exact active lists at a full-dimensional prepared face satisfy
the flat constraint bound with γ = 2η₀ + 2ζ. This is a direct application
of the induction-state invariant, not a new smallness hypothesis. -/
theorem PreparedFaceState.fullDim_constraint {n N : ℕ} {X : Polyhedron n}
    {st : SkeletonState X N} {τ : Finset (PL.𝔼 X.m)}
    {hτ : τ ∈ X.K.faces} {ζ tol : ℝ}
    (prep : PreparedFaceState X st τ hτ ζ tol) (hζ : 0 ≤ ζ) (hζ1 : 2*ζ < 1)
    (hnot : τ ∉ prep.state.S)
    (hfull : (affineSpan ℝ ((X.chart ⟨τ,hτ⟩) '' (τ : Set (PL.𝔼 X.m)))).direction = ⊤)
    (y : PL.𝔼 n) (hy : y ∈ prep.state.extAdm ⟨τ,hτ⟩)
    (I : Finset (Fin prep.state.numMarks)) (hI : I.Nonempty)
    (hactive : ∀ i ∈ I, (prep.state.marks i).p ∈ simplex τ ∧
      contactDefect X ⟨τ,hτ⟩ (prep.state.extMap ⟨τ,hτ⟩) (prep.state.marks i) y = 0)
    (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (hL : Lᵀ*L=1)
    (V : Matrix (Fin N) (Fin r) ℝ) (hV : Vᵀ*V=1)
    (hspan : LinearMap.range (matrix_isometricLinear L hL).toLinearMap = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart ⟨τ,hτ⟩ (prep.state.marks i).p-y})
    (hmap : ∀ i ∈ I, ∀ u : PL.𝔼 r, L.toEuclideanLin u = X.chart ⟨τ,hτ⟩ (prep.state.marks i).p-y →
      V.toEuclideanLin u = (prep.state.marks i).q-prep.state.extMap ⟨τ,hτ⟩ y)
    (P : PolarData n N)
    (hP : ∀ x : PL.𝔼 n, fderiv ℝ (prep.state.extMap ⟨τ,hτ⟩) y x =
      P.J.toEuclideanLin (P.S.toEuclideanLin x)) :
    ∃ R : ConstraintData P r, R.L=L ∧ R.V=V ∧ R.γ=2*prep.state.η₀+2*ζ := by
  have hreg : y ∈ regularExterior X (some τ) ⟨τ,hτ⟩ (prep.state.extDom ⟨τ,hτ⟩) := by
    simpa [regularExterior] using prep.state.extAdm_sub ⟨τ,hτ⟩ hnot hy
  have hc := prep.state.diff_contact_cond ⟨τ,hτ⟩ hnot y hy hreg I hI hactive r
    (matrix_isometricLinear L hL) (matrix_isometricLinear V hV) hspan hmap
  exact constraint_of_diffContact P prep.state.η₀ (2*ζ) prep.state.η₀_pos.le (by positivity) hζ1
    (prep.fullDim_T_bound hζ hfull y hy P hP) L hL V hV _ hP hc

/-- Polar data for the actual exterior derivative on the prepared
face, including points of the open neighborhood outside the
admissible set. -/
theorem PreparedFaceState.polar_at {n N : ℕ} {X : Polyhedron n}
    {st : SkeletonState X N} {τ : Finset (PL.𝔼 X.m)}
    {hτ : τ ∈ X.K.faces} {ζ tol : ℝ}
    (prep : PreparedFaceState X st τ hτ ζ tol)
    (hnot : τ ∉ prep.state.S) (y : PL.𝔼 n)
    (hy : y ∈ prep.state.extDom ⟨τ,hτ⟩) :
    ∃ P : PolarData n N, ∀ x : PL.𝔼 n,
      fderiv ℝ (prep.state.extMap ⟨τ,hτ⟩) y x =
        P.J.toEuclideanLin (P.S.toEuclideanLin x) := by
  let F := prep.state.extMap ⟨τ,hτ⟩
  let D := fderiv ℝ F y
  let A := Matrix.toEuclideanLin.symm D.toLinearMap
  have hA : A.toEuclideanLin = D.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hreg : y ∈ regularExterior X (some τ) ⟨τ,hτ⟩ (prep.state.extDom ⟨τ,hτ⟩) := by
    simpa [regularExterior] using hy
  have hi : Function.Injective D := prep.state.extMap_imm ⟨τ,hτ⟩ hnot y 
    ((immExterior_off (X := X) (τ := τ) (σ := ⟨τ,hτ⟩) (fun h => h.ne rfl) _).symm.subset hy)
  obtain ⟨c,hc,hc1,hshort⟩ := prep.state.extMap_strict_short ⟨τ,hτ⟩ hnot
  have hLip : LipschitzOnWith (⟨c,hc⟩ : NNReal) F (prep.state.extDom ⟨τ,hτ⟩) :=
    LipschitzOnWith.of_dist_le_mul hshort
  have hnorm : ‖D‖ ≤ c := norm_fderiv_le_of_lipschitzOn ℝ
    ((prep.state.extDom_open ⟨τ,hτ⟩ hnot).mem_nhds hy) hLip
  have hvec (v : Fin n → ℝ) : (D (WithLp.toLp 2 v)).ofLp = A.mulVec v := by
    have h := LinearMap.congr_fun hA (WithLp.toLp 2 v)
    exact congrArg WithLp.ofLp h.symm
  have hAi : Function.Injective A.mulVec := by
    intro u v huv
    have he : D (WithLp.toLp 2 u) = D (WithLp.toLp 2 v) := by
      apply WithLp.ofLp_injective 2
      rw [hvec,hvec,huv]
    exact congrArg WithLp.ofLp (hi he)
  have hAs : ∀ v : Fin n → ℝ, v ≠ 0 →
      dotProduct (A.mulVec v) (A.mulVec v) < dotProduct v v := by
    intro v hv
    let x : PL.𝔼 n := WithLp.toLp 2 v
    have hx : x ≠ 0 := by
      intro he; apply hv; exact congrArg WithLp.ofLp he
    have h := (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    have hn : ‖D x‖ < ‖x‖ := h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hc1)
    have hs := pow_lt_pow_left₀ hn (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hs
    rw [show (D x).ofLp = A.mulVec v from hvec v] at hs
    simpa [x,dotProduct,pow_two] using hs
  obtain ⟨P,hP⟩ := polar_decomposition_exists A hAi hAs
  refine ⟨P,fun x => ?_⟩
  have he := LinearMap.congr_fun hA x
  rw [hP,Matrix.toLpLin_mul_same,LinearMap.comp_apply] at he
  exact he.symm

end PL

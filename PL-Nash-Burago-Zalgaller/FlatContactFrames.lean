module

public import PolarContactBridge
public import NormalizedContactColumns
public import MatrixJoinAffine

@[expose] public section

/-! Matrix form of the normalized contact frames, and the default data
which the flat lemma requires away from its constraint domains. -/

noncomputable section
open Matrix Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace PL

/-- The columns of `contactColumns`, with the moving direction first. -/
def frameMat {n d : ℕ} (S : Submodule ℝ (PL.𝔼 n)) (b : OrthonormalBasis (Fin d) ℝ S)
    (v : PL.𝔼 n) : Matrix (Fin n) (Fin (d+1)) ℝ :=
  fun i c => (contactColumns S b v (finSuccEquiv d c)).ofLp i

theorem frameMat_gram {n d : ℕ} (S : Submodule ℝ (PL.𝔼 n)) (b : OrthonormalBasis (Fin d) ℝ S)
    (v : PL.𝔼 n) (hv : v ∉ S) : (frameMat S b v)ᵀ*frameMat S b v = 1 := by
  have h := orthonormal_iff_ite.mp (contactColumns_orthonormal S b v hv)
  ext i j
  have hh := h (finSuccEquiv d i) (finSuccEquiv d j)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
  simp only [EmbeddingLike.apply_eq_iff_eq] at hh
  rw [Matrix.one_apply,← hh]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,frameMat,dotProduct,star_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem frameMat_continuousOn {n d : ℕ} (S : Submodule ℝ (PL.𝔼 n))
    (b : OrthonormalBasis (Fin d) ℝ S) :
    ContinuousOn (frameMat S b) (S : Set (PL.𝔼 n))ᶜ := by
  have h := contactColumns_continuousOn S b
  rw [continuousOn_pi] at h
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun c => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn (h (finSuccEquiv d c))

theorem frameMat_apply {n d : ℕ} (S : Submodule ℝ (PL.𝔼 n)) (b : OrthonormalBasis (Fin d) ℝ S)
    (v : PL.𝔼 n) (u : PL.𝔼 (d+1)) :
    (frameMat S b v).toEuclideanLin u =
      u 0 • (‖v-S.starProjection v‖⁻¹ • (v-S.starProjection v)) +
        ∑ i : Fin d, u i.succ • (b i : PL.𝔼 n) := by
  ext r
  rw [Matrix.toLpLin_apply]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,frameMat,finSuccEquiv_zero,finSuccEquiv_succ,contactColumns,
    WithLp.ofLp_sum,Finset.sum_apply]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The two independently normalized frames represent the isometry of
an exact contact span. -/
theorem frameMat_pair {n N d : ℕ} (S : Submodule ℝ (PL.𝔼 n)) (T : S →ₗᵢ[ℝ] PL.𝔼 N)
    (b : OrthonormalBasis (Fin d) ℝ S) (v : PL.𝔼 n) (e : PL.𝔼 N) (hv : v ∉ S)
    (hnorm : ‖v‖ = ‖e‖) (hinner : ∀ s : S, inner ℝ v (s : PL.𝔼 n) = inner ℝ e (T s)) :
    e ∉ LinearMap.range T.toLinearMap ∧
    ∀ (t : ℝ) (s : S), ∃ u : PL.𝔼 (d+1),
      (frameMat S b v).toEuclideanLin u = t • v+(s : PL.𝔼 n) ∧
      (frameMat (LinearMap.range T.toLinearMap) (b.map T.equivRange) e).toEuclideanLin u =
        t • e+T s := by
  obtain ⟨hpos,heq,_,_⟩ := contact_frame_extend_fixed S T v e hv hnorm hinner
  have hproj := contact_projection_matches S T v e hinner
  have he : e ∉ LinearMap.range T.toLinearMap := by
    intro h
    have hh : (LinearMap.range T.toLinearMap).starProjection e = e :=
      Submodule.starProjection_eq_self_iff.mpr h
    rw [← hproj,hh,sub_self,norm_zero] at heq
    exact hpos.ne' heq
  refine ⟨he,fun t s => ?_⟩
  let w : S := t • S.orthogonalProjectionOnto v+s
  let u : PL.𝔼 (d+1) := WithLp.toLp 2 (Fin.cons (t*‖v-S.starProjection v‖) (fun i => b.repr w i))
  have hu0 : u 0 = t*‖v-S.starProjection v‖ := rfl
  have hus (i : Fin d) : u i.succ = b.repr w i := rfl
  refine ⟨u,?_,?_⟩
  · rw [frameMat_apply,hu0]
    have hw : ∑ i : Fin d,u i.succ • (b i : PL.𝔼 n) = (w : PL.𝔼 n) := by
      have h := congrArg (Subtype.val : S → PL.𝔼 n) (b.sum_repr w)
      simpa only [hus,Submodule.coe_sum,Submodule.coe_smul] using h
    rw [hw,smul_smul,mul_assoc,mul_inv_cancel₀ hpos.ne',mul_one]
    change t • (v-S.starProjection v)+(t • S.starProjection v+(s : PL.𝔼 n)) = _
    module
  · rw [frameMat_apply,hu0,hproj]
    have hw : ∑ i : Fin d,u i.succ • ((b.map T.equivRange) i : PL.𝔼 N) = T w := by
      have h := congrArg T (b.sum_repr w)
      rw [map_sum] at h
      simp only [map_smul] at h
      exact h
    rw [hw,heq,smul_smul,mul_assoc,mul_inv_cancel₀ (heq ▸ hpos.ne'),mul_one]
    simp only [w,map_add,map_smul]
    module

/-- Strict positivity on the unit sphere over a compact set is stable
in an open neighborhood of that set. -/
theorem sphere_tube {n k : ℕ} (A : Set (PL.𝔼 n)) (φ : PL.𝔼 n → PL.𝔼 k → ℝ)
    (hφ : ∀ y ∈ A, ∀ u ∈ sphere (0 : PL.𝔼 k) 1,
      ContinuousAt (Function.uncurry φ) (y,u) ∧ 0 < φ y u) :
    ∃ O : Set (PL.𝔼 n), IsOpen O ∧ A ⊆ O ∧
      ∀ y ∈ O, ∀ u ∈ sphere (0 : PL.𝔼 k) 1, 0 < φ y u := by
  have h (y : PL.𝔼 n) (hy : y ∈ A) : ∀ᶠ z in 𝓝 y, ∀ u ∈ sphere (0 : PL.𝔼 k) 1, 0 < φ z u := by
    apply (isCompact_sphere (0 : PL.𝔼 k) 1).eventually_forall_of_forall_eventually
    intro u hu
    exact (hφ y hy u hu).1.eventually_const_lt (hφ y hy u hu).2
  refine ⟨interior {y | ∀ u ∈ sphere (0 : PL.𝔼 k) 1, 0 < φ y u},isOpen_interior,?_,
    fun y hy => interior_subset hy⟩
  intro y hy
  exact mem_interior_iff_mem_nhds.mpr (h y hy)

/-- Homogeneous extension of a quadratic inequality from the unit sphere. -/
theorem sq_bound_of_sphere {k : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : PL.𝔼 k →ₗ[ℝ] F) (B : PL.𝔼 k →ₗ[ℝ] G) (c : ℝ)
    (h : ∀ u ∈ sphere (0 : PL.𝔼 k) 1, ‖A u‖^2 ≤ c*(1-‖B u‖^2)) :
    ∀ u, ‖A u‖^2 ≤ c*(‖u‖^2-‖B u‖^2) := by
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hs := h (‖u‖⁻¹ • u) (by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn])
  rw [map_smul,map_smul,norm_smul,norm_smul,norm_inv,norm_norm,mul_pow,mul_pow] at hs
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg ‖u‖)
  have h1 : ‖u‖^2*((‖u‖⁻¹)^2*‖A u‖^2) = ‖A u‖^2 := by field_simp
  have h2 : ‖u‖^2*(c*(1-(‖u‖⁻¹)^2*‖B u‖^2)) = c*(‖u‖^2-‖B u‖^2) := by field_simp
  rwa [h1,h2] at hh

/-- Every polar frame with a small defect carries some constraint of
each admissible rank. Its γ is irrelevant outside constraint domains. -/
theorem constraint_default {n N r : ℕ} (P : PolarData n N) (hr : r ≤ n)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1)
    (hT : ∀ x : PL.𝔼 n, ‖P.T.toEuclideanLin x‖ ≤ t*‖x‖) :
    Nonempty (ConstraintData P r) := by
  let L : Matrix (Fin n) (Fin r) ℝ := fun i j => if i = Fin.castLE hr j then 1 else 0
  have hL : Lᵀ*L=1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [L,Matrix.one_apply]
    change (if Fin.castLE hr j = Fin.castLE hr i then (1:ℝ) else 0) = _
    simp [(Fin.castLE_injective hr).eq_iff,eq_comm]
  let V := P.J*L
  have hV : Vᵀ*V=1 := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc P.Jᵀ,P.hJ,Matrix.one_mul,hL]
  let A : PL.𝔼 n →L[ℝ] PL.𝔼 N :=
    (P.J.toEuclideanLin ∘ₗ P.S.toEuclideanLin).toContinuousLinearMap
  have hA (x : PL.𝔼 n) : A x = P.J.toEuclideanLin (P.S.toEuclideanLin x) := rfl
  let l := matrix_isometricLinear L hL
  let j := matrix_isometricLinear P.J P.hJ
  have hAn (u : PL.𝔼 r) : ‖A (l u)‖ = ‖P.S.toEuclideanLin (l u)‖ := j.norm_map _
  have hvl (u : PL.𝔼 r) : matrix_isometricLinear V hV u = j (l u) := by
    change (P.J*L).toEuclideanLin u = P.J.toEuclideanLin (L.toEuclideanLin u)
    rw [Matrix.toLpLin_mul_same]; rfl
  have hc : DiffContactCond 2 A l (matrix_isometricLinear V hV) := by
    refine ⟨fun u => ?_,fun u hu => ?_,fun u => ?_⟩
    · nlinarith [sq_nonneg ‖A (l u)‖,sq_nonneg ‖u‖]
    · rw [hAn,← l.norm_map u]
      have hne : (l u).ofLp ≠ 0 := by
        intro h
        apply hu
        have h0 : l u = 0 := WithLp.ofLp_injective 2 h
        exact l.injective (h0.trans (map_zero l).symm)
      have h := P.hS_short _ hne
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
      simpa [dotProduct,pow_two] using h
    · have hd := polar_defect_comparison P (l u)
      have hdiff := polar_longitudinal_difference P t ht hT (l u)
      rw [hvl,hA]
      change ‖j (l u)-j (P.S.toEuclideanLin (l u))‖^2 ≤ _
      rw [← map_sub,j.norm_map]
      change _ ≤ 2^2*(‖u‖^2-‖j (P.S.toEuclideanLin (l u))‖^2)
      rw [j.norm_map,← l.norm_map u,← hd.2.2]
      have h1 : ‖l u-P.S.toEuclideanLin (l u)‖ ≤ ‖P.T.toEuclideanLin (l u)‖ :=
        hdiff.trans (mul_le_of_le_one_left (norm_nonneg _) ht1.le)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,hd.1,sq_nonneg ‖P.M.toEuclideanLin (l u)‖]
  obtain ⟨R,_⟩ := constraint_of_diffContact P 2 t (by norm_num) ht ht1 hT L hL V hV A hA hc
  exact ⟨R⟩

/-- Polar data of an injective linear map strictly shortening all vectors. -/
theorem polar_of_strict {n N : ℕ} (D : PL.𝔼 n →L[ℝ] PL.𝔼 N)
    (hi : Function.Injective D) (hs : ∀ x, x ≠ 0 → ‖D x‖ < ‖x‖) :
    ∃ P : PolarData n N, ∀ x, D x = P.J.toEuclideanLin (P.S.toEuclideanLin x) := by
  let A := Matrix.toEuclideanLin.symm D.toLinearMap
  have hA : A.toEuclideanLin = D.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hvec (v : Fin n → ℝ) : (D (WithLp.toLp 2 v)).ofLp = A.mulVec v :=
    congrArg WithLp.ofLp (LinearMap.congr_fun hA (WithLp.toLp 2 v)).symm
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
    have hx : x ≠ 0 := fun he => hv (congrArg WithLp.ofLp he)
    have h := pow_lt_pow_left₀ (hs x hx) (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h
    rw [show (D x).ofLp = A.mulVec v from hvec v] at h
    simpa [x,dotProduct,pow_two] using h
  obtain ⟨P,hP⟩ := polar_decomposition_exists A hAi hAs
  refine ⟨P,fun x => ?_⟩
  have he := LinearMap.congr_fun hA x
  rw [hP,Matrix.toLpLin_mul_same,LinearMap.comp_apply] at he
  exact he.symm

/-- A fixed polar datum with an arbitrarily small defect. -/
theorem polar_default {n N : ℕ} (hle : n ≤ N) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ P : PolarData n N, ∀ x : PL.𝔼 n, ‖P.T.toEuclideanLin x‖ ≤ 2*t*‖x‖ := by
  let J₀ : (⊥ : Submodule ℝ (PL.𝔼 n)) →ₗᵢ[ℝ] PL.𝔼 N :=
    { toLinearMap := 0
      norm_map' := fun v => by
        have hv : v = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp v.2)
        simp [hv] }
  obtain ⟨J,_⟩ := linearIsometry_extend hle (⊥ : Submodule ℝ (PL.𝔼 n)) J₀
  let s := Real.sqrt (1-t^2)
  have hs0 : 0 < 1-t^2 := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.mpr hs0
  have hs2 : s^2 = 1-t^2 := Real.sq_sqrt hs0.le
  have hs1 : s < 1 := by nlinarith [sq_pos_of_pos ht]
  let D : PL.𝔼 n →L[ℝ] PL.𝔼 N := s • J.toContinuousLinearMap
  have hD (x : PL.𝔼 n) : ‖D x‖ = s*‖x‖ := by
    change ‖s • J x‖ = _
    rw [norm_smul,J.norm_map,Real.norm_of_nonneg hs.le]
  obtain ⟨P,hP⟩ := polar_of_strict D (by
      intro x y h
      have h' : D (x-y)=0 := by rw [map_sub,h,sub_self]
      have hn := hD (x-y)
      rw [h',norm_zero] at hn
      have : ‖x-y‖=0 := by
        rcases mul_eq_zero.mp hn.symm with h | h
        · exact (hs.ne' h).elim
        · exact h
      exact sub_eq_zero.mp (norm_eq_zero.mp this))
    (fun x hx => by rw [hD]; exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hs1)
  refine ⟨P,polar_T_bound_of_metric P t ht.le ?_⟩
  intro x
  have h := hP x
  have hn : ‖P.S.toEuclideanLin x‖ = s*‖x‖ := by
    rw [← hD,h]
    exact ((matrix_isometricLinear P.J P.hJ).norm_map _).symm
  rw [hn,mul_pow,hs2]
  nlinarith

end PL

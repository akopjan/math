module

public import RequestProject.Waists.EuclideanBall
public import RequestProject.Waists.Intervals

/-!
# Minkowski content under diagonal linear maps (Akopyan–Karasev, arXiv:1608.06279, Theorem 2)

For `L = diag(a₁, …, aₙ)` with `0 < a₁ ≤ … ≤ aₙ` and `X ⊆ ℝⁿ` of dimension `n - m`
(codimension `m`),
`a₁ ⋯ a_{n-m} · M(X) ≤ M(L X) ≤ a_{m+1} ⋯ aₙ · M(X)`, where `M` is the lower Minkowski content.

As in the paper, the upper bound is obtained by writing `L` as a homothety followed by
stretchings and shrinkings of single coordinates:
* a homothety of ratio `c` multiplies `M` by `c^{n-m}` (`minkowski_smul_le`);
* stretching coordinates (`cᵢ ≥ 1`) multiplies `M` by at most `∏ cᵢ` (`minkowski_diag_le_of_one_le`);
* shrinking a coordinate does not increase `M` (`minkowski_diag_le_of_le_one`); this is proved by
  slicing along the coordinate and using `volume_iUnion_Ioo_smul_le`.
The lower bound follows by applying the upper bound to `L⁻¹`.
-/

@[expose] public section

noncomputable section

namespace Waists

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise

/-! ### Diagonal maps -/

/-- The diagonal linear map `x ↦ (a₁x₁, …, aₙxₙ)`. -/
def diag {n : ℕ} (a : Fin n → ℝ) : E n →ₗ[ℝ] E n where
  toFun x := WithLp.toLp 2 fun i => a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

@[simp] theorem diag_apply {n : ℕ} (a : Fin n → ℝ) (x : E n) (i : Fin n) :
    diag a x i = a i * x i := rfl

theorem diag_diag {n : ℕ} (a b : Fin n → ℝ) (x : E n) :
    diag a (diag b x) = diag (fun i => a i * b i) x := by
  ext i; simp [mul_assoc]

theorem diag_one {n : ℕ} (x : E n) : diag (fun _ => 1) x = x := by
  ext i; simp

theorem det_diag {n : ℕ} (a : Fin n → ℝ) : LinearMap.det (diag a) = ∏ i, a i := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (diag a) = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [diag, Matrix.diagonal_apply, EuclideanSpace.single_apply]
  rw [this, Matrix.det_diagonal]

/-- A diagonal map with entries in `[-1, 1]` does not increase norms. -/
theorem norm_diag_le {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, |d i| ≤ 1) (v : E n) :
    ‖diag d v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [diag_apply, norm_mul, mul_pow]
  have : ‖d i‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [hd i, abs_nonneg (d i), sq_abs (d i)]
  nlinarith [sq_nonneg ‖v i‖]

theorem volume_image_diag {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (A : Set (E n)) :
    volume (diag a '' A) = ENNReal.ofReal (∏ i, a i) * volume A := by
  rw [Measure.addHaar_image_linearMap, det_diag,
    abs_of_pos (Finset.prod_pos fun i _ => ha i)]

/-! ### Generalities on the Minkowski content -/

theorem liminf_comp_mul {g : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c) :
    liminf (fun t => g (c * t)) (𝓝[>] 0) = liminf g (𝓝[>] 0) := by
  have hmap : Filter.map (fun t : ℝ => c * t) (𝓝[>] 0) = 𝓝[>] 0 := by
    rw [nhdsWithin, Filter.map_inf (mul_right_injective₀ hc.ne'), Filter.map_principal,
      show (fun t : ℝ => c * t) = (Homeomorph.mulLeft₀ c hc.ne' : ℝ → ℝ) from rfl,
      Homeomorph.map_nhds_eq]
    simp [Set.image_mul_left_Ioi hc]
  rw [show (fun t => g (c * t)) = g ∘ (fun t => c * t) from rfl, liminf_comp, hmap]

theorem liminf_const_mul {α : Type*} {F : Filter α} [F.NeBot] {u : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) : liminf (fun x => C * u x) F = C * liminf u F := by
  rcases eq_or_ne C 0 with rfl | hC0
  · simp [liminf_const]
  exact ((ENNReal.mulLeftOrderIso C (ENNReal.isUnit_iff.2 ⟨hC0, hC⟩)).liminf_apply).symm

/-- If `μ(A + t) ≤ C μ(B + ct)` for small `t`, then `M(A) ≤ c^m C M(B)`. -/
theorem minkowski_le_of_volume_le {n m : ℕ} {A B : Set (E n)} {C c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), volume (nbhd dist A t) ≤
      ENNReal.ofReal C * volume (nbhd dist B (c * t))) :
    minkowski volume dist m A ≤ ENNReal.ofReal (c ^ m * C) * minkowski volume dist m B := by
  rw [minkowski, minkowski, ← liminf_comp_mul hc (g := fun t => volume (nbhd dist B t) /
    volume (closedBall (0 : E m) t)), ← liminf_const_mul ENNReal.ofReal_ne_top]
  refine liminf_le_liminf ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have hv0 : volume (closedBall (0 : E m) t) ≠ 0 := (measure_closedBall_pos _ _ ht0).ne'
  have hvt : volume (closedBall (0 : E m) t) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hball : volume (closedBall (0 : E m) (c * t)) =
      ENNReal.ofReal (c ^ m) * volume (closedBall (0 : E m) t) := by
    rw [volume_closedBall_E _ (by positivity), volume_closedBall_E _ ht0.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), mul_pow]
  rw [hball, ENNReal.ofReal_mul (by positivity)]
  calc volume (nbhd dist A t) / volume (closedBall (0 : E m) t)
      ≤ ENNReal.ofReal C * volume (nbhd dist B (c * t)) / volume (closedBall (0 : E m) t) := by
        gcongr
    _ = ENNReal.ofReal (c ^ m) * (ENNReal.ofReal C * volume (nbhd dist B (c * t))) /
          (ENNReal.ofReal (c ^ m) * volume (closedBall (0 : E m) t)) := by
        have hcm : ENNReal.ofReal (c ^ m) ≠ 0 := by simp [hc]
        rw [ENNReal.mul_div_mul_left _ _ hcm ENNReal.ofReal_ne_top]
    _ = _ := by rw [← mul_assoc, mul_div_assoc]

/-! ### Homotheties -/

theorem nbhd_smul {n : ℕ} (A : Set (E n)) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    nbhd dist (c • A) (c * t) = c • nbhd dist A t := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    refine ⟨c⁻¹ • x, ⟨a, ha, ?_⟩, by simp [smul_smul, hc.ne']⟩
    have := dist_smul₀ c⁻¹ x (c • a)
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hc)] at this
    rw [this, inv_mul_le_iff₀ hc]; exact hx
  · rintro ⟨y, ⟨a, ha, hy⟩, rfl⟩
    refine ⟨c • a, ⟨a, ha, rfl⟩, ?_⟩
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hy hc.le

theorem minkowski_smul_le {n m : ℕ} (hm : m ≤ n) (A : Set (E n)) {c : ℝ} (hc : 0 < c) :
    minkowski volume dist m (c • A) ≤ ENNReal.ofReal (c ^ (n - m)) * minkowski volume dist m A := by
  have h := minkowski_le_of_volume_le (m := m) (A := c • A) (B := A) (C := c ^ n) (c := c⁻¹)
    (inv_pos.2 hc) (Eventually.of_forall fun t => ?_)
  · refine h.trans_eq ?_
    congr 2
    rw [inv_pow, ← div_eq_inv_mul, pow_sub₀ _ hc.ne' hm, div_eq_mul_inv]
  · have : nbhd dist (c • A) t = c • nbhd dist A (c⁻¹ * t) := by
      rw [← nbhd_smul A hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [this, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]

/-! ### Stretching -/

theorem minkowski_diag_le_of_one_le {n m : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 1 ≤ c i) (A : Set (E n)) :
    minkowski volume dist m (diag c '' A) ≤
      ENNReal.ofReal (∏ i, c i) * minkowski volume dist m A := by
  have hc0 : ∀ i, 0 < c i := fun i => one_pos.trans_le (hc i)
  have h := minkowski_le_of_volume_le (m := m) (A := diag c '' A) (B := A) (C := ∏ i, c i)
    (c := 1) one_pos (Eventually.of_forall fun t => ?_)
  · simpa using h
  · rw [one_mul, ← volume_image_diag hc0]
    refine measure_mono ?_
    rintro x ⟨_, ⟨a, ha, rfl⟩, hx⟩
    refine ⟨diag (fun i => (c i)⁻¹) x, ⟨a, ha, ?_⟩, ?_⟩
    · have hx' : diag (fun i => (c i)⁻¹) x - a = diag (fun i => (c i)⁻¹) (x - diag c a) := by
        rw [map_sub, diag_diag]
        congr 1
        ext i; simp [inv_mul_cancel₀ (hc0 i).ne']
      rw [dist_eq_norm, hx']
      refine (norm_diag_le (fun i => ?_) _).trans (by rwa [← dist_eq_norm])
      rw [abs_of_pos (inv_pos.2 (hc0 i))]
      exact inv_le_one_of_one_le₀ (hc i)
    · rw [diag_diag]
      ext i; simp [mul_inv_cancel₀ (hc0 i).ne']

/-! ### Shrinking -/

/-- Distance in coordinates adapted to the `j`-th axis. -/
theorem dist_insertNth_sq {n : ℕ} (j : Fin (n + 1)) (s : ℝ) (z : Fin n → ℝ) (y : E (n + 1)) :
    dist (WithLp.toLp 2 (Fin.insertNth j s z) : E (n + 1)) y ^ 2 =
      (s - y j) ^ 2 + ∑ i, (z i - y (j.succAbove i)) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_succAbove _ j]
  simp [Real.dist_eq, sq_abs]

/-- **Shrinking one coordinate does not increase the volume of a union of balls of radius `r`**
(slicing along the coordinate and `volume_iUnion_Ioo_smul_le`). -/
theorem volume_ballUnion_shrink {n : ℕ} (j : Fin n) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (A : Set (E n)) {r : ℝ} (hr : 0 < r) :
    volume (⋃ x ∈ diag (Function.update (fun _ => 1) j b) '' A, ball x r) ≤
      volume (⋃ x ∈ A, ball x r) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  set S := diag (Function.update (fun _ => (1 : ℝ)) j b)
  set ψ : ℝ × (Fin n' → ℝ) → E (n' + 1) := fun p => WithLp.toLp 2 (Fin.insertNth j p.1 p.2)
  have hψ : MeasurePreserving ψ (volume.prod volume) volume := by
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n' + 1) => (volume : Measure ℝ)) j).symm
    exact (PiLp.volume_preserving_toLp (Fin (n' + 1))).comp h1
  have hSj : ∀ x : E (n' + 1), S x j = b * x j := fun x => by simp [S]
  have hSo : ∀ (x : E (n' + 1)) i, S x (j.succAbove i) = x (j.succAbove i) := fun x i => by
    simp [S]
  have hopen : ∀ B : Set (E (n' + 1)), MeasurableSet (⋃ x ∈ B, ball x r) := fun B =>
    (isOpen_biUnion fun x _ => isOpen_ball).measurableSet
  have hvol : ∀ B : Set (E (n' + 1)), volume (⋃ x ∈ B, ball x r) =
      ∫⁻ z, volume {s | ψ (s, z) ∈ ⋃ x ∈ B, ball x r} := by
    intro B
    rw [← hψ.measure_preimage (hopen B).nullMeasurableSet,
      Measure.prod_apply_symm (hψ.measurable (hopen B))]
    rfl
  rw [hvol, hvol]
  refine lintegral_mono fun z => ?_
  -- one slice
  set D : E (n' + 1) → ℝ := fun x => ∑ i, (z i - x (j.succAbove i)) ^ 2
  set ι := {x : E (n' + 1) // x ∈ A ∧ D x < r ^ 2}
  have hρ : ∀ x : ι, 0 < √(r ^ 2 - D x.1) := fun x => Real.sqrt_pos.2 (sub_pos.2 x.2.2)
  have hmem : ∀ (s c d : ℝ), |s - c| < √(r ^ 2 - d) ↔ (s - c) ^ 2 + d < r ^ 2 := fun s c d => by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; constructor <;> intro h <;> linarith
  have hIoo : ∀ (s c ρ : ℝ), s ∈ Ioo (c - ρ) (c + ρ) ↔ |s - c| < ρ := fun s c ρ => by
    rw [mem_Ioo, abs_sub_lt_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  calc volume {s | ψ (s, z) ∈ ⋃ x ∈ S '' A, ball x r}
      ≤ volume (⋃ x : ι, Ioo (b * x.1 j - √(r ^ 2 - D x.1)) (b * x.1 j + √(r ^ 2 - D x.1))) := by
        refine measure_mono fun s hs => ?_
        simp only [mem_setOf_eq, mem_iUnion, mem_ball] at hs
        obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := hs
        have h2 := dist_insertNth_sq j s z (S x)
        rw [hSj] at h2
        simp only [hSo] at h2
        have hd2 : dist (ψ (s, z)) (S x) ^ 2 < r ^ 2 := by
          have := dist_nonneg (x := ψ (s, z)) (y := S x)
          nlinarith
        have hD : D x < r ^ 2 := by
          have : D x ≤ dist (ψ (s, z)) (S x) ^ 2 := by rw [h2]; nlinarith [sq_nonneg (s - b * x j)]
          linarith
        refine mem_iUnion.2 ⟨⟨x, hx, hD⟩, (hIoo _ _ _).2 ((hmem _ _ _).2 ?_)⟩
        exact h2 ▸ hd2
    _ ≤ volume (⋃ x : ι, Ioo (x.1 j - √(r ^ 2 - D x.1)) (x.1 j + √(r ^ 2 - D x.1))) :=
        volume_iUnion_Ioo_smul_le (fun x : ι => x.1 j) _ hρ hb0 hb1
    _ ≤ volume {s | ψ (s, z) ∈ ⋃ x ∈ A, ball x r} := by
        refine measure_mono fun s hs => ?_
        obtain ⟨x, hx⟩ := mem_iUnion.1 hs
        have h1 := (hmem _ _ _).1 ((hIoo _ _ _).1 hx)
        have h2 := dist_insertNth_sq j s z x.1
        simp only [mem_setOf_eq, mem_iUnion, mem_ball]
        refine ⟨x.1, x.2.1, ?_⟩
        have : dist (ψ (s, z)) x.1 ^ 2 < r ^ 2 := by rw [h2]; exact h1
        exact lt_of_pow_lt_pow_left₀ 2 hr.le this

/-- Shrinking one coordinate does not increase the Minkowski content. -/
theorem minkowski_shrink_coord {n m : ℕ} (j : Fin n) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (A : Set (E n)) :
    minkowski volume dist m (diag (Function.update (fun _ => 1) j b) '' A) ≤
      minkowski volume dist m A := by
  set S := diag (Function.update (fun _ => (1 : ℝ)) j b)
  have key : ∀ c : ℝ, 1 < c → minkowski volume dist m (S '' A) ≤
      ENNReal.ofReal (c ^ m * 1) * minkowski volume dist m A := by
    intro c hc
    refine minkowski_le_of_volume_le (by linarith) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [ENNReal.ofReal_one, one_mul]
    calc volume (nbhd dist (S '' A) t) ≤ volume (⋃ x ∈ S '' A, ball x (c * t)) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨y, hy, hxy⟩ := hx
          exact mem_biUnion hy (mem_ball.2 (by nlinarith))
      _ ≤ volume (⋃ x ∈ A, ball x (c * t)) :=
          volume_ballUnion_shrink j hb0 hb1 A (by nlinarith)
      _ ≤ _ := measure_mono (iUnion₂_subset fun x hx y hy =>
          (⟨x, hx, (mem_ball.1 hy).le⟩ : y ∈ nbhd dist A (c * t)))
  have hlim : Tendsto (fun c : ℝ => ENNReal.ofReal (c ^ m * 1) * minkowski volume dist m A)
      (𝓝[>] 1) (𝓝 (minkowski volume dist m A)) := by
    have : Tendsto (fun c : ℝ => ENNReal.ofReal (c ^ m * 1)) (𝓝[>] 1) (𝓝 1) := by
      have hc : Continuous fun c : ℝ => ENNReal.ofReal (c ^ m * 1) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const this (Or.inl one_ne_zero)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun c hc => key c hc)

theorem minkowski_diag_le_of_le_one {n m : ℕ} {c : Fin n → ℝ} (hc0 : ∀ i, 0 < c i)
    (hc1 : ∀ i, c i ≤ 1) (A : Set (E n)) :
    minkowski volume dist m (diag c '' A) ≤ minkowski volume dist m A := by
  classical
  have key : ∀ T : Finset (Fin n), minkowski volume dist m
      (diag (fun i => if i ∈ T then c i else 1) '' A) ≤ minkowski volume dist m A := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false]
      rw [show (fun x => diag (fun _ => (1 : ℝ)) x) = id from funext diag_one, image_id]
    | insert j T hj ih =>
      have himg : diag (fun i => if i ∈ insert j T then c i else 1) '' A =
          diag (Function.update (fun _ => 1) j (c j)) ''
            (diag (fun i => if i ∈ T then c i else 1) '' A) := by
        rw [image_image]
        refine image_congr fun x _ => ?_
        rw [diag_diag]
        ext i
        simp only [diag_apply]
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [hi, Finset.mem_insert]
      rw [himg]
      exact (minkowski_shrink_coord j (hc0 j) (hc1 j) _).trans ih
  simpa using key Finset.univ

/-! ### Theorem 2 -/

/-- **Upper bound.**  If `T` consists of `n - m` indices carrying the largest entries of `a`, then
`M(diag a X) ≤ (∏_{i ∈ T} aᵢ) M(X)`. -/
theorem minkowski_diag_le {n m : ℕ} (hm : m < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {T : Finset (Fin n)} (hT : T.card = n - m) (hsep : ∀ i ∉ T, ∀ j ∈ T, a i ≤ a j)
    (X : Set (E n)) :
    minkowski volume dist m (diag a '' X) ≤
      ENNReal.ofReal (∏ i ∈ T, a i) * minkowski volume dist m X := by
  have hT0 : T.Nonempty := Finset.card_pos.1 (by omega)
  set l := T.inf' hT0 a
  have hl : 0 < l := (Finset.lt_inf'_iff hT0).2 fun i _ => ha i
  have hlT : ∀ j ∈ T, l ≤ a j := fun j hj => Finset.inf'_le a hj
  have hlN : ∀ i ∉ T, a i ≤ l := fun i hi => (Finset.le_inf'_iff hT0 a).2 fun j hj => hsep i hi j hj
  set cT : Fin n → ℝ := fun i => if i ∈ T then a i / l else 1
  set cN : Fin n → ℝ := fun i => if i ∈ T then 1 else a i / l
  have hcT : ∀ i, 1 ≤ cT i := fun i => by
    simp only [cT]; split_ifs with h
    · rw [le_div_iff₀ hl, one_mul]; exact hlT i h
    · exact le_rfl
  have hcN0 : ∀ i, 0 < cN i := fun i => by
    simp only [cN]; split_ifs
    · exact one_pos
    · exact div_pos (ha i) hl
  have hcN1 : ∀ i, cN i ≤ 1 := fun i => by
    simp only [cN]; split_ifs with h
    · exact le_rfl
    · rw [div_le_iff₀ hl, one_mul]; exact hlN i h
  have hdecomp : diag a '' X = l • (diag cT '' (diag cN '' X)) := by
    rw [image_image, ← image_smul, image_image]
    refine image_congr fun x _ => ?_
    ext i
    simp only [PiLp.smul_apply, diag_apply, smul_eq_mul, cT, cN]
    split_ifs <;> field_simp
  have hprod : l ^ (n - m) * ∏ i, cT i = ∏ i ∈ T, a i := by
    simp only [cT]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_div_distrib, Finset.prod_const, hT,
      mul_div_cancel₀ _ (pow_ne_zero _ hl.ne')]
  calc minkowski volume dist m (diag a '' X)
      ≤ ENNReal.ofReal (l ^ (n - m)) * minkowski volume dist m (diag cT '' (diag cN '' X)) := by
        rw [hdecomp]; exact minkowski_smul_le hm.le _ hl
    _ ≤ ENNReal.ofReal (l ^ (n - m)) * (ENNReal.ofReal (∏ i, cT i) *
          minkowski volume dist m (diag cN '' X)) := by
        gcongr; exact minkowski_diag_le_of_one_le hcT _
    _ ≤ ENNReal.ofReal (l ^ (n - m)) * (ENNReal.ofReal (∏ i, cT i) *
          minkowski volume dist m X) := by
        gcongr; exact minkowski_diag_le_of_le_one hcN0 hcN1 _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hprod]

/-- **Lower bound.**  If `T` consists of `n - m` indices carrying the smallest entries of `a`,
then `(∏_{i ∈ T} aᵢ) M(X) ≤ M(diag a X)`. -/
theorem le_minkowski_diag {n m : ℕ} (hm : m < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {T : Finset (Fin n)} (hT : T.card = n - m) (hsep : ∀ i ∈ T, ∀ j ∉ T, a i ≤ a j)
    (X : Set (E n)) :
    ENNReal.ofReal (∏ i ∈ T, a i) * minkowski volume dist m X ≤
      minkowski volume dist m (diag a '' X) := by
  have ha' : ∀ i, 0 < (a i)⁻¹ := fun i => inv_pos.2 (ha i)
  have h := minkowski_diag_le hm ha' hT (fun i hi j hj => inv_anti₀ (ha j) (hsep j hj i hi))
    (diag a '' X)
  have hX : diag (fun i => (a i)⁻¹) '' (diag a '' X) = X := by
    rw [image_image]
    conv_rhs => rw [← image_id X]
    refine image_congr fun x _ => ?_
    rw [diag_diag]; ext i; simp [inv_mul_cancel₀ (ha i).ne']
  rw [hX] at h
  calc ENNReal.ofReal (∏ i ∈ T, a i) * minkowski volume dist m X
      ≤ ENNReal.ofReal (∏ i ∈ T, a i) * (ENNReal.ofReal (∏ i ∈ T, (a i)⁻¹) *
          minkowski volume dist m (diag a '' X)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (ha i).le),
          ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => mul_inv_cancel₀ (ha i).ne']
        simp

end Waists

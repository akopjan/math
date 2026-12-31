module

public import BiLipschitzExtension.Contracts

@[expose] public section

noncomputable section

open Set

namespace BiLipschitzExtension

private theorem coveringSelector {n : ℕ} {S : Set (E n)} {R : ℝ}
    (hR : 0 < R) (cover : ∀ x : E n, ∃ s : S, dist x s.val ≤ R) :
    ∃ π : E n → S, (∀ s : S, π s.val = s) ∧ ∀ x, dist x (π x).val ≤ R := by
  classical
  let π (x : E n) : S := if hx : x ∈ S then ⟨x, hx⟩ else (cover x).choose
  refine ⟨π, fun s => Subtype.ext (by simp [π, s.property]), fun x => ?_⟩
  by_cases hx : x ∈ S
  · simpa [π, hx] using hR.le
  · simpa [π, hx] using (cover x).choose_spec

private theorem coarseOfSelector {n : ℕ} {S : Set (E n)} {H R : ℝ}
    (hH : 1 ≤ H) (hR : 0 < R) (π : E n → S) (hp : ∀ x, dist x (π x).val ≤ R)
    (f : S → E n) (hf : ∀ x y, Pair H f x y) : Coarse H (2*H*R) (f ∘ π) := by
  intro x y
  have hpos : 0 < H := zero_lt_one.trans_le hH
  have hx := hp x
  have hy := hp y
  have hx' : dist (π x).val x ≤ R := by rwa [dist_comm]
  have hy' : dist (π y).val y ≤ R := by rwa [dist_comm]
  have hxy : dist x y ≤ dist (π x).val (π y).val + 2*R := by
    linarith only [hx, hy', dist_triangle x (π x).val y, dist_triangle (π x).val (π y).val y]
  have hπ : dist (π x).val (π y).val ≤ dist x y + 2*R := by
    linarith only [hx', hy, dist_triangle (π x).val x (π y).val, dist_triangle x y (π y).val]
  obtain ⟨hlo, hup⟩ := hf (π x) (π y)
  change dist (π x).val (π y).val ≤ H * dist (f (π x)) (f (π y)) at hlo
  change dist (f (π x)) (f (π y)) ≤ H * dist (π x).val (π y).val at hup
  change dist x y / H - 2*H*R ≤ dist (f (π x)) (f (π y)) ∧
    dist (f (π x)) (f (π y)) ≤ H * dist x y + 2*H*R
  constructor
  · have hl : dist x y / H ≤ dist (f (π x)) (f (π y)) + (2*R)/H := by
      apply (div_le_iff₀ hpos).mpr
      rw [add_mul, div_mul_cancel₀ _ hpos.ne']
      linarith only [hxy, hlo]
    have h₁ : (2*R)/H ≤ 2*R := div_le_self (by positivity) hH
    have h₂ : 2*R ≤ 2*H*R := by
      calc
        2*R = 2*1*R := by ring
        _ ≤ 2*H*R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num)) hR.le
    linarith only [hl, h₁, h₂]
  · calc
      _ ≤ H * dist (π x).val (π y).val := hup
      _ ≤ H * (dist x y + 2*R) := mul_le_mul_of_nonneg_left hπ hpos.le
      _ = _ := by ring

/-- Correct a coarse approximation on the separated source points. The
matching distortion is chosen before the radii and source map are given. -/
theorem extension_of_approximation_matching (n : ℕ) (ha : Approximation n) (hm : Matching n)
    (H D : ℝ) (hH : 1 ≤ H) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (r R : ℝ), 0 < r → 0 < R → R / r ≤ D →
      ∀ (S : Set (EuclideanSpace ℝ (Fin n))),
        (∀ x y : S, x ≠ y → r ≤ dist x y) →
        (∀ x : EuclideanSpace ℝ (Fin n), ∃ s : S, dist x s.val ≤ R) →
      ∀ (f : S → EuclideanSpace ℝ (Fin n)),
        (∀ x y : S, dist x y ≤ H * dist (f x) (f y) ∧
          dist (f x) (f y) ≤ H * dist x y) →
      ∃ F : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
        (∀ s : S, F s.val = f s) ∧
        ∀ x y, dist x y ≤ C * dist (F x) (F y) ∧
          dist (F x) (F y) ≤ C * dist x y := by
  obtain ⟨J, A, hJ, hA, happrox⟩ := ha H hH
  let L := max J H
  have hL : 1 ≤ L := hJ.trans (le_max_left J H)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  let M := A*2*H*D*L
  obtain ⟨K, hK, hmatch⟩ := hm M (by dsimp [M]; positivity)
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨J*K, one_le_mul_of_one_le_of_one_le hJ hK, ?_⟩
  intro r R hr hR hDR S hsep cover f hf
  obtain ⟨π, hpS, hp⟩ := coveringSelector hR cover
  obtain ⟨P, hP, hClose⟩ := happrox (2*H*R) (f ∘ π) (by positivity)
    (coarseOfSelector hH hR π hp f hf)
  let s := r / L
  have hs : 0 < s := div_pos hr hLpos
  let a (x : S) := P x.val
  have hsa : Sep s a := by
    intro x y hxy
    apply (div_le_iff₀ hLpos).mpr
    have hPxy := (hP x.val (mem_univ _) y.val (mem_univ _)).1
    have he : r ≤ dist x.val y.val := hsep x y hxy
    rw [mul_comm]
    exact he.trans (hPxy.trans (mul_le_mul_of_nonneg_right (le_max_left J H) dist_nonneg))
  have hsb : Sep s f := by
    intro x y hxy
    apply (div_le_iff₀ hLpos).mpr
    rw [mul_comm]
    exact (hsep x y hxy).trans ((hf x y).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right J H) dist_nonneg))
  have hbudget : A * (2*H*R) ≤ M*s := by
    have hR' : R ≤ D*r := (div_le_iff₀ hr).mp hDR
    calc
      _ = (A*2*H)*R := by ring
      _ ≤ (A*2*H)*(D*r) := mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = M*s := by
        dsimp [M, s]
        field_simp
  obtain ⟨T, hT, hfix⟩ := hmatch S a f s hs hsa hsb (fun x => by
    have hc := hClose x.val (mem_univ _)
    change dist (P x.val) (f (π x.val)) ≤ A*(2*H*R) at hc
    rw [hpS] at hc
    exact hc.trans hbudget)
  refine ⟨P.trans T, hfix, ?_⟩
  intro x y
  obtain ⟨hPx, hPy⟩ := hP x (mem_univ _) y (mem_univ _)
  obtain ⟨hTx, hTy⟩ := hT (P x) (mem_univ _) (P y) (mem_univ _)
  change dist x y ≤ (J*K) * dist (T (P x)) (T (P y)) ∧
    dist (T (P x)) (T (P y)) ≤ (J*K) * dist x y
  constructor
  · exact hPx.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTx hJpos.le)
  · calc
      _ ≤ K * dist (P x) (P y) := hTy
      _ ≤ K * (J * dist x y) := mul_le_mul_of_nonneg_left hPy hKpos.le
      _ = _ := by ring

end BiLipschitzExtension

end


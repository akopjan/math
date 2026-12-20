module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Numerical

@[expose] public section
namespace BoxPiercing

open Filter Topology

/-- Every fixed polynomial bound is eventually smaller than 2^h. -/
theorem eventually_poly_le_pow (C L : ℕ) :
    ∀ᶠ h : ℕ in atTop, C*h^L ≤ 2^h := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt L (r := (2:ℝ)) (by norm_num)
  have h' := (tendsto_const_nhds (x := (C:ℝ))).mul h
  have he : ∀ᶠ h : ℕ in atTop, (C:ℝ)*((h:ℝ)^L/(2:ℝ)^h) < 1 := by
    apply h'.eventually (p := fun x : ℝ => x < 1)
    change Set.Iio (1:ℝ) ∈ 𝓝 ((C:ℝ)*0)
    simpa only [mul_zero] using (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [he] with h hh
  have hh' : (C:ℝ)*(h:ℝ)^L < (2:ℝ)^h := by
    rw [←mul_div_assoc] at hh
    exact (div_lt_one (by positivity)).mp hh
  exact_mod_cast hh'.le

/-- Parameters of the finite construction: slots grow quadratically, and
the auxiliary positions grow linearly in h. These elementary growth
comparisons are bundled so later proofs use only natural arithmetic. -/
theorem polynomial_overheads (T K r p c H : ℕ) :
    ∀ᶠ z : ℕ in atTop,
      let h := H*z
      let t := 4*p*c*h^2
      let I := T*t
      I^3 ≤ 2^z ∧ K*(I^2)^r ≤ 2^z ∧ I ≤ 2^z ∧
      T+(t*I^2)^T ≤ 2^z ∧
      I*(p*(I+1)^p+1) ≤ 2^z ∧ 1+2*h ≤ 2^z := by
  let t0 := 4*p*c*H^2
  let I0 := T*t0
  have h₁ := eventually_poly_le_pow (I0^3) 6
  have h₂ := eventually_poly_le_pow (K*(I0^2)^r) (4*r)
  have h₃ := eventually_poly_le_pow I0 2
  have h₄ := eventually_poly_le_pow (T+(t0*I0^2)^T) (6*T)
  have h₅ := eventually_poly_le_pow (I0*(p*(I0+1)^p+1)) (2*(p+1))
  have h₆ := eventually_poly_le_pow (1+2*H) 1
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆, eventually_ge_atTop (1:ℕ)] with z h₁ h₂ h₃ h₄ h₅ h₆ hz
  dsimp only
  have ht : 4*p*c*(H*z)^2 = t0*z^2 := by dsimp [t0]; ring
  have hi : T*(t0*z^2) = I0*z^2 := by dsimp [I0]; ring
  rw [ht,hi]
  refine ⟨?_,?_,h₃,?_,?_,?_⟩
  · simpa only [mul_pow,←pow_mul] using h₁
  · calc
      _ = K*(I0^2)^r*z^(4*r) := by rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul]; ring_nf
      _ ≤ _ := h₂
  · calc
      _ = T+(t0*I0^2)^T*z^(6*T) := by
        congr 1
        rw [show t0*z^2*(I0*z^2)^2 = (t0*I0^2)*z^6 by ring,mul_pow,←pow_mul]
      _ ≤ (T+(t0*I0^2)^T)*z^(6*T) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)) _
      _ ≤ _ := h₄
  · have hplus : I0*z^2+1 ≤ (I0+1)*z^2 := by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
    calc
      _ ≤ I0*z^2*(p*((I0+1)*z^2)^p+1) := by gcongr
      _ = I0*z^2*(p*(I0+1)^p*z^(2*p)+1) := by rw [mul_pow,←pow_mul]; ring
      _ ≤ I0*z^2*((p*(I0+1)^p+1)*z^(2*p)) := by
        gcongr
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
      _ = I0*(p*(I0+1)^p+1)*z^(2*(p+1)) := by rw [show 2*(p+1) = 2*p+2 by omega,pow_add]; ring
      _ ≤ _ := h₅
  · exact (show 1+2*(H*z) ≤ (1+2*H)*z by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]; omega).trans (by simpa using h₆)

end BoxPiercing

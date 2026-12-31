module

public import BiLipschitzExtension.Charts.Velocity

@[expose] public section

noncomputable section
open Set
namespace BiLipschitzExtension

def basisVec {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

/-- The rank-two column change used in the tangential oscillation. -/
def columnUpdate {n : ℕ} (j q : Fin n) (u : E n) (χ : ℝ) (v : E n) : E n :=
  v + (χ * v j) • (u - basisVec j) +
    (χ * v q) • (-(u q) • basisVec j + (u j) • basisVec q - basisVec q)

theorem columnUpdate_coords {n : ℕ} (j q : Fin n) (hjq : j ≠ q)
    (u : E n) (χ : ℝ) (v : E n) :
    columnUpdate j q u χ v j =
        (1-χ+χ*u j)*v j - (χ*u q)*v q ∧
    columnUpdate j q u χ v q =
        (χ*u q)*v j + (1-χ+χ*u j)*v q := by
  constructor
  · simp [columnUpdate, basisVec, PiLp.single_apply, hjq]
    ring
  · simp [columnUpdate, basisVec, PiLp.single_apply, hjq.symm]
    ring

theorem columnUpdate_other {n : ℕ} (j q i : Fin n) (hij : i ≠ j) (hiq : i ≠ q)
    (u : E n) (χ : ℝ) (v : E n) :
    columnUpdate j q u χ v i = v i + χ*(v j)*(u i) := by
  simp [columnUpdate, basisVec, PiLp.single_apply, hij, hiq]

theorem columnUpdate_id {n : ℕ} (j q : Fin n) (hjq : j ≠ q) (χ : ℝ) (v : E n) :
    columnUpdate j q (basisVec j) χ v = v := by
  simp [columnUpdate, basisVec, PiLp.single_apply, hjq.symm]

theorem columnUpdate_kernel {n : ℕ} (j q : Fin n) (hjq : j ≠ q)
    (u : E n) {χ : ℝ} (hχ : χ ∈ Icc (0:ℝ) 1) (hu : u q = 0 → 0 < u j)
    (v : E n) (hv : columnUpdate j q u χ v = 0) : v = 0 := by
  let a := 1-χ+χ*u j
  let b := χ*u q
  have hab : 0 < a^2+b^2 := by
    by_contra! h
    have hz : a = 0 ∧ b = 0 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    rcases mul_eq_zero.mp hz.2 with hh | hh
    · simp [a, hh] at hz
    · have hapos : 0 < a := by
        dsimp [a]
        rcases eq_or_lt_of_le hχ.1 with h0 | h0
        · simp [← h0]
        · linarith [mul_pos h0 (hu hh), hχ.2]
      exact hapos.ne' hz.1
  have ⟨hx,hy⟩ := columnUpdate_coords j q hjq u χ v
  rw [hv] at hx hy
  simp only [PiLp.zero_apply] at hx hy
  change 0 = a*v j - b*v q at hx
  change 0 = b*v j + a*v q at hy
  have hx' : (a^2+b^2)*v j = 0 := by linear_combination -a*hx - b*hy
  have hy' : (a^2+b^2)*v q = 0 := by linear_combination b*hx - a*hy
  have hj : v j = 0 := (mul_eq_zero.mp hx').resolve_left hab.ne'
  have hq : v q = 0 := (mul_eq_zero.mp hy').resolve_left hab.ne'
  ext i
  by_cases hij : i = j
  · simpa [hij] using hj
  by_cases hiq : i = q
  · simpa [hiq] using hq
  · have h := columnUpdate_other j q i hij hiq u χ v
    simpa [hv,hj] using h.symm

theorem columnUpdate_smul {n : ℕ} (j q : Fin n)
    (u : E n) (χ t : ℝ) (v : E n) :
    columnUpdate j q u χ (t • v) = t • columnUpdate j q u χ v := by
  simp only [columnUpdate, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
  rw [mul_left_comm χ t, mul_left_comm χ t]

/-- Uniform lower singular value of the column change over compact parameters. -/
theorem columnUpdate_uniform {n : ℕ} (j q : Fin n) (hjq : j ≠ q)
    (S : Set (E n)) (hS : IsCompact S) (hslit : ∀ u ∈ S, u q = 0 → 0 < u j) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ u ∈ S, ∀ χ ∈ Icc (0:ℝ) 1,
      ∀ v, μ * ‖v‖ ≤ ‖columnUpdate j q u χ v‖ := by
  let P := S ×ˢ (Icc (0:ℝ) 1 ×ˢ Metric.sphere (0 : E n) 1)
  have hP : IsCompact P := hS.prod (isCompact_Icc.prod (isCompact_sphere _ _))
  let f := fun p : E n × ℝ × E n => ‖columnUpdate j q p.1 p.2.1 p.2.2‖
  have hf : Continuous f := by
    have hj : Continuous (fun v : E n => v j) := (EuclideanSpace.proj (𝕜:=ℝ) j).continuous
    have hq : Continuous (fun v : E n => v q) := (EuclideanSpace.proj (𝕜:=ℝ) q).continuous
    unfold f columnUpdate
    fun_prop
  by_cases hne : P.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hP.exists_isMinOn hne hf.continuousOn
    have hu : ∀ p ∈ P, 0 < f p := by
      intro z hz
      apply norm_pos_iff.mpr
      intro he
      have h := columnUpdate_kernel j q hjq z.1 hz.2.1 (hslit z.1 hz.1) z.2.2 he
      have hz' : ‖z.2.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz.2.2
      simp [h] at hz'
    refine ⟨f p, hu p hp, ?_⟩
    intro u hU χ hχ v
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmem : (u,χ,‖v‖⁻¹ • v) ∈ P := by
      refine ⟨hU,hχ,?_⟩
      simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_nonneg (inv_nonneg.mpr hn.le), hn.ne']
    have h := hmin hmem
    change f p ≤ ‖columnUpdate j q u χ (‖v‖⁻¹ • v)‖ at h
    rw [columnUpdate_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_eq_div] at h
    exact (le_div_iff₀ hn).mp h
  · refine ⟨1,zero_lt_one,?_⟩
    intro u hu χ hχ v
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmem : (u,χ,‖v‖⁻¹ • v) ∈ P := by
      refine ⟨hu,hχ,?_⟩
      simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_nonneg (inv_nonneg.mpr hn.le), hn.ne']
    exact (hne ⟨_,hmem⟩).elim

end BiLipschitzExtension
end

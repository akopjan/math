module

public import FlatDurer.AllAxes.Protected

public section

/-!
# AllAxes: Gram and angle estimates for the cells near an axis

All estimates are exact algebra on the stereographic coordinates.  With `M = 1 + X² + Y²` the
centre factor and `σ² = 2h²/M²`, the legs `a = σ(P) − (1−δ)σ(m)` of a cell are a similarity up to
`64h`, and the axis `σ(ξ)` with `ξ` near the centre is almost orthogonal to them.
-/

namespace FlatDurer
namespace AllAxes

theorem prot_norm_sig_sq (x y : ℝ) : inner ℝ (sig x y) (sig x y) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sig]; norm_num

theorem prot_inner_sig_sig (p₁ p₂ q₁ q₂ : ℝ) :
    inner ℝ (sig p₁ p₂) (sig q₁ q₂) =
      1 - 2 * ((p₁ - q₁) ^ 2 + (p₂ - q₂) ^ 2) / ((1 + p₁ ^ 2 + p₂ ^ 2) * (1 + q₁ ^ 2 + q₂ ^ 2)) := by
  have h := chord_sq p₁ p₂ q₁ q₂
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    prot_norm_sig_sq, prot_norm_sig_sq] at h
  have hc := real_inner_comm (sig p₁ p₂) (sig q₁ q₂)
  have h4 : 4 * ((p₁ - q₁) ^ 2 + (p₂ - q₂) ^ 2) / ((1 + p₁ ^ 2 + p₂ ^ 2) * (1 + q₁ ^ 2 + q₂ ^ 2)) =
      2 * (2 * ((p₁ - q₁) ^ 2 + (p₂ - q₂) ^ 2) / ((1 + p₁ ^ 2 + p₂ ^ 2) * (1 + q₁ ^ 2 + q₂ ^ 2))) := by
    ring
  linarith

theorem prot_inner_legs (P₁ P₂ Q₁ Q₂ X Y l : ℝ) :
    inner ℝ (sig P₁ P₂ - l • sig X Y) (sig Q₁ Q₂ - l • sig X Y) =
      inner ℝ (sig P₁ P₂) (sig Q₁ Q₂) -
        l * (inner ℝ (sig P₁ P₂) (sig X Y) + inner ℝ (sig Q₁ Q₂) (sig X Y)) + l ^ 2 := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    prot_norm_sig_sq, real_inner_comm (sig X Y)]
  ring

/-- Standing assumptions on the parameters. -/
structure prot_Small (h δ : ℝ) : Prop where
  hpos : 0 < h
  hle : h ≤ 1 / 2 ^ 20
  hδ : δ = h ^ 3

/-- The diagonal Gram entry, exactly. -/
theorem prot_leg_diag_id (h δ X Y e₁ e₂ : ℝ) (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1) :
    inner ℝ (sig (X + h * e₁ / 2) (Y + h * e₂ / 2) - (1 - δ) • sig X Y)
        (sig (X + h * e₁ / 2) (Y + h * e₂ / 2) - (1 - δ) • sig X Y) -
      2 * h ^ 2 / (1 + X ^ 2 + Y ^ 2) ^ 2 =
    δ ^ 2 + 2 * h ^ 2 * ((1 - δ) * (1 + X ^ 2 + Y ^ 2) -
        (1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2)) /
      ((1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2) * (1 + X ^ 2 + Y ^ 2) ^ 2) := by
  have hd : (X + h * e₁ / 2 - X) ^ 2 + (Y + h * e₂ / 2 - Y) ^ 2 = h ^ 2 / 2 := by
    linear_combination (h ^ 2 / 4) * he₁ + (h ^ 2 / 4) * he₂
  have hd0 : (X + h * e₁ / 2 - (X + h * e₁ / 2)) ^ 2 + (Y + h * e₂ / 2 - (Y + h * e₂ / 2)) ^ 2
      = 0 := by ring
  rw [prot_inner_legs, prot_inner_sig_sig, prot_inner_sig_sig, hd, hd0]
  have hApos : 0 < 1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2 := by positivity
  have hMpos : 0 < 1 + X ^ 2 + Y ^ 2 := by positivity
  generalize 1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2 = A at *
  generalize 1 + X ^ 2 + Y ^ 2 = M at *
  field_simp
  ring

theorem prot_small_facts {h δ : ℝ} (hs : prot_Small h δ) : 0 ≤ δ ∧ δ ≤ h ∧ h ≤ 1 / 2 ∧ h ^ 3 ≤ 2 / 81 := by
  obtain ⟨hpos, hle, hδ⟩ := hs
  have hh2 : h ≤ 1 / 2 := by linarith [show (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 by norm_num]
  have hsq : h ^ 2 ≤ 1 := by nlinarith
  refine ⟨by rw [hδ]; positivity, by rw [hδ]; nlinarith, hh2, ?_⟩
  have : h ^ 3 ≤ h := by nlinarith
  linarith [show (1 : ℝ) / 2 ^ 20 ≤ 2 / 81 by norm_num]

/-- Abstract form of the diagonal estimate. -/
theorem prot_leg_diag_core {h δ A M : ℝ} (hs : prot_Small h δ) (hM1 : 1 ≤ M) (hM9 : M ≤ 9) (hA1 : 1 ≤ A)
    (hAM : |A - M| ≤ 5 * h) :
    |δ ^ 2 + 2 * h ^ 2 * ((1 - δ) * M - A) / (A * M ^ 2)| ≤ 64 * h * (2 * h ^ 2 / M ^ 2) := by
  obtain ⟨hδ0, hδh, hh2, hh3⟩ := prot_small_facts hs
  have hpos := hs.hpos
  have hMpos : 0 < M := by linarith
  have hApos : 0 < A := by linarith
  have hσpos : 0 < 2 * h ^ 2 / M ^ 2 := by positivity
  have hσ : 2 * h ^ 2 / 81 ≤ 2 * h ^ 2 / M ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hnum : |(1 - δ) * M - A| ≤ 5 * h + 9 * δ := by
    have e : (1 - δ) * M - A = -(A - M) - δ * M := by ring
    have hδM : 0 ≤ δ * M := mul_nonneg hδ0 hMpos.le
    have : δ * M ≤ 9 * δ := by nlinarith
    rw [e]
    calc |-(A - M) - δ * M| ≤ |-(A - M)| + |δ * M| := abs_sub _ _
      _ = |A - M| + δ * M := by rw [abs_neg, abs_of_nonneg hδM]
      _ ≤ 5 * h + 9 * δ := by linarith
  have hterm : |2 * h ^ 2 * ((1 - δ) * M - A) / (A * M ^ 2)| ≤
      (2 * h ^ 2 / M ^ 2) * (5 * h + 9 * δ) := by
    have hd : 0 < A * M ^ 2 := by positivity
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * h ^ 2 by positivity), abs_of_pos hd,
      div_le_iff₀ hd]
    have e : 2 * h ^ 2 / M ^ 2 * (5 * h + 9 * δ) * (A * M ^ 2) =
        2 * h ^ 2 * (5 * h + 9 * δ) * A := by field_simp
    rw [e]
    have h2 : 0 ≤ 2 * h ^ 2 := by positivity
    have h3 : 0 ≤ 2 * h ^ 2 * (5 * h + 9 * δ) := by positivity
    calc 2 * h ^ 2 * |(1 - δ) * M - A| ≤ 2 * h ^ 2 * (5 * h + 9 * δ) :=
          mul_le_mul_of_nonneg_left hnum h2
      _ ≤ 2 * h ^ 2 * (5 * h + 9 * δ) * A := le_mul_of_one_le_right h3 hA1
  have hδ2 : δ ^ 2 ≤ h * (2 * h ^ 2 / M ^ 2) := by
    have e : δ ^ 2 = h * h ^ 2 * h ^ 3 := by rw [hs.hδ]; ring
    rw [e]
    calc h * h ^ 2 * h ^ 3 ≤ h * h ^ 2 * (2 / 81) := by gcongr
      _ = h * (2 * h ^ 2 / 81) := by ring
      _ ≤ h * (2 * h ^ 2 / M ^ 2) := by gcongr
  calc |δ ^ 2 + 2 * h ^ 2 * ((1 - δ) * M - A) / (A * M ^ 2)|
      ≤ |δ ^ 2| + |2 * h ^ 2 * ((1 - δ) * M - A) / (A * M ^ 2)| := abs_add_le _ _
    _ ≤ h * (2 * h ^ 2 / M ^ 2) + (2 * h ^ 2 / M ^ 2) * (5 * h + 9 * δ) := by
        rw [abs_of_nonneg (sq_nonneg δ)]; exact add_le_add hδ2 hterm
    _ ≤ 64 * h * (2 * h ^ 2 / M ^ 2) := by nlinarith

theorem prot_abs_e_eq_one {e : ℝ} (he : e ^ 2 = 1) : |e| = 1 := by
  have := sq_abs e
  rw [he] at this
  nlinarith [abs_nonneg e, sq_nonneg (|e| - 1)]

theorem prot_sq_le_four {X : ℝ} (hX : |X| ≤ 2) : X ^ 2 ≤ 4 := by
  have := sq_abs X
  nlinarith [abs_nonneg X]

/-- `|A − M| ≤ 5h` for a corner at offset `h e / 2`. -/
theorem prot_corner_AM {h X Y e₁ e₂ : ℝ} (hpos : 0 < h) (hh : h ≤ 1 / 2) (hX : |X| ≤ 2) (hY : |Y| ≤ 2)
    (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1) :
    |(1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2) - (1 + X ^ 2 + Y ^ 2)| ≤ 5 * h := by
  have hAM : (1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2) - (1 + X ^ 2 + Y ^ 2) =
      h * (X * e₁ + Y * e₂) + h ^ 2 / 2 := by
    linear_combination (h ^ 2 / 4) * he₁ + (h ^ 2 / 4) * he₂
  have hXe : |X * e₁ + Y * e₂| ≤ 4 := by
    calc |X * e₁ + Y * e₂| ≤ |X * e₁| + |Y * e₂| := abs_add_le _ _
      _ = |X| + |Y| := by rw [abs_mul, abs_mul, prot_abs_e_eq_one he₁, prot_abs_e_eq_one he₂, mul_one, mul_one]
      _ ≤ 4 := by linarith
  rw [hAM]
  calc |h * (X * e₁ + Y * e₂) + h ^ 2 / 2| ≤ |h * (X * e₁ + Y * e₂)| + |h ^ 2 / 2| :=
        abs_add_le _ _
    _ = h * |X * e₁ + Y * e₂| + h ^ 2 / 2 := by
        rw [abs_mul, abs_of_pos hpos, abs_of_nonneg (show (0 : ℝ) ≤ h ^ 2 / 2 by positivity)]
    _ ≤ h * 4 + h ^ 2 / 2 := by gcongr
    _ ≤ 5 * h := by nlinarith

/-- Diagonal Gram entry. -/
theorem prot_leg_diag {h δ X Y e₁ e₂ : ℝ} (hs : prot_Small h δ) (hX : |X| ≤ 2) (hY : |Y| ≤ 2)
    (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1) :
    |inner ℝ (sig (X + h * e₁ / 2) (Y + h * e₂ / 2) - (1 - δ) • sig X Y)
        (sig (X + h * e₁ / 2) (Y + h * e₂ / 2) - (1 - δ) • sig X Y) -
      2 * h ^ 2 / (1 + X ^ 2 + Y ^ 2) ^ 2| ≤
      64 * h * (2 * h ^ 2 / (1 + X ^ 2 + Y ^ 2) ^ 2) := by
  rw [prot_leg_diag_id h δ X Y e₁ e₂ he₁ he₂]
  obtain ⟨_, _, hh2, _⟩ := prot_small_facts hs
  apply prot_leg_diag_core hs
  · have := sq_nonneg X; have := sq_nonneg Y; linarith
  · have := prot_sq_le_four hX; have := prot_sq_le_four hY; linarith
  · have := sq_nonneg (X + h * e₁ / 2); have := sq_nonneg (Y + h * e₂ / 2); linarith
  · exact prot_corner_AM hs.hpos hh2 hX hY he₁ he₂

/-- The off-diagonal Gram entry for two adjacent corners, exactly. -/
theorem prot_leg_off_id (h δ X Y e₁ e₂ f₁ f₂ : ℝ) (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1)
    (hf₁ : f₁ ^ 2 = 1) (hf₂ : f₂ ^ 2 = 1) (hadj : (e₁ - f₁) ^ 2 + (e₂ - f₂) ^ 2 = 4) :
    inner ℝ (sig (X + h * e₁ / 2) (Y + h * e₂ / 2) - (1 - δ) • sig X Y)
        (sig (X + h * f₁ / 2) (Y + h * f₂ / 2) - (1 - δ) • sig X Y) =
    δ ^ 2 - δ * h ^ 2 * ((1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2) +
        (1 + (X + h * f₁ / 2) ^ 2 + (Y + h * f₂ / 2) ^ 2)) /
      ((1 + X ^ 2 + Y ^ 2) * (1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2) *
        (1 + (X + h * f₁ / 2) ^ 2 + (Y + h * f₂ / 2) ^ 2)) +
    h ^ 2 * ((1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2) +
        (1 + (X + h * f₁ / 2) ^ 2 + (Y + h * f₂ / 2) ^ 2) - 2 * (1 + X ^ 2 + Y ^ 2)) /
      ((1 + X ^ 2 + Y ^ 2) * (1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2) *
        (1 + (X + h * f₁ / 2) ^ 2 + (Y + h * f₂ / 2) ^ 2)) := by
  have hd1 : (X + h * e₁ / 2 - X) ^ 2 + (Y + h * e₂ / 2 - Y) ^ 2 = h ^ 2 / 2 := by
    linear_combination (h ^ 2 / 4) * he₁ + (h ^ 2 / 4) * he₂
  have hd2 : (X + h * f₁ / 2 - X) ^ 2 + (Y + h * f₂ / 2 - Y) ^ 2 = h ^ 2 / 2 := by
    linear_combination (h ^ 2 / 4) * hf₁ + (h ^ 2 / 4) * hf₂
  have hd12 : (X + h * e₁ / 2 - (X + h * f₁ / 2)) ^ 2 + (Y + h * e₂ / 2 - (Y + h * f₂ / 2)) ^ 2
      = h ^ 2 := by
    linear_combination (h ^ 2 / 4) * hadj
  rw [prot_inner_legs, prot_inner_sig_sig, prot_inner_sig_sig, prot_inner_sig_sig, hd1, hd2, hd12]
  have hP : 0 < 1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2 := by positivity
  have hQ : 0 < 1 + (X + h * f₁ / 2) ^ 2 + (Y + h * f₂ / 2) ^ 2 := by positivity
  have hM : 0 < 1 + X ^ 2 + Y ^ 2 := by positivity
  generalize 1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2 = A at *
  generalize 1 + (X + h * f₁ / 2) ^ 2 + (Y + h * f₂ / 2) ^ 2 = B at *
  generalize 1 + X ^ 2 + Y ^ 2 = M at *
  field_simp
  ring

/-- Abstract form of the off-diagonal estimate. -/
theorem prot_leg_off_core {h δ A B M : ℝ} (hs : prot_Small h δ) (hM1 : 1 ≤ M) (hM9 : M ≤ 9) (hA1 : 1 ≤ A)
    (hB1 : 1 ≤ B) (hABM : |A + B - 2 * M| ≤ 5 * h) :
    |δ ^ 2 - δ * h ^ 2 * (A + B) / (M * A * B) + h ^ 2 * (A + B - 2 * M) / (M * A * B)| ≤
      64 * h * (2 * h ^ 2 / M ^ 2) := by
  obtain ⟨hδ0, hδh, hh2, hh3⟩ := prot_small_facts hs
  have hpos := hs.hpos
  have hMpos : 0 < M := by linarith
  have hD : 0 < M * A * B := by positivity
  have hAB : (A + B) / (A * B) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hkey : h ^ 2 / M ≤ 9 / 2 * (2 * h ^ 2 / M ^ 2) := by
    rw [div_le_iff₀ hMpos]
    have : 9 / 2 * (2 * h ^ 2 / M ^ 2) * M = 9 * h ^ 2 / M := by field_simp
    rw [this, le_div_iff₀ hMpos]
    nlinarith [sq_nonneg h]
  have hT2 : |δ * h ^ 2 * (A + B) / (M * A * B)| ≤ 2 * δ * (h ^ 2 / M) := by
    rw [abs_of_nonneg (by positivity)]
    have e : δ * h ^ 2 * (A + B) / (M * A * B) = δ * (h ^ 2 / M) * ((A + B) / (A * B)) := by
      field_simp
    rw [e]
    have : 0 ≤ δ * (h ^ 2 / M) := by positivity
    nlinarith
  have hT3 : |h ^ 2 * (A + B - 2 * M) / (M * A * B)| ≤ 5 * h * (h ^ 2 / M) := by
    have e : h ^ 2 * (A + B - 2 * M) / (M * A * B) = (h ^ 2 / M) * ((A + B - 2 * M) / (A * B)) := by
      field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2 / M), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < A * B)]
    have h1 : |A + B - 2 * M| / (A * B) ≤ 5 * h := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ A * B := by nlinarith
      have : 0 ≤ 5 * h := by linarith
      nlinarith
    have : 0 ≤ h ^ 2 / M := by positivity
    nlinarith
  have hδ2 : δ ^ 2 ≤ h * (2 * h ^ 2 / M ^ 2) := by
    have e : δ ^ 2 = h * h ^ 2 * h ^ 3 := by rw [hs.hδ]; ring
    rw [e]
    have hσ : 2 * h ^ 2 / 81 ≤ 2 * h ^ 2 / M ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
    calc h * h ^ 2 * h ^ 3 ≤ h * h ^ 2 * (2 / 81) := by gcongr
      _ = h * (2 * h ^ 2 / 81) := by ring
      _ ≤ h * (2 * h ^ 2 / M ^ 2) := by gcongr
  have hσpos : 0 < 2 * h ^ 2 / M ^ 2 := by positivity
  calc |δ ^ 2 - δ * h ^ 2 * (A + B) / (M * A * B) + h ^ 2 * (A + B - 2 * M) / (M * A * B)|
      ≤ |δ ^ 2| + |δ * h ^ 2 * (A + B) / (M * A * B)| + |h ^ 2 * (A + B - 2 * M) / (M * A * B)| := by
        have := abs_add_le (δ ^ 2 - δ * h ^ 2 * (A + B) / (M * A * B))
          (h ^ 2 * (A + B - 2 * M) / (M * A * B))
        have := abs_sub (δ ^ 2) (δ * h ^ 2 * (A + B) / (M * A * B))
        linarith
    _ ≤ h * (2 * h ^ 2 / M ^ 2) + 2 * δ * (h ^ 2 / M) + 5 * h * (h ^ 2 / M) := by
        rw [abs_of_nonneg (sq_nonneg δ)]; linarith
    _ ≤ 64 * h * (2 * h ^ 2 / M ^ 2) := by
        have : 0 ≤ h ^ 2 / M := by positivity
        nlinarith

/-- Off-diagonal Gram entry for adjacent corners. -/
theorem prot_leg_off {h δ X Y e₁ e₂ f₁ f₂ : ℝ} (hs : prot_Small h δ) (hX : |X| ≤ 2) (hY : |Y| ≤ 2)
    (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1) (hf₁ : f₁ ^ 2 = 1) (hf₂ : f₂ ^ 2 = 1)
    (hadj : (e₁ - f₁) ^ 2 + (e₂ - f₂) ^ 2 = 4) (hsum : |X * (e₁ + f₁) + Y * (e₂ + f₂)| ≤ 4) :
    |inner ℝ (sig (X + h * e₁ / 2) (Y + h * e₂ / 2) - (1 - δ) • sig X Y)
        (sig (X + h * f₁ / 2) (Y + h * f₂ / 2) - (1 - δ) • sig X Y)| ≤
      64 * h * (2 * h ^ 2 / (1 + X ^ 2 + Y ^ 2) ^ 2) := by
  rw [prot_leg_off_id h δ X Y e₁ e₂ f₁ f₂ he₁ he₂ hf₁ hf₂ hadj]
  obtain ⟨_, _, hh2, _⟩ := prot_small_facts hs
  have hpos := hs.hpos
  apply prot_leg_off_core hs
  · have := sq_nonneg X; have := sq_nonneg Y; linarith
  · have := prot_sq_le_four hX; have := prot_sq_le_four hY; linarith
  · have := sq_nonneg (X + h * e₁ / 2); have := sq_nonneg (Y + h * e₂ / 2); linarith
  · have := sq_nonneg (X + h * f₁ / 2); have := sq_nonneg (Y + h * f₂ / 2); linarith
  · have e : (1 + (X + h * e₁ / 2) ^ 2 + (Y + h * e₂ / 2) ^ 2) +
        (1 + (X + h * f₁ / 2) ^ 2 + (Y + h * f₂ / 2) ^ 2) - 2 * (1 + X ^ 2 + Y ^ 2) =
        h * (X * (e₁ + f₁) + Y * (e₂ + f₂)) + h ^ 2 := by
      linear_combination (h ^ 2 / 4) * he₁ + (h ^ 2 / 4) * he₂ + (h ^ 2 / 4) * hf₁ +
        (h ^ 2 / 4) * hf₂
    rw [e]
    calc |h * (X * (e₁ + f₁) + Y * (e₂ + f₂)) + h ^ 2|
        ≤ |h * (X * (e₁ + f₁) + Y * (e₂ + f₂))| + |h ^ 2| := abs_add_le _ _
      _ = h * |X * (e₁ + f₁) + Y * (e₂ + f₂)| + h ^ 2 := by
          rw [abs_mul, abs_of_pos hpos, abs_of_nonneg (sq_nonneg h)]
      _ ≤ h * 4 + h ^ 2 := by gcongr
      _ ≤ 5 * h := by nlinarith

/-- The axis `σ(ξ)` is almost orthogonal to a leg when `ξ` is close to the corner and the centre. -/
theorem prot_leg_axis {h δ ξ₁ ξ₂ P₁ P₂ X Y : ℝ} (hs : prot_Small h δ) (hM9 : 1 + X ^ 2 + Y ^ 2 ≤ 9)
    (hP : (ξ₁ - P₁) ^ 2 + (ξ₂ - P₂) ^ 2 ≤ 16 * h ^ 2) (hm : (ξ₁ - X) ^ 2 + (ξ₂ - Y) ^ 2 ≤ 16 * h ^ 2) :
    inner ℝ (sig ξ₁ ξ₂) (sig P₁ P₂ - (1 - δ) • sig X Y) ^ 2 ≤
      h * (2 * h ^ 2 / (1 + X ^ 2 + Y ^ 2) ^ 2) := by
  obtain ⟨hδ0, hδh, hh2, hh3⟩ := prot_small_facts hs
  have hpos := hs.hpos
  rw [inner_sub_right, real_inner_smul_right, prot_inner_sig_sig, prot_inner_sig_sig]
  set D1 := (ξ₁ - P₁) ^ 2 + (ξ₂ - P₂) ^ 2
  set D2 := (ξ₁ - X) ^ 2 + (ξ₂ - Y) ^ 2
  have hA : 1 ≤ 1 + ξ₁ ^ 2 + ξ₂ ^ 2 := by have := sq_nonneg ξ₁; have := sq_nonneg ξ₂; linarith
  have hB : 1 ≤ 1 + P₁ ^ 2 + P₂ ^ 2 := by have := sq_nonneg P₁; have := sq_nonneg P₂; linarith
  have hM : 1 ≤ 1 + X ^ 2 + Y ^ 2 := by have := sq_nonneg X; have := sq_nonneg Y; linarith
  have hD1 : 0 ≤ D1 := by positivity
  have hD2 : 0 ≤ D2 := by positivity
  have t1 : 0 ≤ 2 * D1 / ((1 + ξ₁ ^ 2 + ξ₂ ^ 2) * (1 + P₁ ^ 2 + P₂ ^ 2)) ∧
      2 * D1 / ((1 + ξ₁ ^ 2 + ξ₂ ^ 2) * (1 + P₁ ^ 2 + P₂ ^ 2)) ≤ 2 * D1 := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ (1 + ξ₁ ^ 2 + ξ₂ ^ 2) * (1 + P₁ ^ 2 + P₂ ^ 2) := one_le_mul_of_one_le_of_one_le hA hB
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * D1)]
  have t2 : 0 ≤ 2 * D2 / ((1 + ξ₁ ^ 2 + ξ₂ ^ 2) * (1 + X ^ 2 + Y ^ 2)) ∧
      2 * D2 / ((1 + ξ₁ ^ 2 + ξ₂ ^ 2) * (1 + X ^ 2 + Y ^ 2)) ≤ 2 * D2 := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ (1 + ξ₁ ^ 2 + ξ₂ ^ 2) * (1 + X ^ 2 + Y ^ 2) := one_le_mul_of_one_le_of_one_le hA hM
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * D2)]
  set u1 := 2 * D1 / ((1 + ξ₁ ^ 2 + ξ₂ ^ 2) * (1 + P₁ ^ 2 + P₂ ^ 2))
  set u2 := 2 * D2 / ((1 + ξ₁ ^ 2 + ξ₂ ^ 2) * (1 + X ^ 2 + Y ^ 2))
  have e : 1 - u1 - (1 - δ) * (1 - u2) = δ - u1 + (1 - δ) * u2 := by ring
  rw [e]
  have hb : |δ - u1 + (1 - δ) * u2| ≤ 65 * h ^ 2 := by
    have h1 : 0 ≤ (1 - δ) * u2 ∧ (1 - δ) * u2 ≤ u2 := by
      constructor
      · exact mul_nonneg (by linarith) t2.1
      · nlinarith [t2.1]
    have : δ ≤ h ^ 2 := by rw [hs.hδ]; nlinarith
    rw [abs_le]; constructor <;> nlinarith [t1.1, t1.2, t2.2]
  have hsq : (δ - u1 + (1 - δ) * u2) ^ 2 ≤ (65 * h ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hMp : 0 < 1 + X ^ 2 + Y ^ 2 := by linarith
  calc (δ - u1 + (1 - δ) * u2) ^ 2 ≤ (65 * h ^ 2) ^ 2 := hsq
    _ ≤ h * (2 * h ^ 2 / (1 + X ^ 2 + Y ^ 2) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have hM2 : (1 + X ^ 2 + Y ^ 2) ^ 2 ≤ 81 := by nlinarith
      have : h ≤ 1 / 2 ^ 20 := hs.hle
      have h4 : 0 ≤ h ^ 4 := by positivity
      have hh5 : h * 81 * 4225 ≤ 2 := by
        have : (1 : ℝ) / 2 ^ 20 * 81 * 4225 ≤ 2 := by norm_num
        nlinarith
      have h3 : 0 ≤ h ^ 3 := by positivity
      calc (65 * h ^ 2) ^ 2 * (1 + X ^ 2 + Y ^ 2) ^ 2 = 4225 * h ^ 4 * (1 + X ^ 2 + Y ^ 2) ^ 2 := by ring
        _ ≤ 4225 * h ^ 4 * 81 := by gcongr
        _ = h ^ 3 * (h * 81 * 4225) := by ring
        _ ≤ h ^ 3 * 2 := by gcongr
        _ = h * (2 * h ^ 2) := by ring

/-! ## Cells near an axis are good cell maps after any squeeze -/

theorem prot_cross_sq (a b : E3) :
    ‖crossE a b‖ ^ 2 = inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, prot_inner_eq_coords, prot_inner_eq_coords, prot_inner_eq_coords,
    prot_inner_eq_coords]
  simp [crossE]
  ring

theorem prot_hh_small : prot_Small hh dd := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hh; positivity
  · unfold hh; rw [one_div, inv_pow, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · unfold dd; rfl

theorem prot_gg_le : 2 * gg ≤ τA := by
  unfold gg τA
  have : (1 / 2 : ℝ) ^ 70000 = (1 / 2) ^ 65536 * (1 / 2) ^ 4464 := by rw [← pow_add]
  rw [this]
  have h1 : (1 / 2 : ℝ) ^ 4464 ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ 65536 := by positivity
  generalize (1 / 2 : ℝ) ^ 4464 = B at *
  generalize (1 / 2 : ℝ) ^ 65536 = A at *
  have := mul_le_mul_of_nonneg_left h1 h2
  linarith

theorem εA_ge : 65 * hh ≤ εA := by
  unfold hh εA
  have : (1 / 2 : ℝ) ^ 90 = (1 / 2) ^ 80 * (1 / 2) ^ 10 := by rw [← pow_add]
  rw [this]
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ 80 := by positivity
  have h3 : (1 / 2 : ℝ) ^ 10 = 1 / 1024 := by norm_num
  rw [h3]
  generalize (1 / 2 : ℝ) ^ 80 = A at *
  linarith

theorem prot_goodCellMap_mono {L : E3 →ₗ[ℝ] E3} {ε ε' τ : ℝ} (h : GoodCellMap L ε τ) (hε : ε ≤ ε') :
    GoodCellMap L ε' τ := by
  obtain ⟨σ, hσ, h1, h2, h3, h4, h5⟩ := h
  have : 0 ≤ σ ^ 2 := sq_nonneg σ
  refine ⟨σ, hσ, ?_, ?_, ?_, h4, h5⟩ <;> nlinarith [mul_le_mul_of_nonneg_right hε this]

/-- A square cell with the coarse legs in stereographic form. -/
theorem prot_good_of_legs {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {X Y e₁ e₂ f₁ f₂ ξ₁ ξ₂ : ℝ} (hX : |X| ≤ 2) (hY : |Y| ≤ 2)
    (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1) (hf₁ : f₁ ^ 2 = 1) (hf₂ : f₂ ^ 2 = 1)
    (hadj : (e₁ - f₁) ^ 2 + (e₂ - f₂) ^ 2 = 4) (hsum : |X * (e₁ + f₁) + Y * (e₂ + f₂)| ≤ 4)
    (huξ : u = sig ξ₁ ξ₂)
    (hξP : (ξ₁ - (X + hh * e₁ / 2)) ^ 2 + (ξ₂ - (Y + hh * e₂ / 2)) ^ 2 ≤ 16 * hh ^ 2)
    (hξQ : (ξ₁ - (X + hh * f₁ / 2)) ^ 2 + (ξ₂ - (Y + hh * f₂ / 2)) ^ 2 ≤ 16 * hh ^ 2)
    (hξm : (ξ₁ - X) ^ 2 + (ξ₂ - Y) ^ 2 ≤ 16 * hh ^ 2) :
    GoodCellMap ((squeezeLin u s).comp (colMap
      (sig (X + hh * e₁ / 2) (Y + hh * e₂ / 2) - (1 - dd) • sig X Y)
      (sig (X + hh * f₁ / 2) (Y + hh * f₂ / 2) - (1 - dd) • sig X Y)
      (gg • crossE (sig (X + hh * e₁ / 2) (Y + hh * e₂ / 2) - (1 - dd) • sig X Y)
        (sig (X + hh * f₁ / 2) (Y + hh * f₂ / 2) - (1 - dd) • sig X Y)))) εA τA := by
  have hs := prot_hh_small
  obtain ⟨_, _, hh2, _⟩ := prot_small_facts hs
  have hpos := hs.hpos
  have hM1 : 1 ≤ 1 + X ^ 2 + Y ^ 2 := by have := sq_nonneg X; have := sq_nonneg Y; linarith
  have hM9 : 1 + X ^ 2 + Y ^ 2 ≤ 9 := by have := prot_sq_le_four hX; have := prot_sq_le_four hY; linarith
  have h11 := prot_leg_diag hs hX hY he₁ he₂
  have h22 := prot_leg_diag hs hX hY hf₁ hf₂
  have h12 := prot_leg_off hs hX hY he₁ he₂ hf₁ hf₂ hadj hsum
  have hu1 := prot_leg_axis (P₁ := X + hh * e₁ / 2) (P₂ := Y + hh * e₂ / 2) (δ := dd) hs hM9 hξP hξm
  have hu2 := prot_leg_axis (P₁ := X + hh * f₁ / 2) (P₂ := Y + hh * f₂ / 2) (δ := dd) hs hM9 hξQ hξm
  rw [← huξ] at hu1 hu2
  generalize sig (X + hh * e₁ / 2) (Y + hh * e₂ / 2) - (1 - dd) • sig X Y = a₁ at *
  generalize sig (X + hh * f₁ / 2) (Y + hh * f₂ / 2) - (1 - dd) • sig X Y = a₂ at *
  generalize 1 + X ^ 2 + Y ^ 2 = M at *
  have hMpos : 0 < M := by linarith
  obtain ⟨σ, hσpos, hσ2⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = 2 * hh ^ 2 / M ^ 2 :=
    ⟨Real.sqrt 2 * hh / M, by positivity, by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]⟩
  rw [← hσ2] at h11 h22 h12 hu1 hu2
  have hε : 64 * hh ≤ 1 / 16 := by nlinarith [hs.hle, show (1 : ℝ) / 2 ^ 20 ≤ 1 / 1024 by norm_num]
  have hσ4 : 0 < σ ^ 2 := by positivity
  have hc2 := prot_cross_sq a₁ a₂
  have h11' := h11; have h22' := h22; have h12' := h12
  rw [abs_le] at h11 h22 h12
  have hcross_pos : 0 < ‖crossE a₁ a₂‖ ^ 2 := by
    rw [hc2]
    have l1 : (1 - 64 * hh) * σ ^ 2 ≤ inner ℝ a₁ a₁ := by linarith
    have l2 : (1 - 64 * hh) * σ ^ 2 ≤ inner ℝ a₂ a₂ := by linarith
    have hp : 0 < (1 - 64 * hh) * σ ^ 2 := mul_pos (by linarith) hσ4
    have q1 : ((1 - 64 * hh) * σ ^ 2) ^ 2 ≤ inner ℝ a₁ a₁ * inner ℝ a₂ a₂ := by
      rw [sq]; exact mul_le_mul l1 l2 hp.le (by linarith)
    have q2 : inner ℝ a₁ a₂ ^ 2 ≤ (64 * hh * σ ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h12' 2
    have key : ((1 - 64 * hh) * σ ^ 2) ^ 2 - (64 * hh * σ ^ 2) ^ 2 = σ ^ 2 * σ ^ 2 * (1 - 128 * hh) := by
      ring
    have kp : 0 < σ ^ 2 * σ ^ 2 * (1 - 128 * hh) := mul_pos (mul_pos hσ4 hσ4) (by linarith)
    linarith
  have hcross_ne : crossE a₁ a₂ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcross_pos; norm_num at hcross_pos
  have hcross_le : ‖crossE a₁ a₂‖ ≤ 2 * σ ^ 2 := by
    have hsq : ‖crossE a₁ a₂‖ ^ 2 ≤ (2 * σ ^ 2) ^ 2 := by
      rw [hc2]
      have hb : 64 * hh * σ ^ 2 ≤ σ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (show 64 * hh ≤ 1 by linarith) hσ4.le
        linarith
      have u1 : inner ℝ a₁ a₁ ≤ 2 * σ ^ 2 := by linarith
      have u2 : inner ℝ a₂ a₂ ≤ 2 * σ ^ 2 := by linarith
      have p1 : 0 ≤ inner ℝ a₁ a₁ := real_inner_self_nonneg
      have p2 : 0 ≤ inner ℝ a₂ a₂ := real_inner_self_nonneg
      have m := mul_le_mul u1 u2 p2 (by positivity)
      have := sq_nonneg (inner ℝ a₁ a₂)
      have e : (2 * σ ^ 2) ^ 2 = 2 * σ ^ 2 * (2 * σ ^ 2) := by ring
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hσ1 : σ ≤ 1 := by
    have : σ ^ 2 ≤ 1 ^ 2 := by
      rw [hσ2, one_pow, div_le_one (by positivity)]
      have : hh ^ 2 ≤ 1 / 4 := by
        have := mul_le_mul hh2 hh2 hpos.le (by norm_num); rw [sq]; linarith
      have : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      linarith
    exact le_of_sq_le_sq this (by norm_num)
  have hτ : gg * ‖crossE a₁ a₂‖ ≤ τA * σ := by
    have hg : 0 ≤ gg := by unfold gg; positivity
    have hτA : 0 ≤ τA := by unfold τA; positivity
    calc gg * ‖crossE a₁ a₂‖ ≤ gg * (2 * σ ^ 2) := mul_le_mul_of_nonneg_left hcross_le hg
      _ = (2 * gg) * σ * σ := by ring
      _ ≤ τA * 1 * σ := by
          have := prot_gg_le
          gcongr
      _ = τA * σ := by ring
  have hgg : 0 < gg := by unfold gg; positivity
  have key := prot_goodCellMap_squeeze hu hs0 hs1 a₁ a₂ hσpos hgg
    h11' h22' h12' hu1 hu2 hcross_ne hτ
  exact prot_goodCellMap_mono key (by linarith [εA_ge])

theorem prot_near_corner {h X ξ e : ℝ} (hpos : 0 < h) (hξ : |ξ - X| ≤ 2 * h) (he : e ^ 2 = 1) :
    (ξ - (X + h * e / 2)) ^ 2 ≤ 8 * h ^ 2 := by
  have h1 : |ξ - (X + h * e / 2)| ≤ 5 / 2 * h := by
    have : ξ - (X + h * e / 2) = (ξ - X) - h * e / 2 := by ring
    rw [this]
    calc |(ξ - X) - h * e / 2| ≤ |ξ - X| + |h * e / 2| := abs_sub _ _
      _ = |ξ - X| + h / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hpos, prot_abs_e_eq_one he]; norm_num
      _ ≤ 5 / 2 * h := by linarith
  have h2 : (ξ - (X + h * e / 2)) ^ 2 ≤ (5 / 2 * h) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

theorem prot_near_centre {h X ξ : ℝ} (hξ : |ξ - X| ≤ 2 * h) : (ξ - X) ^ 2 ≤ 4 * h ^ 2 := by
  have : (ξ - X) ^ 2 ≤ (2 * h) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
  nlinarith

/-- **Cells near the axis are good after every squeeze.** -/
theorem prot_cell_good (a b : ℤ) (k : ℕ) {ξ₁ ξ₂ : ℝ} {u : E3} (hu : ‖u‖ = 1) (huξ : u = sig ξ₁ ξ₂)
    (hX : |hh * (a + 1 / 2)| ≤ 2) (hY : |hh * (b + 1 / 2)| ≤ 2)
    (hξ₁ : |ξ₁ - hh * (a + 1 / 2)| ≤ 2 * hh) (hξ₂ : |ξ₂ - hh * (b + 1 / 2)| ≤ 2 * hh)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    GoodCellMap ((squeezeLin u s).comp (cellL ((a, b), k))) εA τA := by
  have hpos : 0 < hh := prot_hh_small.hpos
  set X := hh * ((a : ℝ) + 1 / 2) with hXd
  set Y := hh * ((b : ℝ) + 1 / 2) with hYd
  have hm : (ξ₁ - X) ^ 2 + (ξ₂ - Y) ^ 2 ≤ 16 * hh ^ 2 := by
    have := prot_near_centre hξ₁; have := prot_near_centre hξ₂; have := sq_nonneg hh; linarith
  have hc : ∀ e₁ e₂ : ℝ, e₁ ^ 2 = 1 → e₂ ^ 2 = 1 →
      (ξ₁ - (X + hh * e₁ / 2)) ^ 2 + (ξ₂ - (Y + hh * e₂ / 2)) ^ 2 ≤ 16 * hh ^ 2 := by
    intro e₁ e₂ h1 h2
    have := prot_near_corner hpos hξ₁ h1; have := prot_near_corner hpos hξ₂ h2; linarith
  have hsx : |X * 2| ≤ 4 := by rw [abs_mul, abs_two]; linarith
  have hsy : |Y * 2| ≤ 4 := by rw [abs_mul, abs_two]; linarith
  have lat : ∀ (i j : ℤ) (e₁ e₂ : ℝ), (i : ℝ) = a + 1 / 2 + e₁ / 2 → (j : ℝ) = b + 1 / 2 + e₂ / 2 →
      latPt i j = sig (X + hh * e₁ / 2) (Y + hh * e₂ / 2) := by
    intro i j e₁ e₂ hi hj
    unfold latPt; rw [hi, hj, hXd, hYd]; congr 1 <;> ring
  have cen : cenPt a b = (1 - dd) • sig X Y := by unfold cenPt; rfl
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hmone : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rcases hk with hk | hk | hk | hk
  · have hk1 : (k + 1) % 4 = 1 := by omega
    have e1 : cellA1 ((a, b), k) = sig (X + hh * (-1) / 2) (Y + hh * (-1) / 2) - (1 - dd) • sig X Y := by
      simp only [cellA1, sqCorner, hk]; rw [cen, lat a b (-1) (-1) (by ring) (by ring)]
    have e2 : cellA2 ((a, b), k) = sig (X + hh * 1 / 2) (Y + hh * (-1) / 2) - (1 - dd) • sig X Y := by
      simp only [cellA2, sqCorner, hk1]; rw [cen, lat (a + 1) b 1 (-1) (by push_cast; ring) (by ring)]
    unfold cellL; rw [e1, e2]
    refine prot_good_of_legs hu hs0 hs1 hX hY hmone hmone hone hmone (by norm_num) ?_ huξ
      (hc _ _ hmone hmone) (hc _ _ hone hmone) hm
    have : X * (-1 + 1) + Y * (-1 + -1) = -(Y * 2) := by ring
    rw [this, abs_neg]; exact hsy
  · have hk1 : (k + 1) % 4 = 2 := by omega
    have e1 : cellA1 ((a, b), k) = sig (X + hh * 1 / 2) (Y + hh * (-1) / 2) - (1 - dd) • sig X Y := by
      simp only [cellA1, sqCorner, hk]; rw [cen, lat (a + 1) b 1 (-1) (by push_cast; ring) (by ring)]
    have e2 : cellA2 ((a, b), k) = sig (X + hh * 1 / 2) (Y + hh * 1 / 2) - (1 - dd) • sig X Y := by
      simp only [cellA2, sqCorner, hk1]
      rw [cen, lat (a + 1) (b + 1) 1 1 (by push_cast; ring) (by push_cast; ring)]
    unfold cellL; rw [e1, e2]
    refine prot_good_of_legs hu hs0 hs1 hX hY hone hmone hone hone (by norm_num) ?_ huξ
      (hc _ _ hone hmone) (hc _ _ hone hone) hm
    have : X * (1 + 1) + Y * (-1 + 1) = X * 2 := by ring
    rw [this]; exact hsx
  · have hk1 : (k + 1) % 4 = 3 := by omega
    have e1 : cellA1 ((a, b), k) = sig (X + hh * 1 / 2) (Y + hh * 1 / 2) - (1 - dd) • sig X Y := by
      simp only [cellA1, sqCorner, hk]
      rw [cen, lat (a + 1) (b + 1) 1 1 (by push_cast; ring) (by push_cast; ring)]
    have e2 : cellA2 ((a, b), k) = sig (X + hh * (-1) / 2) (Y + hh * 1 / 2) - (1 - dd) • sig X Y := by
      simp only [cellA2, sqCorner, hk1]; rw [cen, lat a (b + 1) (-1) 1 (by ring) (by push_cast; ring)]
    unfold cellL; rw [e1, e2]
    refine prot_good_of_legs hu hs0 hs1 hX hY hone hone hmone hone (by norm_num) ?_ huξ
      (hc _ _ hone hone) (hc _ _ hmone hone) hm
    have : X * (1 + -1) + Y * (1 + 1) = Y * 2 := by ring
    rw [this]; exact hsy
  · have hk1 : (k + 1) % 4 = 0 := by omega
    have e1 : cellA1 ((a, b), k) = sig (X + hh * (-1) / 2) (Y + hh * 1 / 2) - (1 - dd) • sig X Y := by
      simp only [cellA1, sqCorner, hk]; rw [cen, lat a (b + 1) (-1) 1 (by ring) (by push_cast; ring)]
    have e2 : cellA2 ((a, b), k) = sig (X + hh * (-1) / 2) (Y + hh * (-1) / 2) - (1 - dd) • sig X Y := by
      simp only [cellA2, sqCorner, hk1]; rw [cen, lat a b (-1) (-1) (by ring) (by ring)]
    unfold cellL; rw [e1, e2]
    refine prot_good_of_legs hu hs0 hs1 hX hY hmone hone hmone hmone (by norm_num) ?_ huξ
      (hc _ _ hmone hone) (hc _ _ hmone hmone) hm
    have : X * (-1 + -1) + Y * (1 + -1) = -(X * 2) := by ring
    rw [this, abs_neg]; exact hsx

end AllAxes
end FlatDurer

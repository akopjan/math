module

public import BiLipschitzExtension.Collar.Dilation
public import BiLipschitzExtension.Topology.BallImage

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension
namespace Filling

def rad {n : ℕ} (x : E n) : ℝ := ‖x.ofLp‖

theorem rad_nonneg {n : ℕ} (x : E n) : 0 ≤ rad x := norm_nonneg _

theorem rad_smul {n : ℕ} (a : ℝ) (x : E n) : rad (a • x) = |a| * rad x := by
  simp [rad, norm_smul, Real.norm_eq_abs]

theorem abs_coord_le_rad {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ rad x :=
  norm_le_pi_norm x.ofLp i

theorem rad_le_norm {n : ℕ} (x : E n) : rad x ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (PiLp.norm_apply_le x)

theorem norm_le_rad_mul {n : ℕ} (x : E n) : ‖x‖ ≤ (n+1)*rad x := by
  rw [← sq_le_sq₀ (norm_nonneg x) (mul_nonneg (by positivity) (rad_nonneg x)),
    EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ i : Fin n, rad x ^ 2 := Finset.sum_le_sum fun i _ => sq_le_sq.mpr (by
      rw [abs_of_nonneg (rad_nonneg x)]
      exact abs_coord_le_rad x i)
    _ = n * rad x ^ 2 := by simp
    _ ≤ ((n+1:ℝ)*rad x)^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n]

theorem rad_sub_le {n : ℕ} (x y : E n) : |rad x-rad y| ≤ dist x y := by
  rw [dist_eq_norm]
  exact (abs_norm_sub_norm_le _ _).trans (rad_le_norm (x-y))

theorem rad_pos {n : ℕ} {x : E n} (hx : x ≠ 0) : 0 < rad x := by
  apply lt_of_le_of_ne (rad_nonneg x)
  intro h
  have hn := norm_le_rad_mul x
  rw [← h,mul_zero] at hn
  exact hx (norm_le_zero_iff.mp hn)

theorem rad_zero (n : ℕ) : rad (0:E n) = 0 := by simp [rad]

theorem mem_cube {n : ℕ} {x : E n} {r : ℝ} (hr : 0 < r) :
    x ∈ cube n r ↔ rad x < r :=
  by simpa only [cube, mem_setOf_eq, rad, Real.norm_eq_abs] using
    (pi_norm_lt_iff (x:=x.ofLp) hr).symm

theorem mem_shell {n : ℕ} {x : E n} {l h : ℝ} (hl : 0 ≤ l) (hh : 0 < h) :
    x ∈ shell n l h ↔ l < rad x ∧ rad x < h := by
  change (x ∈ cube n h ∧ _) ↔ _
  rw [mem_cube hh]
  have h : (∃ i, l < |x i|) ↔ l < rad x := by
    rw [← not_le, rad, pi_norm_le_iff_of_nonneg hl]
    push_neg
    rfl
  rw [h, and_comm]

theorem isOpen_shell (n : ℕ) {l h : ℝ} (hl : 0 ≤ l) (hh : 0 < h) :
    IsOpen (shell n l h) := by
  have hc : Continuous (@rad n) := (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin n)).continuous.norm
  have he : shell n l h = rad ⁻¹' Ioo l h := Set.ext fun x => mem_shell hl hh
  rw [he]
  exact isOpen_Ioo.preimage hc

theorem isCompact_rad_band (n : ℕ) (l h : ℝ) :
    IsCompact {x : E n | rad x ∈ Icc l h} := by
  have hc : Continuous (@rad n) := (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin n)).continuous.norm
  apply (isCompact_closedBall (0:E n) ((n+1)*h)).of_isClosed_subset
    (isClosed_Icc.preimage hc)
  intro x hx
  change rad x ∈ Icc l h at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad_mul x).trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))

theorem dil_dist {n : ℕ} {g : E n → E n} {s : ℝ} (hs : 0 ≤ s) (x y : E n) :
    dist (dil g s x) (dil g s y) = s*dist (g (s⁻¹ • x)) (g (s⁻¹ • y)) := by
  simp [dil,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg hs]

theorem dil_close {n : ℕ} {W : Set (E n)} {g : E n → E n} {s e : ℝ}
    (hs : 0 < s) (h : Close e W g id) (x : E n) (hx : s⁻¹ • x ∈ W) :
    dist (dil g s x) x ≤ s*e := by
  have he : s • (s⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  conv_lhs => arg 2; rw [← he]
  rw [dil,dist_smul₀,Real.norm_eq_abs,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (h _ hx) hs.le

theorem dil_pair {n : ℕ} {W : Set (E n)} {g : E n → E n} {s L : ℝ}
    (hs : 0 < s) (hg : BL L W g) {x y : E n} (hx : s⁻¹ • x ∈ W) (hy : s⁻¹ • y ∈ W) :
    Pair L (dil g s) x y := by
  have he : s*dist (s⁻¹ • x) (s⁻¹ • y) = dist x y := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← mul_assoc,
      mul_inv_cancel₀ hs.ne',one_mul]
  obtain ⟨hl,hu⟩ := hg _ hx _ hy
  have h₁ := mul_le_mul_of_nonneg_left hl hs.le
  have h₂ := mul_le_mul_of_nonneg_left hu hs.le
  rw [Pair,dil_dist hs.le]
  rw [he,mul_left_comm s] at h₁
  rw [mul_left_comm s,he] at h₂
  exact ⟨h₁,h₂⟩

theorem dil_dil {n : ℕ} (g : E n → E n) (s t : ℝ) (x : E n) :
    dil (dil g t) s x = dil g (s*t) x := by
  simp [dil,smul_smul,mul_comm]

end Filling
end BiLipschitzExtension
end

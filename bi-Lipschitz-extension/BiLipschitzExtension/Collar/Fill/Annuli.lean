module

public import BiLipschitzExtension.Collar.Fill.Collar

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension
namespace Filling

private def cell (lam r : ℝ) (j : ℕ) : Prop :=
  lam^(j+1) ≤ r ∧ (j = 0 ∨ r ≤ lam^j)

private def enlarged (lam δ r : ℝ) (j : ℕ) : Prop :=
  (lam-δ)*lam^j < r ∧ (j = 0 ∨ r < (1+δ)*lam^j)

private theorem cell_exists {lam r : ℝ} (hl : 0 < lam) (hl' : lam < 1) (hr : 0 < r) :
    ∃ j, cell lam r j := by
  by_cases h : r ≤ 1
  · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one hr h hl hl'
    exact ⟨j, hj.le, Or.inr hj'⟩
  · exact ⟨0, by simpa using hl'.le.trans (le_of_not_ge h), Or.inl rfl⟩

private theorem cell_enlarged {lam δ r : ℝ} {j : ℕ} (hl : 0 < lam) (hd : 0 < δ)
    (hj : cell lam r j) : enlarged lam δ r j := by
  have hp := pow_pos hl j
  refine ⟨?_, hj.2.imp_right fun h => h.trans_lt ?_⟩
  · apply lt_of_lt_of_le _ hj.1
    rw [pow_succ, mul_comm (lam^j)]
    exact mul_lt_mul_of_pos_right (by linarith) hp
  · simpa using mul_lt_mul_of_pos_right (show 1 < 1+δ by linarith) hp

private theorem enlarged_scaled {n : ℕ} {b lam δ : ℝ}
    (hl : 0 < lam) (h₁ : 1-b ≤ lam-δ) (h₂ : 1+δ ≤ 1+b)
    (hb₁ : 0 < 1-b) (hb₂ : 0 < 1+b)
    {x : E n} {j : ℕ} (horig : rad x < 1+b) (hx : enlarged lam δ (rad x) j) :
    (lam^j)⁻¹ • x ∈ shell n (1-b) (1+b) := by
  have hp := pow_pos hl j
  apply (mem_shell hb₁.le hb₂).mpr
  rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
  refine ⟨(lt_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_right h₁ hp.le).trans_lt hx.1), ?_⟩
  obtain rfl | h := hx.2
  · simpa using horig
  · exact (div_lt_iff₀ hp).mpr (h.trans_le (mul_le_mul_of_nonneg_right h₂ hp.le))

private theorem adjacent {lam δ r : ℝ} {j k : ℕ} (hl : 0 < lam) (hl' : lam ≤ 1)
    (hd : 0 < δ) (hsep : (1+δ)*lam^2 ≤ lam-δ)
    (hj : enlarged lam δ r j) (hk : enlarged lam δ r k) (hjk : j < k) :
    k = j+1 := by
  by_contra hn
  have hle : j+2 ≤ k := by omega
  have hpow : lam^k ≤ lam^j * lam^2 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hl.le hl' hle
  have hr := hk.2.resolve_left (by omega)
  have h₁ := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1+δ by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hsep (pow_nonneg hl.le j)
  have h₃ : (1+δ)*(lam^j*lam^2) = ((1+δ)*lam^2)*lam^j := by ring
  exact (not_lt_of_ge ((hr.le.trans h₁).trans ((le_of_eq h₃).trans h₂))) hj.1

private theorem equal_adjacent {n : ℕ} {b σ lam δ : ℝ} (hl : 0 < lam)
    (hδ : 0 < δ) (hσ : δ ≤ σ) (hsmall : δ ≤ lam*σ)
    (hσb : δ ≤ b) (hσ₁ : 0 < 1-σ) (hb : 0 < 1+b)
    (hl₁ : 0 < lam-σ) (hl₂ : 0 < lam+σ)
    (hcap : lam*δ ≤ σ)
    {G g : E n → E n} (hin : EqOn G (dil g lam) (shell n (lam-σ) (lam+σ)))
    (hout : EqOn G g (shell n (1-σ) (1+b)))
    {x : E n} {j : ℕ}
    (hj : enlarged lam δ (rad x) j) (hs : enlarged lam δ (rad x) (j+1)) :
    dil G (lam^j) x = dil G (lam^(j+1)) x := by
  have hp := pow_pos hl j
  have hn := pow_pos hl (j+1)
  have hupper := hs.2.resolve_left (by omega)
  have hI : (lam^j)⁻¹ • x ∈ shell n (lam-σ) (lam+σ) := by
    apply (mem_shell hl₁.le hl₂).mpr
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
    refine ⟨(lt_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_right (by linarith) hp.le).trans_lt hj.1),
      (div_lt_iff₀ hp).mpr (hupper.trans_le ?_)⟩
    rw [pow_succ]
    calc
      _ = ((1+δ)*lam)*lam^j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp.le
  have hO : (lam^(j+1))⁻¹ • x ∈ shell n (1-σ) (1+b) := by
    apply (mem_shell hσ₁.le hb).mpr
    rw [rad_smul, abs_of_pos (inv_pos.mpr hn), inv_mul_eq_div]
    refine ⟨(lt_div_iff₀ hn).mpr ((?_ : (1-σ)*lam^(j+1) ≤ (lam-δ)*lam^j).trans_lt hj.1),
      (div_lt_iff₀ hn).mpr (hupper.trans_le (mul_le_mul_of_nonneg_right (by linarith) hn.le))⟩
    rw [pow_succ]
    calc
      _ = ((1-σ)*lam)*lam^j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp.le
  calc
    dil G (lam^j) x = dil (dil g lam) (lam^j) x := congrArg (fun v => lam^j • v) (hin hI)
    _ = dil g (lam^(j+1)) x := by rw [dil_dil, pow_succ]
    _ = dil G (lam^(j+1)) x := congrArg (fun v => lam^(j+1) • v) (hout hO).symm

/-- Enlarged annuli use a common formula near any seam. Relative displacement controls
pairs that cannot be put in one chart, including pairs with the center. -/
theorem glueAnnuli {n : ℕ} {b σ lam M a e : ℝ}
    (hb : 0 < b) (hb' : b < 1/4) (hσ : σ = b/100) (hlam : lam = 1-25*σ)
    (hM : 0 ≤ M) (ha : 0 < a) (he : 0 ≤ e) (he' : e ≤ σ/(128*a))
    {G g : E n → E n} (hG : BL M (shell n (1-b) (1+b)) G)
    (hGc : Close (a*e) (shell n (1-b) (1+b)) G id)
    (hout : EqOn G g (shell n (1-σ) (1+b)))
    (hin : EqOn G (dil g lam) (shell n (lam-σ) (lam+σ))) :
    ∃ H : E n → E n, BL (max M 2) (cube n (1+b)) H ∧
      Close ((4*a)*e) (cube n (1+b)) H id ∧ EqOn H g (shell n (1-σ) (1+b)) := by
  classical
  let δ := σ/4
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < 1-σ := by linarith
  have hhalf : 1/2 < lam := by linarith
  have hl : 0 < lam := by linarith
  have hl' : lam < 1 := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδσ : δ ≤ σ := by dsimp [δ]; linarith
  have hδlam : δ ≤ lam*σ := by dsimp [δ]; nlinarith [mul_pos hσ0 (sub_pos.mpr hhalf)]
  have hδb : δ ≤ b := by dsimp [δ]; linarith
  have hla : 0 < lam-σ := by linarith
  have hlb : 0 < lam+σ := by linarith
  have hcap : lam*δ ≤ σ := by nlinarith [mul_nonneg (sub_nonneg.mpr hl'.le) hδ.le]
  have hsep : (1+δ)*lam^2 ≤ lam-δ := by
    have hp : lam^2 ≤ 1 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_left hp hδ.le
    have h₂ : σ/2 ≤ σ*lam := by nlinarith [mul_pos hσ0 (sub_pos.mpr hhalf)]
    have h₃ : lam-lam^2 = 25*σ*lam := by nlinarith [congrArg (fun r : ℝ => r*lam) hlam]
    dsimp [δ] at *
    nlinarith
  have hb₁ : 0 < 1-b := by linarith
  have hb₂ : 0 < 1+b := by linarith
  have hpick (x : E n) (hx : x ≠ 0) : ∃ j, cell lam (rad x) j :=
    cell_exists hl hl' (rad_pos hx)
  let index (x : E n) : ℕ := if hx : x = 0 then 0 else (hpick x hx).choose
  have hi {x : E n} (hx : x ≠ 0) : cell lam (rad x) (index x) := by
    simpa [index, hx] using (hpick x hx).choose_spec
  let H (x : E n) := if x = 0 then 0 else dil G (lam^(index x)) x
  have hformula {x : E n} {j : ℕ} (hx : x ≠ 0) (hj : enlarged lam δ (rad x) j) :
      H x = dil G (lam^j) x := by
    simp only [H, ite_eq_right hx]
    have hk : enlarged lam δ (rad x) (index x) := cell_enlarged hl hδ (hi hx)
    rcases lt_trichotomy j (index x) with h | rfl | h
    · rw [adjacent hl hl'.le hδ hsep hj hk h]
      exact (equal_adjacent hl hδ hδσ hδlam hδb hσ1 hb₂ hla hlb hcap hin hout hj
        (adjacent hl hl'.le hδ hsep hj hk h ▸ hk)).symm
    · rfl
    · have hji := adjacent hl hl'.le hδ hsep hk hj h
      subst j
      exact equal_adjacent hl hδ hδσ hδlam hδb hσ1 hb₂ hla hlb hcap hin hout hk hj
  have hscaled {x : E n} {j : ℕ} (hx : rad x < 1+b)
      (hj : enlarged lam δ (rad x) j) :
      (lam^j)⁻¹ • x ∈ shell n (1-b) (1+b) :=
    enlarged_scaled hl (by dsimp [δ]; linarith) (by linarith) hb₁ hb₂ hx hj
  have hdisp {x : E n} (hx : rad x < 1+b) : dist (H x) x ≤ 2*a*e*rad x := by
    by_cases hz : x = 0
    · subst x
      simp [H, rad_zero]
    have hi' := hi hz
    have hJ : enlarged lam δ (rad x) (index x) := cell_enlarged hl hδ hi'
    have hp := pow_pos hl (index x)
    have hp' : lam^(index x) ≤ 2*rad x := by
      have h := hi'.1
      rw [pow_succ] at h
      nlinarith [mul_pos hp (sub_pos.mpr hhalf)]
    rw [hformula hz hJ]
    exact (dil_close hp hGc _ (hscaled hx hJ)).trans (by
      rw [show 2*a*e*rad x = (2*rad x)*(a*e) by ring]
      exact mul_le_mul_of_nonneg_right hp' (by positivity))
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hx' := (mem_cube hb₂).mp hx
    have hy' := (mem_cube hb₂).mp hy
    have hpair : ∀ (x y : E n), rad x < 1+b → rad y < 1+b → rad y ≤ rad x →
        Pair (max M 2) H x y := by
      intro u v hu hv huv
      by_cases hnear : dist u v < (σ/16)*rad u
      · have hru : 0 < rad u := by nlinarith [dist_nonneg (x := u) (y := v), rad_nonneg u]
        have hzu : u ≠ 0 := by intro h; simp [h, rad_zero] at hru
        let j := index u
        have hc : cell lam (rad u) j := hi hzu
        have hcu : enlarged lam δ (rad u) j := cell_enlarged hl hδ hc
        have hp : 0 < lam^j := pow_pos hl _
        have huup : rad u ≤ (1+b)*lam^j := by
          obtain hzero | h := hc.2
          · simpa [hzero] using hu.le
          · exact h.trans (by simpa using mul_le_mul_of_nonneg_right (show 1 ≤ 1+b by linarith) hp.le)
        have hbnd := (abs_le.mp (rad_sub_le u v)).2
        have hcnear : dist u v < δ*lam^j := by
          have h := mul_le_mul_of_nonneg_left huup (show 0 ≤ σ/16 by positivity)
          have h' : (σ/16)*(1+b) ≤ δ := by dsimp [δ]; nlinarith [mul_pos hσ0 (show 0 < 3-b by linarith)]
          exact hnear.trans_le (h.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h' hp.le))
        have hvlo : (lam-δ)*lam^j < rad v := by
          have h := hc.1
          rw [pow_succ, mul_comm (lam^j)] at h
          linarith only [mul_sub_right_distrib lam δ (lam^j), h, hbnd, hcnear]
        have hzv : v ≠ 0 := by
          intro h
          rw [h,rad_zero] at hvlo
          have ht : 0 ≤ (lam-δ)*lam^j := mul_nonneg (by dsimp [δ]; linarith) hp.le
          exact (not_lt_of_ge ht) hvlo
        have hcv : enlarged lam δ (rad v) j := ⟨hvlo, hcu.2.imp_right (huv.trans_lt ·)⟩
        have h := dil_pair hp hG (hscaled hu hcu) (hscaled hv hcv)
        unfold Pair at h ⊢
        rw [hformula hzu hcu, hformula hzv hcv]
        exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
          h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
      · have hs := (le_div_iff₀ (by positivity : 0 < 128*a)).mp he'
        have hle : 2*a*e*rad u+2*a*e*rad v ≤ dist u v/2 := by
          have p₁ := mul_le_mul_of_nonneg_left huv (show 0 ≤ 2*a*e by positivity)
          have p₂ := mul_le_mul_of_nonneg_right (show 4*a*e ≤ σ/32 by nlinarith) (rad_nonneg u)
          linarith [le_of_not_gt hnear]
        have p₁ := dist_triangle u (H u) v
        have p₂ := dist_triangle (H u) (H v) v
        have p₃ := dist_triangle (H u) u (H v)
        have p₄ := dist_triangle u v (H v)
        rw [dist_comm u (H u)] at p₁
        rw [dist_comm v (H v)] at p₄
        have hdu := hdisp hu
        have hdv := hdisp hv
        unfold Pair
        exact ⟨(show dist u v ≤ 2*dist (H u) (H v) by linarith).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg),
          (show dist (H u) (H v) ≤ 2*dist u v by linarith [dist_nonneg (x := u) (y := v)]).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
    rcases le_total (rad y) (rad x) with h | h
    · exact hpair x y hx' hy' h
    · simpa only [Pair, dist_comm y x, dist_comm (H y) (H x)] using hpair y x hy' hx' h
  · intro x hx
    have hx' := (mem_cube hb₂).mp hx
    have h := mul_le_mul_of_nonneg_left (show rad x ≤ 2 by linarith)
      (show 0 ≤ 2*a*e by positivity)
    exact (hdisp hx').trans (by linarith)
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := (mem_shell hσ1.le hb₂).mp hx
    have hz : x ≠ 0 := by intro h; rw [h, rad_zero] at hx₁; linarith
    have hc := hi hz
    have hzero : index x = 0 := by
      by_contra h
      have hp := hc.2.resolve_left h
      have hpow : lam^(index x) ≤ lam := by
        simpa using pow_le_pow_of_le_one hl.le hl'.le (show 1 ≤ index x by omega)
      linarith
    have hF := hformula hz (cell_enlarged hl hδ hc)
    change H x = g x
    rw [hF, hzero, pow_zero]
    simpa [dil] using hout hx

end Filling
end BiLipschitzExtension
end

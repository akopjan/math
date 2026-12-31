module

public import BiLipschitzExtension.Collar.Fill.Radius

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension
namespace Filling

def cutoff {n : ℕ} (center δ : ℝ) (x : E n) : ℝ :=
  max 0 (min 1 ((4*δ-|rad x-center|)/δ))

theorem cutoff_nonneg {n : ℕ} (c δ : ℝ) (x : E n) : 0 ≤ cutoff c δ x := le_max_left _ _

theorem cutoff_le_one {n : ℕ} (c δ : ℝ) (x : E n) : cutoff c δ x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem cutoff_zero {n : ℕ} {c δ : ℝ} (hδ : 0 < δ) {x : E n}
    (hx : 4*δ ≤ |rad x-c|) : cutoff c δ x = 0 := by
  unfold cutoff
  have ht : (4*δ - |rad x-c|)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [max_eq_left ((min_le_right _ _).trans ht)]

theorem cutoff_one {n : ℕ} {c δ : ℝ} (hδ : 0 < δ) {x : E n}
    (hx : |rad x-c| ≤ 3*δ) : cutoff c δ x = 1 := by
  unfold cutoff
  have ht : 1 ≤ (4*δ - |rad x-c|)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  rw [min_eq_left ht, max_eq_right zero_le_one]

theorem cutoff_dist {n : ℕ} {c δ : ℝ} (hδ : 0 < δ) (x y : E n) :
    |cutoff c δ x-cutoff c δ y| ≤ dist x y / δ := by
  unfold cutoff
  have h₁ := abs_max_sub_max_le_max (0:ℝ) (min 1 ((4*δ-|rad x-c|)/δ)) 0
    (min 1 ((4*δ-|rad y-c|)/δ))
  simp only [sub_self,abs_zero] at h₁
  have h₂ := abs_min_sub_min_le_max (1:ℝ) ((4*δ-|rad x-c|)/δ) 1 ((4*δ-|rad y-c|)/δ)
  simp only [sub_self,abs_zero] at h₁ h₂
  refine h₁.trans (max_le (by positivity) (h₂.trans (max_le (by positivity) ?_)))
  rw [← sub_div,show 4*δ-|rad x-c|-(4*δ-|rad y-c|) = |rad y-c|-|rad x-c| by ring,
    abs_div,abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ hδ.le
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show rad y-c-(rad x-c)=rad y-rad x by ring,Real.norm_eq_abs,abs_sub_comm]
  exact rad_sub_le _ _

theorem cutoff_mul_dist {n : ℕ} {c δ : ℝ} (hδ : 0 < δ) (hcap : c+4*δ ≤ 1)
    (x y : E n) :
    dist (cutoff c δ x • x) (cutoff c δ y • y) ≤ (1+((n:ℝ)+1)/δ)*dist x y := by
  have hbound (u v : E n) (hu : rad u ≤ 1) :
      dist (cutoff c δ u • u) (cutoff c δ v • v) ≤ (1+((n:ℝ)+1)/δ)*dist u v := by
    rw [dist_eq_norm]
    have he : cutoff c δ u • u - cutoff c δ v • v =
        (cutoff c δ u-cutoff c δ v) • u + cutoff c δ v • (u-v) := by
      rw [sub_smul, smul_sub]
      abel
    rw [he]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = |cutoff c δ u-cutoff c δ v| * ‖u‖ + cutoff c δ v * dist u v := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (cutoff_nonneg _ _ _),dist_eq_norm]
      _ ≤ (dist u v/δ) * (n+1) + 1*dist u v := add_le_add
        (mul_le_mul (cutoff_dist hδ _ _)
          ((norm_le_rad_mul u).trans (by
            have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)+1 by positivity)
            rwa [mul_one] at h))
          (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (cutoff_le_one _ _ _) dist_nonneg)
      _ = _ := by ring
  by_cases hx : rad x ≤ 1
  · exact hbound x y hx
  by_cases hy : rad y ≤ 1
  · simpa only [dist_comm] using hbound y x hy
  have hx' : cutoff c δ x = 0 := cutoff_zero hδ
    ((show 4*δ ≤ rad x-c by linarith [lt_of_not_ge hx]).trans (le_abs_self _))
  have hy' : cutoff c δ y = 0 := cutoff_zero hδ
    ((show 4*δ ≤ rad y-c by linarith [lt_of_not_ge hy]).trans (le_abs_self _))
  simp [hx',hy']
  positivity

theorem cutoffDilation {n : ℕ} {c δ γ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcap : c+4*δ ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ δ/(16*((n:ℝ)+1))) :
    ∃ B : E n ≃ₜ E n, BL 2 univ B ∧
      EqOn B id {x | rad x ∈ Icc (c-4*δ) (c+4*δ)}ᶜ ∧
      ∀ x, |rad x-c| ≤ 3*δ → B x = (1+γ) • x := by
  obtain ⟨B,hB,hBx⟩ := perturb (fun x : E n => γ • (cutoff c δ x • x)) (by
    intro x y
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg hγ]
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hM : 0 ≤ 1+((n:ℝ)+1)/δ := by positivity
    have hco : γ*(1+((n:ℝ)+1)/δ) ≤ 1/2 := by
      calc
        _ ≤ (δ/(16*((n:ℝ)+1)))*(1+((n:ℝ)+1)/δ) :=
          mul_le_mul_of_nonneg_right hγ' hM
        _ = (δ+((n:ℝ)+1))/(16*((n:ℝ)+1)) := by field_simp
        _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    calc
      _ ≤ γ*((1+((n:ℝ)+1)/δ)*dist x y) := mul_le_mul_of_nonneg_left (cutoff_mul_dist hδ hcap x y) hγ
      _ ≤ _ := by rw [← mul_assoc]; simpa [div_eq_inv_mul] using
        mul_le_mul_of_nonneg_right hco (dist_nonneg (x:=x) (y:=y)))
  refine ⟨B,hB,?_,?_⟩
  · intro x hx
    rw [hBx,cutoff_zero hδ, zero_smul,smul_zero,add_zero,id_eq]
    change ¬ (c-4*δ ≤ rad x ∧ rad x ≤ c+4*δ) at hx
    by_contra! ht
    exact hx ⟨by linarith [(abs_lt.mp ht).1],by linarith [(abs_lt.mp ht).2]⟩
  · intro x hx
    rw [hBx,cutoff_one hδ hx,one_smul,add_smul,one_smul]

theorem scaling_inputs {n : ℕ} {b σ lam s : ℝ}
    (hb : 0 < b) (hb' : b < 1/4) (hσ : σ = b/100) (hlam : lam = 1-25*σ)
    (hs : lam ≤ s) (hs' : s ≤ 1) {x : E n}
    (hx : x ∈ shell n (lam-10*σ) (lam+10*σ)) :
    s⁻¹ • x ∈ shell n (1-b) (1+b) := by
  have hs0 : 0 < s := by linarith
  rw [mem_shell (by linarith) (by linarith)] at hx
  rw [mem_shell (by linarith) (by linarith),rad_smul,abs_of_pos (inv_pos.mpr hs0),inv_mul_eq_div,
    lt_div_iff₀ hs0,div_lt_iff₀ hs0]
  refine ⟨?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 1-b by linarith)
    linarith [hx.1]
  · have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+b by linarith)
    have h' : lam + 10*σ ≤ (1+b)*lam := by
      have := mul_le_mul_of_nonneg_left (show 1/2 ≤ lam by linarith) hb.le
      linarith
    exact hx.2.trans_le (h'.trans h)

theorem step_of_ballImage {n : ℕ} (hI : BallImage n) {b σ lam L e s t : ℝ}
    (hb : 0 < b) (hb' : b < 1/4) (hσ : σ = b/100) (hlam : lam = 1-25*σ)
    (hL : 1 ≤ L) (he : 0 ≤ e) (he' : e ≤ σ/(L+1))
    (hs : lam ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hstep : t/s-1 ≤ σ/(16*((n:ℝ)+1)))
    (g : E n → E n) (hg : BL L (shell n (1-b) (1+b)) g)
    (hge : Close e (shell n (1-b) (1+b)) g id) :
    ∃ T : E n ≃ₜ E n, BL (L*2*L*2) univ T ∧ Close (6*e) univ T id ∧
      EqOn T id (shell n (lam-6*σ) (lam+6*σ))ᶜ ∧
      EqOn (T ∘ dil g t) (dil g s) (shell n (lam-σ) (lam+σ)) := by
  have hσ0 : 0 < σ := by linarith
  have hlam0 : 0 < lam := by linarith
  have hs0 : 0 < s := hlam0.trans_le hs
  have ht0 : 0 < t := hs0.trans_le hst
  have heσ : e ≤ σ := he'.trans (div_le_self hσ0.le (by linarith))
  let U := shell n (lam-10*σ) (lam+10*σ)
  let K : Set (E n) := {x | rad x ∈ Icc (lam-4*σ) (lam+4*σ)}
  let C := shell n (lam-σ) (lam+σ)
  have hP (u : ℝ) (hu : lam ≤ u) (hu' : u ≤ 1) : ∀ x ∈ U, u⁻¹ • x ∈ shell n (1-b) (1+b) :=
    fun x hx => scaling_inputs hb hb' hσ hlam hu hu' hx
  have hBL : BL L U (dil g t) := fun x hx y hy =>
    dil_pair ht0 hg (hP t (hs.trans hst) ht x hx) (hP t (hs.trans hst) ht y hy)
  have hClose (u : ℝ) (hu : lam ≤ u) (hu' : u ≤ 1) (x : E n) (hx : x ∈ U) :
      dist (dil g u x) x ≤ e :=
    (dil_close (hlam0.trans_le hu) hge x (hP u hu hu' x hx)).trans
      (mul_le_of_le_one_left he hu')
  have hU : IsOpen U := isOpen_shell _ (by linarith) (by linarith)
  have hKU : K ⊆ U := by
    intro x hx
    have hh : rad x ∈ Icc (lam-4*σ) (lam+4*σ) := hx
    exact (mem_shell (by linarith) (by linarith)).mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hCU : C ⊆ U := by
    intro x hx
    have hh := (mem_shell (by linarith) (by linarith)).mp hx
    exact (mem_shell (by linarith) (by linarith)).mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hKimg : K ⊆ dil g t '' U := by
    intro x hx
    have hKx : rad x ∈ Icc (lam-4*σ) (lam+4*σ) := hx
    have hball : Metric.closedBall x (2*σ) ⊆ U := by
      intro y hy
      have hh := (abs_le.mp ((rad_sub_le y x).trans (Metric.mem_closedBall.mp hy)))
      exact (mem_shell (by linarith) (by linarith)).mpr ⟨by linarith [hKx.1,hh.1],by linarith [hKx.2,hh.2]⟩
    have hrad : e < (2*σ)/L := he'.trans_lt
      (div_lt_div_of_pos_left hσ0 (show 0 < L by linarith) (show L < L+1 by linarith) |>.trans
        (div_lt_div_of_pos_right (by linarith) (show 0 < L by linarith)))
    have hm : x ∈ Metric.ball (dil g t x) ((2*σ)/L) := by
      rw [Metric.mem_ball,dist_comm]
      exact (hClose t (hs.trans hst) ht x (hKU hx)).trans_lt hrad
    exact image_mono (Metric.ball_subset_closedBall.trans hball)
      (hI U (dil g t) L hU hL hBL x (2*σ) (by positivity) hball hm)
  have hγ : 0 ≤ t/s-1 := by rw [sub_nonneg,le_div_iff₀ hs0,one_mul]; exact hst
  obtain ⟨B,hB,hB0,hBd⟩ := cutoffDilation (n:=n) hσ0 (by linarith) (c:=lam)
    (by linarith) hγ hstep
  have hBde : ∀ x : E n, |rad x-lam| ≤ 3*σ → B x = (t/s) • x := by
    intro x hx
    rw [hBd x hx,show 1+(t/s-1) = t/s by ring]
  obtain ⟨T,hT,hTc,hT0,hTa⟩ := dilationCorrection U K hKU (isCompact_rad_band n _ _)
    g L 2 e hL (by norm_num) he hs0.ne' ht0.ne' hBL (isOpen_image_of_ballImage hI hU hL hBL)
    (hClose t (hs.trans hst) ht) B hB hB0 hKimg C hCU
    (fun x hx => hBde _ (by
      have hh := (mem_shell (by linarith) (by linarith)).mp hx
      exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩))
    (fun x hx => hBde _ (by
      have hh := (mem_shell (by linarith) (by linarith)).mp hx
      have hh' := abs_le.mp ((rad_sub_le (dil g s x) x).trans
        (hClose s hs (hst.trans ht) x (hCU hx)))
      exact abs_le.mpr ⟨by linarith [hh.1,hh'.1],by linarith [hh.2,hh'.2]⟩))
  refine ⟨T,hT,by norm_num at hTc ⊢; exact hTc, hT0.mono (compl_subset_compl.mpr ?_),hTa⟩
  intro x hx
  rw [mem_shell (by linarith) (by linarith)]
  rcases hx with hx | ⟨y,hy,rfl⟩
  · change rad x ∈ Icc (lam-4*σ) (lam+4*σ) at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · have hy' : rad y ∈ Icc (lam-4*σ) (lam+4*σ) := hy
    have hh := abs_le.mp ((rad_sub_le (dil g t y) y).trans (hClose t (hs.trans hst) ht y (hKU hy)))
    exact ⟨by linarith [hy'.1,hh.1],by linarith [hy'.2,hh.2]⟩

end Filling
end BiLipschitzExtension
end

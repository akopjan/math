module

public import BiLipschitzExtension.Collar.Fill.Step

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension
namespace Filling

/-- The single annular map used for all scaled copies. -/
theorem correctedCollar {n : ℕ} (hI : BallImage n) {b σ lam L e : ℝ}
    (hb : 0 < b) (hb' : b < 1/4) (hσ : σ = b/100) (hlam : lam = 1-25*σ)
    (hL : 1 ≤ L) (he : 0 ≤ e) (he' : e ≤ σ/(L+1))
    (g : E n → E n) (hg : BL L (shell n (1-b) (1+b)) g)
    (hge : Close e (shell n (1-b) (1+b)) g id) :
    let N := 1024*(n+1)
    ∃ F : E n → E n,
      BL (L*(L*2*L*2)^N) (shell n (1-b) (1+b)) F ∧
      Close ((6*(N:ℝ)+1)*e) (shell n (1-b) (1+b)) F id ∧
      EqOn F g (shell n (1-σ) (1+b)) ∧
      EqOn F (dil g lam) (shell n (lam-σ) (lam+σ)) := by
  dsimp only
  let N : ℕ := 1024*(n+1)
  let t : ℕ → ℝ := fun j => 1-25*σ*(j:ℝ)/N
  let C := shell n (lam-σ) (lam+σ)
  let K := (shell n (lam-6*σ) (lam+6*σ))ᶜ
  let M := L*2*L*2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hN0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hNval : (N:ℝ) = 1024*((n:ℝ)+1) := by simp [N]
  have hσ0 : 0 < σ := by linarith
  have hlam0 : 0 < lam := by linarith
  have ht0 : t 0 = 1 := by simp [t]
  have htn : t N = lam := by
    unfold t
    rw [mul_div_cancel_right₀ _ hN0.ne',hlam]
  have htU (j : ℕ) : t j ≤ 1 := by
    dsimp [t]
    have hh : 0 ≤ 25*σ*(j:ℝ)/N := by positivity
    linarith
  have htL (j : ℕ) (hj : j ≤ N) : lam ≤ t j := by
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ N)
      (show 0 ≤ 25*σ by positivity)
    have hh := div_le_div_of_nonneg_right h hN0.le
    rw [mul_div_cancel_right₀ _ hN0.ne'] at hh
    dsimp [t]
    linarith
  have hdif (j : ℕ) : t j - t (j+1) = 25*σ/N := by
    dsimp [t]
    push_cast
    ring
  have htstep (j : ℕ) (hj : j+1 ≤ N) :
      t j / t (j+1) - 1 ≤ σ/(16*((n:ℝ)+1)) := by
    have hs0 : 0 < t (j+1) := hlam0.trans_le (htL _ hj)
    have hf : t j / t (j+1) - 1 = (25*σ/N)/(t (j+1)) := by
      rw [← hdif j]
      field_simp
    rw [hf,div_le_iff₀ hs0,hNval]
    have hn0 : 0 < ((n:ℝ)+1) := by positivity
    have h₁ : 25 * σ / (1024 * ((n:ℝ)+1)) = (σ / (16 * ((n:ℝ)+1))) * (25/64) := by
      field_simp
      ring
    rw [h₁]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [htL _ hj]
  have hcomp (j : ℕ) (hj : j ≤ N) :
      ∃ T : E n ≃ₜ E n, BL (M^j) univ T ∧ Close (6*(j:ℝ)*e) univ T id ∧
        EqOn T id K ∧ EqOn (T ∘ g) (dil g (t j)) C := by
    induction j with
    | zero =>
        refine ⟨Homeomorph.refl _, ?_, ?_, fun _ _ => rfl, ?_⟩
        · intro x _ y _
          norm_num [Pair]
        · intro x _
          simp
        · intro x hx
          simp [ht0,dil]
    | succ j ih =>
        obtain ⟨T,hTb,hTc,hT0,hTa⟩ := ih (Nat.le_of_succ_le hj)
        have hst : t (j+1) ≤ t j := by
          have h := hdif j
          have hh : 0 ≤ 25*σ/N := by positivity
          linarith
        obtain ⟨S,hSb,hSc,hS0,hSa⟩ := step_of_ballImage hI hb hb' hσ hlam hL he he'
          (htL _ hj) hst (htU j) (htstep j hj) g hg hge
        let V := T.trans S
        have hbl : BL (M^j*M) univ V := by
          change BL (M^j*M) univ ((S : E n → E n) ∘ (T : E n → E n))
          exact bl_comp (pow_nonneg hM _) hM hTb hSb
        refine ⟨V,by simpa [pow_succ] using hbl, ?_, ?_, ?_⟩
        · intro x hx
          change dist (S (T x)) x ≤ _
          calc
            _ ≤ dist (S (T x)) (T x) + dist (T x) x := dist_triangle _ _ _
            _ ≤ 6*e + 6*(j:ℝ)*e := add_le_add (hSc _ (mem_univ _)) (hTc _ hx)
            _ = _ := by push_cast; ring
        · intro x hx
          change S (T x) = x
          have ht : T x = x := hT0 hx
          rw [ht]
          exact hS0 hx
        · intro x hx
          change S (T (g x)) = _
          have ht : T (g x) = dil g (t j) x := hTa hx
          rw [ht]
          exact hSa hx
  obtain ⟨T,hT,hTc,hT0,hTa⟩ := hcomp N le_rfl
  let F := T ∘ g
  have heσ : e ≤ σ := he'.trans (div_le_self hσ0.le (by linarith))
  refine ⟨F,?_,?_,?_,by simpa [htn,F] using hTa⟩
  · intro x hx y hy
    obtain ⟨hl,hu⟩ := hg x hx y hy
    obtain ⟨hl',hu'⟩ := hT (g x) (mem_univ _) (g y) (mem_univ _)
    unfold Pair F
    constructor
    · exact hl.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl' (by linarith))
    · rw [Function.comp_apply,Function.comp_apply,mul_comm L,mul_assoc]
      exact hu'.trans (mul_le_mul_of_nonneg_left hu (pow_nonneg hM _))
  · intro x hx
    change dist (T (g x)) x ≤ _
    calc
      _ ≤ dist (T (g x)) (g x) + dist (g x) x := dist_triangle _ _ _
      _ ≤ 6*(N:ℝ)*e + e := add_le_add (hTc _ (mem_univ _)) (hge _ hx)
      _ = _ := by ring
  · intro x hx
    change T (g x) = g x
    have hx' := (mem_shell (by linarith) (by linarith)).mp hx
    have hxg : x ∈ shell n (1-b) (1+b) :=
      (mem_shell (by linarith) (by linarith)).mpr ⟨by linarith [hx'.1],hx'.2⟩
    have hh := abs_le.mp ((rad_sub_le (g x) x).trans (hge _ hxg))
    apply hT0
    intro hxk
    have hk := (mem_shell (by linarith) (by linarith)).mp hxk
    linarith [hk.2,hh.1,hx'.1]

end Filling
end BiLipschitzExtension
end

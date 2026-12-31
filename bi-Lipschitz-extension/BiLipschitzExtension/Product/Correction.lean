module

public import BiLipschitzExtension.Product.Global
public import BiLipschitzExtension.Compact.Models
public import BiLipschitzExtension.Collar.Dilation

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

variable {m k : ℕ}

theorem product_surj_of_ballImage (hI : BallImage (m+1+k)) {K : ℝ}
    (hK : 1 ≤ K) {F : ProdE m k → ProdE m k} (hF : BL K univ F) :
    Function.Surjective F := by
  let j : E (m+1+k) ≃L[ℝ] ProdE m k := EuclideanSpace.finAddEquivProd
  let C := max 1 (max ‖j.toContinuousLinearMap‖ ‖j.symm.toContinuousLinearMap‖)
  have hC : 1 ≤ C := le_max_left _ _
  have h₁ : ‖j.toContinuousLinearMap‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : ‖j.symm.toContinuousLinearMap‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hj : BL C univ j := by
    intro x _ y _
    exact ⟨by
      simpa using (j.symm.toContinuousLinearMap.dist_le_opNorm (j x) (j y)).trans
        (mul_le_mul_of_nonneg_right h₂ dist_nonneg),
      (j.toContinuousLinearMap.dist_le_opNorm x y).trans
        (mul_le_mul_of_nonneg_right h₁ dist_nonneg)⟩
  have hj' : BL C univ j.symm := bl_symm j.toHomeomorph hj
  have hf := bl_comp (show 0 ≤ C*K by positivity) (show 0 ≤ C by linarith)
    (bl_comp (show 0 ≤ C by linarith) (show 0 ≤ K by linarith) hj hF) hj'
  have hh : 1 ≤ C*K*C := by
    calc
      1 = 1*1*1 := by ring
      _ ≤ C*K*C := by gcongr
  intro y
  obtain ⟨x,hx⟩ := surj_of_ballImage hI hh hf (j.symm y)
  exact ⟨j x,j.symm.injective hx⟩

theorem norm_le_of_cylinder {a : ℝ} {x : ProdE m k} (hx : x ∈ cylinder m k a) :
    ‖x.1‖ < a := by
  have h : x.1 ∈ Metric.ball 0 a := hx.1
  simpa [Metric.mem_ball,dist_zero_right] using h

theorem taper_eq_one {a : E (m+1)} (ha : ‖a‖ ≤ 1/2) : taper a = 1 := by
  apply min_eq_left
  dsimp [ballDepth]
  linarith

theorem invBall_zero (m : ℕ) : invBall (0 : E (m+1)) = pole m := by
  simp [invBall,norm_pole,two_smul]

theorem transport_core (H h : ProdE m k → ProdE m k)
    (_hH : MapsTo H (upper m k) (upper m k)) {b α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1/4) (hb : 4*α ≤ b)
    (hproj : EqOn (Psi invBall ∘ H) (h ∘ Psi invBall)
      (Set.prod (Metric.ball (pole m) b) (cube k 1)))
    (hdisp : ∀ x ∈ tapered, dist (transport H x) x ≤ 1/4) :
    EqOn (transport H) h (cylinder m k α) := by
  intro x hx
  have hn := norm_le_of_cylinder hx
  have hxt : taper x.1 = 1 := taper_eq_one (by linarith)
  have hx1 : x.1 ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  have hxt' : x ∈ tapered := ⟨hx1,by rw [hxt]; exact hx.2⟩
  have hxx : uncompactify x = Psi invBall x := by simp [uncompactify,Psi,hxt]
  have hs : dist (invBall x.1) (pole m) < b := by
    have hd : dist (0 : E (m+1)) x.1 ≤ (1-‖(0 : E (m+1))‖)/2 := by
      simp only [dist_zero_left,norm_zero,sub_zero]
      linarith
    have he := invBall_inverse_near (by simp : (0 : E (m+1)) ∈ Metric.ball 0 1) hx1 hd
    rw [invBall_zero,height_pole,div_one,dist_zero_left,norm_zero,sub_zero,div_one,dist_comm] at he
    exact he.trans_lt ((mul_lt_mul_of_pos_left hn (by norm_num)).trans_le hb)
  have hp : uncompactify x ∈ Set.prod (Metric.ball (pole m) b) (cube k 1) := by
    rw [hxx]
    exact ⟨hs,hx.2⟩
  have hy : taper (transport H x).1 = 1 := by
    have hd := (le_max_left _ _).trans (hdisp x hxt')
    have hn' := (norm_sub_norm_le (transport H x).1 x.1)
    rw [← dist_eq_norm] at hn'
    exact taper_eq_one (by linarith)
  have he := transport_inside H hxt'
  have hy' : taper (invBall (H (uncompactify x)).1) = 1 := by
    rw [he] at hy
    exact hy
  have hf : transport H x = Psi invBall (H (uncompactify x)) := by
    rw [he]
    simp [compactify,Psi,hy']
  rw [hf]
  exact (hproj hp).trans (by
    change h (Psi invBall (uncompactify x)) = h x
    congr 1
    simp [hxx,Psi,invBall_involutive m x.1])

/-- The filled lift hypotheses give the full product correction, with constants
chosen before the map and its error are specified. -/
theorem productCorrection_of_filledLift (hI : BallImage (m+1+k))
    (hLift : ∀ L ρ : ℝ, 1 ≤ L → 0 < ρ → ρ < 1 →
      ∃ b K A e₀ τ : ℝ, 0 < b ∧ 1 ≤ K ∧ 1 ≤ A ∧ 0 < e₀ ∧ 0 < τ ∧
        ∀ (e : ℝ) (h : ProdE m k → ProdE m k), 0 ≤ e → e ≤ e₀ →
          BL L (cylinder m k 1) h → Close e (cylinder m k 1) h id →
          EqOn h id (ends m k ρ) →
          ∃ H : ProdE m k → ProdE m k, MapsTo H (upper m k) (upper m k) ∧
            liftEst (upper m k) H A e b K ∧ EqOn H id (tubeEnds m k τ) ∧
            EqOn (Psi invBall ∘ H) (h ∘ Psi invBall)
              (Set.prod (Metric.ball (pole m) b) (cube k 1))) :
    ProductCorrection m k := by
  intro L ρ hL hρ hρ'
  obtain ⟨b,K,A,e₀,τ,hb,hK,hA,he₀,hτ,hLift⟩ := hLift L ρ hL hρ hρ'
  let D := 2*(k:ℝ)+4
  let B := 4*(k:ℝ)+6
  let γ := min (1/2) (min (τ/3) (min (b/D) ((1/2)/(2*K*D))))
  let α := min (1/4) (b/4)
  let ε := min e₀ (min ((1/2)/A) ((γ/4)/(B*A)))
  have hD₀ : 0 < D := by dsimp [D]; positivity
  have hB₀ : 0 < B := by dsimp [B]; positivity
  have hA₀ : 0 < A := by linarith
  have hK₀ : 0 < K := by linarith
  have hγ : 0 < γ := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hγ' : γ ≤ 1/2 := min_le_left _ _
  have hγτ : 3*γ ≤ τ := by
    linarith [(min_le_right _ _ : γ ≤ _).trans (min_le_left (τ/3) (min (b/D) ((1/2)/(2*K*D))))]
  have hγb : D*γ ≤ b := by
    have he : γ ≤ b/D := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    simpa [mul_comm D γ] using (le_div_iff₀ hD₀).mp he
  have hγK : 2*K*(D*γ) ≤ 1/2 := by
    have he : γ ≤ (1/2)/(2*K*D) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hf := (le_div_iff₀ (show 0 < 2*K*D by positivity)).mp he
    nlinarith only [hf]
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  have hα' : α ≤ 1/4 := min_le_left _ _
  have hαb : 4*α ≤ b := by
    linarith [show α ≤ b/4 from min_le_right _ _]
  let J := max 2 (4*B*D*K)
  have hJ : 1 ≤ J := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hBA : 1 ≤ B*A := by
    have hB : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ (k:ℝ) by positivity]
    calc
      1 = 1*1 := by ring
      _ ≤ B*A := by gcongr
  refine ⟨α,ε,J,B*A,hα,by linarith,lt_min he₀ (lt_min (by positivity) (by positivity)),hJ,hBA,?_⟩
  intro e h he he' hBL hClose hEnds
  obtain ⟨H,hH,hEst,hEnd,hProj⟩ := hLift e h he (he'.trans (min_le_left _ _)) hBL hClose hEnds
  have ha : A*e ≤ 1/2 := by
    have hh : e ≤ (1/2)/A := he'.trans ((min_le_right _ _).trans (min_le_left _ _))
    simpa [mul_comm A e] using (le_div_iff₀ hA₀).mp hh
  have hba : B*(A*e) ≤ γ/4 := by
    have hh : e ≤ (γ/4)/(B*A) := he'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (mul_pos hB₀ hA₀)).mp hh
    nlinarith only [hh']
  have hV : BL J univ (transport H) :=
    transport_bl H hH hEst.1 hEst.2 hEnd hK hγ hγ' hγτ ha hba hγb hγK
  have hdisp {x : ProdE m k} (hx : x ∈ tapered) :
      dist (transport H x) x ≤ B*(A*e)*ballDepth x.1 := transport_displacement H hH ha hEst.1 hx
  have hmax {x : ProdE m k} (hx : x ∈ tapered) :
      dist (transport H x) x ≤ B*(A*e) := by
    apply (hdisp hx).trans
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (norm_nonneg _))
  refine ⟨homeomorphOfBL (by linarith) hV (product_surj_of_ballImage hI hJ hV),hV,?_,?_,?_⟩
  · intro x _
    change dist (transport H x) x ≤ B*A*e
    rw [mul_assoc]
    by_cases hx : x ∈ tapered
    · exact hmax hx
    · rw [transport_outside H hx,dist_self]
      positivity
  · intro x hx
    change transport H x = x
    apply transport_outside
    intro ht
    exact hx ⟨ht.1,fun i => (ht.2 i).trans_le (min_le_left _ _)⟩
  · apply transport_core H h hH hα hα' hαb hProj
    intro x hx
    exact (hmax hx).trans (hba.trans (by linarith))

end BiLipschitzExtension
end

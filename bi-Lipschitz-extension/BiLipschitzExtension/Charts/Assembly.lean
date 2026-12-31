module

public import BiLipschitzExtension.Charts.Scaled
public import BiLipschitzExtension.Charts.Tiling

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

def TangentKernel (m : ℕ) : Prop :=
  ∀ (F : Fields m) (j q : Fin (m+1)), j ≠ q →
    ∀ l h e : ℝ, 0 < l → l < h → h < 2*l → 0 < e →
    ∃ G : Fields m, preserve F G e ∧ (∀ u ∈ strip m l h, column G j u) ∧
      ∀ i, i ≠ j → i ≠ q → ∀ u ∈ half m, column F i u → column G i u

def NormalKernel (m : ℕ) : Prop :=
  ∀ (F : Fields m) (q : Fin (m+1)) (l l' h' h e : ℝ),
    0 < l → l < l' → l' < h' → h' < h → h < 2*l → 0 < e →
    (∀ i, i ≠ q → ∀ u ∈ strip m l h, column F i u) →
    ∃ (G : Fields m) (r : ℝ), 0 < r ∧ preserve F G e ∧
      ∀ (z a : ℤ) (u : E (m+1)),
        l'*(2:ℝ)^z < height u → height u < h'*(2:ℝ)^z →
        |u q - a*(2:ℝ)^z| < r*(2:ℝ)^z → u ∈ regular G

variable {m : ℕ}

theorem preserve_refl (F : Fields m) : preserve F F 0 :=
  ⟨fun u _ => le_of_eq (dist_self _),fun _ _ => rfl,fun _ _ => rfl,subset_rfl⟩

theorem preserve_trans {F G J : Fields m} {e f : ℝ}
    (h : preserve F G e) (h' : preserve G J f) : preserve F J (e+f) := by
  refine ⟨?_,?_,?_,h.2.2.2.trans h'.2.2.2⟩
  · intro x hx
    exact (dist_triangle (J.P x) (G.P x) (F.P x)).trans
      (by linarith [h'.1 x hx,h.1 x hx])
  · intro x hx
    exact (h'.2.1 (h.2.2.2 hx)).trans (h.2.1 hx)
  · intro x hx
    exact (h'.2.2.1 (h.2.2.2 hx)).trans (h.2.2.1 hx)

theorem preserve_mono {F G : Fields m} {e f : ℝ}
    (h : preserve F G e) (hf : e ≤ f) : preserve F G f :=
  ⟨fun x hx => (h.1 x hx).trans hf,h.2⟩

theorem strip_subset_half {l h : ℝ} (hl : 0 < l) : strip m l h ⊆ half m := by
  rintro u ⟨j,hj,_⟩
  exact (mul_pos hl (by positivity)).trans hj

theorem allTangents (T : TangentKernel m) (F : Fields m) (q : Fin (m+1))
    (l h e : ℝ) (hl : 0 < l) (hlh : l < h) (hh : h < 2*l) (he : 0 < e) :
    ∃ G : Fields m, preserve F G e ∧ ∀ j, j ≠ q → ∀ u ∈ strip m l h, column G j u := by
  classical
  let v := e / (m+1:ℝ)
  have hv : 0 < v := by dsimp [v]; positivity
  have H (J : Finset (Fin (m+1))) (hJ : q ∉ J) :
      ∃ G : Fields m, preserve F G (J.card * v) ∧
        ∀ j ∈ J, ∀ u ∈ strip m l h, column G j u := by
    induction J using Finset.induction_on with
    | empty => exact ⟨F,by simpa using preserve_refl F,by simp⟩
    | @insert j J hj ih =>
        have hq : j ≠ q := fun heq => hJ (heq ▸ Finset.mem_insert_self _ _)
        obtain ⟨G,hG,hcol⟩ := ih (fun hqJ => hJ (Finset.mem_insert_of_mem hqJ))
        obtain ⟨G',hG',hnew,hold⟩ := T G j q hq l h v hl hlh hh hv
        refine ⟨G',?_,?_⟩
        · simpa only [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
            using preserve_trans hG hG'
        · intro i hi u hu
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hnew u hu
          · exact hold i (fun h => hj (h ▸ hi)) (fun h => hJ (h ▸ Finset.mem_insert_of_mem hi))
              u (strip_subset_half hl hu) (hcol i hi u hu)
  let J := Finset.univ.erase q
  obtain ⟨G,hG,hcol⟩ := H J (Finset.notMem_erase _ _)
  have hcard : (J.card : ℝ) ≤ m+1 := by
    exact_mod_cast (show J.card ≤ m+1 from by simpa using Finset.card_le_univ J)
  have hev : J.card * v ≤ e := by
    dsimp [v]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hcard he.le).trans_eq (mul_comm _ _)
  exact ⟨G,preserve_mono hG hev,fun j hj u hu => hcol j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) u hu⟩

theorem completeStrip (T : TangentKernel m) (N : NormalKernel m)
    (F : Fields m) (q : Fin (m+1)) (l l' h' h e : ℝ)
    (hl : 0 < l) (hl' : l < l') (hm : l' < h')
    (hh' : h' < h) (hh : h < 2*l) (he : 0 < e) :
    ∃ (G : Fields m) (r : ℝ), 0 < r ∧ preserve F G e ∧
      ∀ (z a : ℤ) (u : E (m+1)),
        l'*(2:ℝ)^z < height u → height u < h'*(2:ℝ)^z →
        |u q - a*(2:ℝ)^z| < r*(2:ℝ)^z → u ∈ regular G := by
  obtain ⟨F',hF',hc⟩ := allTangents T F q l h (e/2) hl
    (hl'.trans (hm.trans hh')) hh (by positivity)
  obtain ⟨G,r,hr,hG,hx⟩ := N F' q l l' h' h (e/2) hl hl' hm hh' hh (by positivity) hc
  exact ⟨G,r,hr,preserve_mono (preserve_trans hF' hG) (by linarith),hx⟩


theorem regularSkeleton_of_kernels (m : ℕ) (T : TangentKernel m) (N : NormalKernel m)
    (F₀ : Fields m) (b : ℝ) (hb : 0 < b)
    (hsmall : ∀ u ∈ half m, ‖F₀.P u‖ < 1/4)
    (hp : EqOn F₀.P invBall (Metric.ball (pole m) b))
    (hreg : Metric.ball (pole m) b ⊆ regular F₀) :
    ∃ (F : Fields m) (c b : ℝ), 0 < c ∧ c < 1/8 ∧ 0 < b ∧
      EqOn F.P invBall (Metric.ball (pole m) b) ∧
      (∀ u ∈ half m, ‖F.P u‖ < 3/4) ∧ halo m c ⊆ regular F := by
  classical
  obtain ⟨F₁,r,hr,hF₁,hhor⟩ := completeStrip T N F₀ (Fin.last m) (7/8) (15/16)
    (17/16) (9/8) (1/8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  let h := min (1/32) r
  have hh : 0 < h := lt_min (by norm_num) hr
  have hh' : h < 1/8 := (min_le_left _ _).trans_lt (by norm_num)
  have hH (j : ℤ) : horizontalCollar m h j ⊆ regular F₁ := by
    intro u hu
    have hc : |height u - dyadicScale j| < h * dyadicScale j := hu
    obtain ⟨hl,hu'⟩ := abs_lt.mp hc
    have hs := dyadicScale_pos j
    have h1 : h*dyadicScale j ≤ (1/32)*dyadicScale j :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
    have hl' : (15/16)*(2:ℝ)^j < height u := by dsimp [dyadicScale] at *; linarith
    have hu'' : height u < (17/16)*(2:ℝ)^j := by dsimp [dyadicScale] at *; linarith
    refine hhor j 1 u hl' hu'' ?_
    change |height u - ((1:ℤ):ℝ) * dyadicScale j| < _
    simp only [Int.cast_one,one_mul]
    exact hc.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le)
  let v := 1/(8*(m+1:ℝ))
  have hv : 0 < v := by dsimp [v]; positivity
  have H (J : Finset (Fin m)) :
      ∃ (F : Fields m) (w : Fin m → ℝ), (∀ q, 0 < w q) ∧ preserve F₁ F (J.card*v) ∧
        ∀ q ∈ J, ∀ j a, verticalCollar h (w q) q j a ⊆ regular F := by
    induction J using Finset.induction_on with
    | empty => exact ⟨F₁,fun _ => 1,fun _ => zero_lt_one,by simpa using preserve_refl F₁,by simp⟩
    | @insert q J hq ih =>
        obtain ⟨F,w,hw,hF,hvertical⟩ := ih
        obtain ⟨F',d,hd,hF',hs⟩ := completeStrip T N F q.castSucc (1+h/4) (1+h/2)
          (2-h/2) (2-h/4) v (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) hv
        let W := Function.update w q d
        refine ⟨F',W,?_,?_,?_⟩
        · intro i
          by_cases hq' : i = q <;> simp [W,hq',hw,hd]
        · simpa only [Finset.card_insert_of_notMem hq,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
            using preserve_trans hF hF'
        · intro i hi j a u hu
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rw [show W i = d by simp [W]] at hu
            exact hs j a u hu.1 hu.2.1 hu.2.2
          · have hne : i ≠ q := fun heq => hq (heq ▸ hi)
            rw [show W i = w i by simp [W,hne]] at hu
            exact hF'.2.2.2 (hvertical i hi j a hu)
  obtain ⟨F,w,hw,hF,hw'⟩ := H Finset.univ
  have hev : (((Finset.univ : Finset (Fin m)).card : ℝ)*v) ≤ 1/8 := by
    dsimp [v]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    simp
  have hFF := preserve_trans hF₁ (preserve_mono hF hev)
  obtain ⟨c,hc,hc',hR⟩ := halo_subset_regular_of_strips h hh hh' w hw
    (fun j => (hH j).trans hF.2.2.2) (fun q => hw' q (Finset.mem_univ q))
  refine ⟨F,c,b,hc,hc',hb,?_,?_,hR⟩
  · intro u hu
    exact (hFF.2.1 (hreg hu)).trans (hp hu)
  · intro u hu
    have h1 := norm_sub_le (F.P u - F₀.P u) (-F₀.P u)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h1
    have h2 := hFF.1 u hu
    rw [dist_eq_norm] at h2
    linarith [hsmall u hu]

end BiLipschitzExtension
end

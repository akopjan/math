module

public import BiLipschitzExtension.Grid.Gluing
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

theorem top_skel (n : ℕ) : skel n n = univ := by
  apply eq_univ_of_forall
  intro x
  let F : Face n := ⟨fun i => ⌊x i⌋,Finset.univ⟩
  refine ⟨F,by simp [F],?_⟩
  intro i
  have hx := Int.floor_le (x i)
  have hx' := (Int.lt_floor_add_one (x i)).le
  simpa [F] using And.intro hx hx'

theorem tube_univ {n : ℕ} {b : ℝ} (hb : 0 < b) : tube b (univ : Set (E n)) = univ := by
  apply eq_univ_of_forall
  intro x
  refine ⟨x,mem_univ _,?_⟩
  intro i
  simpa using hb

theorem scaled_coarse {n : ℕ} (g : E n → E n) {H d a : ℝ} (ha : 0 < a)
    (hg : Coarse H d g) : Coarse H (d/a) (fun x => a⁻¹ • g (a • x)) := by
  intro x y
  obtain ⟨h1,h2⟩ := hg (a • x) (a • y)
  rw [dist_smul₀, Real.norm_eq_abs,abs_of_pos ha] at h1 h2
  rw [dist_smul₀, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  constructor
  · have hh := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
    convert hh using 1
    field_simp
  · have hh := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ha.le)
    convert hh using 1
    field_simp

theorem bl_rescale {n : ℕ} {F : E n → E n} {J a : ℝ}
    (hF : BL J univ F) (ha : 0 < a) :
    BL J univ (fun x => a • F (a⁻¹ • x)) := by
  intro x _ y _
  obtain ⟨hl,hup⟩ := hF (a⁻¹ • x) (mem_univ _) (a⁻¹ • y) (mem_univ _)
  rw [dist_smul₀, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)] at hl hup
  unfold Pair
  rw [dist_smul₀, Real.norm_eq_abs,abs_of_pos ha]
  constructor
  · have h := mul_le_mul_of_nonneg_left hl ha.le
    rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at h
    simpa only [mul_left_comm a J] using h
  · have h := mul_le_mul_of_nonneg_left hup ha.le
    simpa only [mul_left_comm a J,← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul] using h

/-- Apply the top skeleton estimate at one fixed scale and remove the
smallness condition by dilation. -/
theorem approximation_of_top_skeleton (n : ℕ) (hI : BallImage n)
    (hsk : OnSkeleton n n) : Approximation n := by
  intro H hH
  obtain ⟨b,A,J,e₀,hb,_,hA,hJ,he₀,hh⟩ := hsk H hH
  obtain ⟨d₀,hd₀,hm⟩ := hh (e₀/2) (by positivity) (by linarith)
  let C := max 1 (A*(e₀/2)/d₀)
  refine ⟨max J H,C,le_trans hJ (le_max_left _ _),le_max_left _ _,?_⟩
  intro d θ hd hθ
  rcases eq_or_lt_of_le hd with rfl | hd
  · have h : BL H univ θ := by
      intro x _ y _
      obtain ⟨h1,h2⟩ := hθ x y
      rw [sub_zero] at h1
      unfold Pair
      exact ⟨by simpa only [mul_comm H] using (div_le_iff₀ (by linarith)).mp h1, by simpa using h2⟩
    have h' : BL (max J H) univ θ := by
      intro x hx y hy
      exact ⟨(h x hx y hy).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg),
        (h x hx y hy).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
    exact ⟨homeomorphOfBL (by linarith [le_max_right J H]) h' (surj_of_ballImage hI hH h),
      h',fun x _ => by change dist (θ x) (θ x) ≤ C*0; simp⟩
  · let a := d/d₀
    have ha : 0 < a := div_pos hd hd₀
    have hda : d/a = d₀ := by dsimp [a]; field_simp
    let θ' := fun x => a⁻¹ • θ (a • x)
    have hθ' : Coarse H d₀ θ' := by
      rw [← hda]
      exact scaled_coarse θ ha hθ
    obtain ⟨F,hF,hc⟩ := hm d₀ θ' hd₀.le le_rfl hθ'
    rw [top_skel,tube_univ hb] at hF hc
    let P := fun x => a • F (a⁻¹ • x)
    have hP : BL J univ P := bl_rescale hF ha
    have hPJ : BL (max J H) univ P := by
      intro x hx y hy
      exact ⟨(hP x hx y hy).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
        (hP x hx y hy).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
    refine ⟨homeomorphOfBL (by linarith [le_max_left J H]) hPJ (surj_of_ballImage hI hJ hP),
      hPJ,?_⟩
    intro x _
    have h := hc (a⁻¹ • x) (mem_univ _)
    have h₁ : dist (P x) (θ x) = a * dist (F (a⁻¹ • x)) (θ' (a⁻¹ • x)) := by
      have h₂ : a • θ' (a⁻¹ • x) = θ x := by simp [θ',smul_smul,ha.ne']
      conv_lhs => rw [← h₂]
      simp [P,dist_smul₀,Real.norm_eq_abs,abs_of_pos ha]
    change dist (P x) (θ x) ≤ C*d
    rw [h₁]
    refine (mul_le_mul_of_nonneg_left h ha.le).trans ?_
    have haC : a*(A*(e₀/2)) = (A*(e₀/2)/d₀)*d := by dsimp [a]; ring
    rw [haC]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le

end BiLipschitzExtension
end

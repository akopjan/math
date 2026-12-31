module

public import BiLipschitzExtension.Geometry.LocalSupport

@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace BiLipschitzExtension

theorem continuousOn_of_BL {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {U : Set (E n)} {f : E n → E n} (hf : BL L U f) : ContinuousOn f U := by
  apply LipschitzOnWith.continuousOn (K:=L.toNNReal)
  rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ hL]
  exact fun x hx y hy => (hf x hx y hy).2

/-- Conjugate inside the image of the chart and extend by the identity.
Only openness of that image is needed from the ball image theorem. -/
theorem conjugateSupported {n : ℕ} (U K : Set (E n)) (hKU : K ⊆ U) (hc : IsCompact K)
    (g : E n → E n) (L B : ℝ) (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hg : BL L U g) (ho : IsOpen (g '' U))
    (D : E n ≃ₜ E n) (hD : BL B univ D) (hfix : EqOn D id Kᶜ) :
    ∃ Q : E n ≃ₜ E n, BL (L*B*L) univ Q ∧
      EqOn Q id (g '' K)ᶜ ∧ ∀ x ∈ U, Q (g x) = g (D x) := by
  classical
  have hinj : InjOn g U := by
    intro x hx y hy h
    have hh := (hg x hx y hy).1
    rw [h,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  let v := fun y : E n => if hy : y ∈ g '' U then hy.choose else 0
  have hv : ∀ y ∈ g '' U, v y ∈ U ∧ g (v y) = y := by
    intro y hy
    simpa only [v,dite_eq_left hy] using hy.choose_spec
  have hvg : ∀ x ∈ U, v (g x) = x := by
    intro x hx
    have hy := hv _ (mem_image_of_mem _ hx)
    exact hinj hy.1 hx hy.2
  have hs : ∀ x ∈ U, D x ∈ U := by
    intro x hx
    by_cases hk : x ∈ K
    · exact hKU ((mem_support_iff D K hfix x).mpr hk)
    · exact (hfix hk).symm ▸ hx
  have hsn : ∀ x ∈ U, D.symm x ∈ U := by
    intro x hx
    by_cases hk : x ∈ K
    · exact hKU ((mem_support_iff D.symm K (fixes_compl_symm D K hfix) x).mpr hk)
    · exact (fixes_compl_symm D K hfix hk).symm ▸ hx
  let f := fun x => g (D (v x))
  let f' := fun x => g (D.symm (v x))
  have hf : MapsTo f (g '' U) (g '' U) := fun x hx => mem_image_of_mem _ (hs _ (hv x hx).1)
  have hf' : MapsTo f' (g '' U) (g '' U) := fun x hx => mem_image_of_mem _ (hsn _ (hv x hx).1)
  have hupper (E : E n ≃ₜ E n) (hEU : MapsTo E U U) (hE : BL B univ E) :
      ∀ x ∈ g '' U, ∀ y ∈ g '' U, dist (g (E (v x))) (g (E (v y))) ≤ L*B*L * dist x y := by
    intro x hx y hy
    obtain ⟨hx1,hx2⟩ := hv x hx
    obtain ⟨hy1,hy2⟩ := hv y hy
    have il := (hg _ hx1 _ hy1).1
    rw [hx2,hy2] at il
    calc
      _ ≤ L * dist (E (v x)) (E (v y)) := (hg _ (hEU hx1) _ (hEU hy1)).2
      _ ≤ L * (B * dist (v x) (v y)) := mul_le_mul_of_nonneg_left
        (hE _ (mem_univ _) _ (mem_univ _)).2 (by linarith)
      _ ≤ L*B*L*dist x y := by
        rw [show L*B*L*dist x y = L*(B*(L*dist x y)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left il (by linarith)) (by linarith)
  have hinv : EqOn (f' ∘ f) id (g '' U) := by
    intro x hx
    change g (D.symm (v (g (D (v x))))) = x
    rw [hvg _ (hs _ (hv _ hx).1),D.symm_apply_apply,(hv _ hx).2]
  have hinv' : EqOn (f ∘ f') id (g '' U) := by
    intro x hx
    change g (D (v (g (D.symm (v x))))) = x
    rw [hvg _ (hsn _ (hv _ hx).1),D.apply_symm_apply,(hv _ hx).2]
  have hf0 : EqOn f id ((g '' U) \ (g '' K)) := by
    intro x hx
    have hnot : v x ∉ K := fun he => hx.2 ⟨v x,he,(hv x hx.1).2⟩
    change g (D (v x)) = x
    rw [hfix hnot,id_eq,(hv x hx.1).2]
  obtain ⟨Q,hQ,hQin,hQsmall,hQout⟩ := extendIdentity ho
    (hc.image_of_continuousOn ((continuousOn_of_BL (by linarith) hg).mono hKU)).isClosed
    (image_mono hKU) (L*B*L)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL hB) hL)
    f f' hf hf' (hupper D hs hD) (hupper D.symm hsn (bl_symm D hD)) hinv hinv' hf0
  refine ⟨Q,hQ,?_,?_⟩
  · intro x hx
    by_cases hu : x ∈ g '' U
    · exact hQsmall ⟨hu,hx⟩
    · exact hQout hu
  · intro x hx
    rw [hQin (mem_image_of_mem _ hx)]
    change g (D (v (g x))) = g (D x)
    rw [hvg x hx]

def dil {n : ℕ} (g : E n → E n) (t : ℝ) (x : E n) := t • g (t⁻¹ • x)

theorem dil_intertwines {n : ℕ} (g : E n → E n) {s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (x : E n) :
    dil g t ((t/s) • x) = (t/s) • dil g s x := by
  unfold dil
  rw [smul_smul,smul_smul]
  congr 2 <;> field_simp

/-- Exact agreement of the short correction with the other scaled map
where the cut-off dilation is an actual dilation at the two required points. -/
theorem correction_agrees {n : ℕ} (g : E n → E n) {s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (B Q : E n ≃ₜ E n) (x : E n)
    (hQ : Q (dil g t x) = dil g t (B x))
    (hx : B x = (t/s) • x)
    (hy : B (dil g s x) = (t/s) • dil g s x) :
    B.symm (Q (dil g t x)) = dil g s x := by
  rw [hQ,hx,dil_intertwines g hs ht,← hy,B.symm_apply_apply]


theorem correction_close {n : ℕ} (U K : Set (E n)) (g : E n → E n)
    (B Q : E n ≃ₜ E n) (C e : ℝ) (hC : 1 ≤ C) (he0 : 0 ≤ e)
    (hB : BL C univ B) (he : Close e U g id)
    (hBU : MapsTo B U U) (hK : K ⊆ g '' U)
    (hB0 : EqOn B id Kᶜ) (hQ0 : EqOn Q id (g '' U)ᶜ)
    (hQ : ∀ x ∈ U, Q (g x) = g (B x)) :
    Close (C*(1+C)*e) univ (B.symm ∘ Q) id := by
  have hC0 : 0 ≤ C := by linarith
  intro y _
  by_cases hy : y ∈ g '' U
  · obtain ⟨x,hx,rfl⟩ := hy
    have h1 := (bl_symm B hB (Q (g x)) (mem_univ _) (B (g x)) (mem_univ _)).2
    rw [B.symm_apply_apply,hQ x hx] at h1
    change dist (B.symm (Q (g x))) (g x) ≤ C*(1+C)*e
    rw [hQ x hx]
    have h2 := (hB (g x) (mem_univ _) x (mem_univ _)).2
    have h3 : dist (g (B x)) (B (g x)) ≤ e + C * e := by
      calc
        _ ≤ dist (g (B x)) (B x) + dist (B x) (B (g x)) := dist_triangle _ _ _
        _ ≤ _ := add_le_add (he _ (hBU hx)) (by
          rw [dist_comm]
          exact h2.trans (mul_le_mul_of_nonneg_left (he x hx) hC0))
    calc
      _ ≤ C * dist (g (B x)) (B (g x)) := h1
      _ ≤ C * (e + C*e) := mul_le_mul_of_nonneg_left h3 hC0
      _ = _ := by ring
  · change dist (B.symm (Q y)) y ≤ _
    have hz : y ∉ K := fun hk => hy (hK hk)
    have hb : B.symm y = y := fixes_compl_symm B K hB0 hz
    have hq : Q y = y := hQ0 hy
    rw [hq,hb,dist_self]
    positivity

theorem bl_comp {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {A B : ℝ} {f : X → Y} {g : Y → Z} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : BL A univ f) (hg : BL B univ g) : BL (A*B) univ (g ∘ f) := by
  intro x _ y _
  obtain ⟨h1,h2⟩ := hf x (mem_univ _) y (mem_univ _)
  obtain ⟨h3,h4⟩ := hg (f x) (mem_univ _) (f y) (mem_univ _)
  change dist x y ≤ A*B*dist (g (f x)) (g (f y)) ∧
    dist (g (f x)) (g (f y)) ≤ A*B*dist x y
  constructor
  · rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h3 ha)
  · rw [mul_comm A B,mul_assoc]
    exact h4.trans (mul_le_mul_of_nonneg_left h2 hb)

theorem dilationCorrection {n : ℕ} (U K : Set (E n)) (hKU : K ⊆ U)
    (hKclosed : IsCompact K) (g : E n → E n) (L B e : ℝ) (hL : 1 ≤ L) (hB : 1 ≤ B)
    (he : 0 ≤ e) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (bg : BL L U (dil g t)) (og : IsOpen (dil g t '' U))
    (cg : Close e U (dil g t) id) (Bmap : E n ≃ₜ E n)
    (hBL : BL B univ Bmap) (hB0 : EqOn Bmap id Kᶜ) (hi : K ⊆ dil g t '' U)
    (C : Set (E n)) (hC : C ⊆ U)
    (hx : ∀ x ∈ C, Bmap x = (t/s) • x)
    (hy : ∀ x ∈ C, Bmap (dil g s x) = (t/s) • dil g s x) :
    ∃ T : E n ≃ₜ E n, BL ((L*B*L)*B) univ T ∧
      Close (B*(1+B)*e) univ T id ∧ EqOn T id (K ∪ (dil g t '' K))ᶜ ∧
      EqOn (T ∘ dil g t) (dil g s) C := by
  obtain ⟨Q,hQ,hQ0,hQ1⟩ := conjugateSupported U K hKU hKclosed (dil g t)
    L B hL hB bg og Bmap hBL hB0
  have hBU : MapsTo Bmap U U := by
    intro x hx'
    by_cases hk : x ∈ K
    · exact hKU ((mem_support_iff Bmap K hB0 x).mpr hk)
    · exact (hB0 hk).symm ▸ hx'
  let T := Q.trans Bmap.symm
  have hQout : EqOn Q id (dil g t '' U)ᶜ := hQ0.mono (compl_subset_compl.mpr (image_mono hKU))
  have hb : BL ((L*B*L)*B) univ T :=
    bl_comp (f := (Q : E n → E n)) (g := (Bmap.symm : E n → E n))
      (by positivity) (by linarith) hQ (bl_symm Bmap hBL)
  refine ⟨T,hb,
    correction_close U K (dil g t) Bmap Q B e hB he hBL cg hBU hi hB0 hQout hQ1,?_,?_⟩
  · intro y hy'
    have hy1 : y ∉ K := fun hy => hy' (mem_union_left _ hy)
    have hy2 : y ∉ dil g t '' K := fun hy => hy' (mem_union_right _ hy)
    change Bmap.symm (Q y) = y
    exact (hQ0 hy2).symm ▸ fixes_compl_symm Bmap K hB0 hy1
  · intro x hx'
    exact correction_agrees g hs ht Bmap Q x (hQ1 x (hC hx')) (hx x hx') (hy x hx')

end BiLipschitzExtension
end

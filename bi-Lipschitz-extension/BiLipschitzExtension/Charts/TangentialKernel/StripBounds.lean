module

public import BiLipschitzExtension.Charts.TangentialKernel.Bounds
public import BiLipschitzExtension.Charts.WindowBounds
public import BiLipschitzExtension.Charts.Tangent

@[expose] public section
noncomputable section

open Set Filter Topology
namespace BiLipschitzExtension

variable {m : ℕ}

/-- Uniform derivative estimates for a family of functions, on their own
windows. The smoothness is ambient even at the window boundary. -/
def WindowScaled {I Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : I → Set (E (m+1))) (f : I → E (m+1) → Y) : Prop :=
  (∀ i l x, x ∈ C i → ContDiffAt ℝ (l : ℕ) (f i) x) ∧
  ∀ l : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ l, ∀ i x, x ∈ C i →
    height x ^ j * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B

namespace WindowScaled

variable {I X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : I → Set (E (m+1))}

theorem of_scaled {f : E (m+1) → Y} (hf : scaled f) (hC : ∀ i, C i ⊆ half m) :
    WindowScaled C (fun _ => f) := by
  refine ⟨fun i l x hx => (hf.1 l).contDiffAt ((isOpen_half m).mem_nhds (hC i hx)),?_⟩
  intro l
  obtain ⟨B,hB,h⟩ := scaled_bound hf l
  exact ⟨B,hB,fun j hj i x hx => h j hj x (hC i hx)⟩

theorem norm_bound {f : I → E (m+1) → Y} (hf : WindowScaled C f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i x, x ∈ C i → ‖f i x‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := hf.2 0
  exact ⟨B,hB,fun i x hx => by simpa using h 0 le_rfl i x hx⟩

theorem norm_jac_bound {f : I → E (m+1) → Y} (hf : WindowScaled C f)
    (hC : ∀ i, C i ⊆ half m) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i x, x ∈ C i → ‖height x • fderiv ℝ (f i) x‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := hf.2 1
  refine ⟨B,hB,fun i x hx => ?_⟩
  have ht : 0 < height x := hC i hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  simpa only [norm_iteratedFDeriv_one, pow_one] using h 1 le_rfl i x hx

theorem localize {f : I → E (m+1) → Y} (hf : WindowScaled C f)
    (hC : Pairwise (fun i j => Disjoint (C i) (C j)))
    (ho : ∀ i, EqOn (f i) (fun _ => 0) (C i)ᶜ)
    (hN : ∀ x ∈ half m, ∀ᶠ y in 𝓝 x, ∀ i, y ∈ C i → x ∈ C i) :
    scaled (localizedField C f) := by
  refine scaled_localizedField hC f ho hN hf.1 ?_
  intro l
  obtain ⟨B,_,hB⟩ := hf.2 l
  exact ⟨B,fun i x hx _ => hB l le_rfl i x hx⟩

theorem prod_jet {f : E (m+1) → X} {g : E (m+1) → Y} {x : E (m+1)} {l : ℕ}
    (hf : ContDiffAt ℝ l f x) (hg : ContDiffAt ℝ l g x) :
    ‖iteratedFDeriv ℝ l (fun x => (f x,g x)) x‖ ≤
      max ‖iteratedFDeriv ℝ l f x‖ ‖iteratedFDeriv ℝ l g x‖ := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl]
  let L := iteratedFDeriv ℝ l f x
  let Q := iteratedFDeriv ℝ l g x
  apply ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans (le_max_left _ _))
  intro v
  change ‖(L v,Q v)‖ ≤ _
  rw [Prod.norm_def]
  exact max_le
    ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
    ((Q.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

theorem prod {f : I → E (m+1) → X} {g : I → E (m+1) → Y}
    (hf : WindowScaled C f) (hg : WindowScaled C g) (hC : ∀ i, C i ⊆ half m) :
    WindowScaled C (fun i x => (f i x,g i x)) := by
  refine ⟨fun i l x hx => (hf.1 i l x hx).prodMk (hg.1 i l x hx),?_⟩
  intro l
  obtain ⟨A,hA,hAf⟩ := hf.2 l
  obtain ⟨B,hB,hBg⟩ := hg.2 l
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro j hj i x hx
  have ht : 0 ≤ height x ^ j := pow_nonneg (le_of_lt (hC i hx)) _
  refine (mul_le_mul_of_nonneg_left (prod_jet (hf.1 i j x hx) (hg.1 i j x hx)) ht).trans ?_
  rw [mul_max_of_nonneg _ _ ht]
  exact max_le_max (hAf j hj i x hx) (hBg j hj i x hx)

/-- The phase may be unbounded. Only its derivatives of positive order
enter the chain-rule estimate. -/
theorem weighted_chain {f : E (m+1) → X} {g : X → Y} {x : E (m+1)} {l : ℕ}
    {B D : ℝ} (ht : 0 < height x) (hf : ContDiffAt ℝ l f x) (hg : ContDiff ℝ l g)
    (hB : ∀ j ≤ l, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ B)
    (hD : ∀ j, 0 < j → j ≤ l → ‖iteratedFDeriv ℝ j f x‖ ≤ (D/height x)^j) :
    height x ^ l * ‖iteratedFDeriv ℝ l (g ∘ f) x‖ ≤ (l.factorial:ℝ)*B*D^l := by
  obtain ⟨S,hS,hx,hfS⟩ := (show ContDiffWithinAt ℝ l f univ x from hf.contDiffWithinAt).contDiffOn' le_rfl (by simp)
  have hfS' : ContDiffOn ℝ l f S := by simpa using hfS
  have hderiv := norm_iteratedFDerivWithin_comp_le hg.contDiffOn hfS'
    (n:=l) le_rfl uniqueDiffOn_univ hS.uniqueDiffOn (mapsTo_univ _ _) hx
    (C:=B) (D:=D/height x)
    (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hB i hi)
    (fun i hi' hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn (hf.of_le (by exact_mod_cast hi)) hx]
      exact hD i (by omega) hi)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn (hg.contDiffAt.comp x hf) hx] at hderiv
  refine (mul_le_mul_of_nonneg_left hderiv (pow_nonneg ht.le _)).trans_eq ?_
  rw [div_pow]
  field_simp

theorem comp_bounded {f : I → E (m+1) → X} {g : X → Y}
    (hf : ∀ i l x, x ∈ C i → ContDiffAt ℝ (l:ℕ) (f i) x) (hg : Velocity.Smooth g)
    (hC : ∀ i, C i ⊆ half m)
    (hD : ∀ l : ℕ, ∃ D : ℝ, 1 ≤ D ∧ ∀ j, 0 < j → j ≤ l → ∀ i x, x ∈ C i →
      height x^j * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ D)
    (hB : ∀ l : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ l, ∀ i x, x ∈ C i →
      ‖iteratedFDeriv ℝ j g (f i x)‖ ≤ B) : WindowScaled C (fun i => g ∘ f i) := by
  refine ⟨fun i l x hx => (hg l).contDiffAt.comp x (hf i l x hx),?_⟩
  intro l
  obtain ⟨D,hD1,hD'⟩ := hD l
  obtain ⟨B,hB1,hB'⟩ := hB l
  let J := 1 + ∑ j ∈ Finset.range (l+1), (j.factorial:ℝ)*B*D^j
  have hJ : 1 ≤ J := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨J,hJ,?_⟩
  intro j hj i x hx
  have ht : 0 < height x := hC i hx
  have hd (k : ℕ) (hk : 0 < k) (hkj : k ≤ j) :
      ‖iteratedFDeriv ℝ k (f i) x‖ ≤ (D/height x)^k := by
    rw [div_pow,le_div_iff₀ (pow_pos ht _),mul_comm]
    exact (hD' k hk (hkj.trans hj) i x hx).trans (le_self_pow₀ hD1 hk.ne')
  refine (weighted_chain ht (hf i j x hx) (hg j) (fun k hk => hB' k (hk.trans hj) i x hx) hd).trans ?_
  have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.range (l+1)) => show
    0 ≤ (k.factorial:ℝ)*B*D^k by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact h.trans (by dsimp [J]; linarith)

theorem comp_compact {f : I → E (m+1) → X} {g : X → Y} (hf : WindowScaled C f)
    (hg : Velocity.Smooth g) (hC : ∀ i, C i ⊆ half m)
    (K : Set X) (hK : IsCompact K) (hm : ∀ i x, x ∈ C i → f i x ∈ K) :
    WindowScaled C (fun i => g ∘ f i) := by
  apply comp_bounded hf.1 hg hC (fun l => by
    obtain ⟨D,hD,hh⟩ := hf.2 l
    exact ⟨D,hD,fun j _ hj => hh j hj⟩)
  intro l
  have h (j : ℕ) := derivative_bound_compact hK (hg j)
  choose B hB hB' using h
  let J := 1 + ∑ j ∈ Finset.range (l+1), B j
  refine ⟨J,le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hB j),?_⟩
  intro j hj i x hx
  have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.range (l+1)) => hB k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (hB' j _ (hm i x hx)).trans (hh.trans (by dsimp [J]; linarith))

theorem bilinear {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : I → E (m+1) → X} {g : I → E (m+1) → Y}
    [ProperSpace X] [ProperSpace Y]
    (hf : WindowScaled C f) (hg : WindowScaled C g) (hC : ∀ i, C i ⊆ half m)
    (H : X × Y → Z) (hH : Velocity.Smooth H) :
    WindowScaled C (fun i x => H (f i x,g i x)) := by
  obtain ⟨A,_,hA⟩ := hf.norm_bound
  obtain ⟨B,_,hB⟩ := hg.norm_bound
  exact comp_compact (hf.prod hg hC) hH hC
    (Metric.closedBall 0 A ×ˢ Metric.closedBall 0 B)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (fun i x hx => ⟨by simpa using hA i x hx, by simpa using hB i x hx⟩)

end WindowScaled

end BiLipschitzExtension
end

module

public import BiLipschitzExtension.Charts.Differentiation
public import BiLipschitzExtension.Product.Lift
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

abbrev Frame (m : ℕ) := E (m+1) →L[ℝ] E (m+1)

def scaled {m : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E (m+1) → Y) : Prop :=
  allSmooth f (half m) ∧ ∀ l : ℕ, ∃ B : ℝ,
    ∀ u ∈ half m, height u ^ l * ‖iteratedFDeriv ℝ l f u‖ ≤ B

structure Fields (m : ℕ) where
  P : E (m+1) → E (m+1)
  A : E (m+1) → Frame m
  pBound : scaled P
  aBound : scaled A
  lower : ∃ μ : ℝ, 0 < μ ∧ ∀ u ∈ half m, ∀ v, μ * ‖v‖ ≤ ‖A u v‖

variable {m : ℕ}
def jac (F : Fields m) (u : E (m+1)) : Frame m :=
  height u • fderiv ℝ F.P u

def regular (F : Fields m) : Set (E (m+1)) :=
  interior {u | u ∈ half m ∧ jac F u = F.A u}

def column (F : Fields m) (j : Fin (m+1)) (u : E (m+1)) : Prop :=
  jac F u (EuclideanSpace.single j 1) = F.A u (EuclideanSpace.single j 1)

def preserve (F G : Fields m) (e : ℝ) : Prop :=
  Close e (half m) G.P F.P ∧ EqOn G.P F.P (regular F) ∧
    EqOn G.A F.A (regular F) ∧ regular F ⊆ regular G

def strip (m : ℕ) (l h : ℝ) : Set (E (m+1)) :=
  {u | ∃ z : ℤ, l * (2:ℝ)^z < height u ∧ height u < h * (2:ℝ)^z}

theorem isOpen_half (m : ℕ) : IsOpen (half m) :=
  isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).continuous

theorem regular_preserved {F G : Fields m} (hp : EqOn G.P F.P (regular F))
    (ha : EqOn G.A F.A (regular F)) : regular F ⊆ regular G := by
  apply interior_maximal _ isOpen_interior
  intro x hx
  obtain ⟨hx0,hx1⟩ := interior_subset hx
  have hN : ∀ᶠ u in 𝓝 x, u ∈ regular F := isOpen_interior.mem_nhds hx
  have hh : G.P =ᶠ[𝓝 x] F.P := hN.mono hp
  refine ⟨hx0,?_⟩
  calc
    jac G x = jac F x := by simp only [jac,hh.fderiv_eq (𝕜:=ℝ)]
    _ = F.A x := hx1
    _ = G.A x := (ha hx).symm

theorem scaled_bound {m : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E (m+1) → Y} (hf : scaled f) (l : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ l, ∀ u ∈ half m,
      height u ^ j * ‖iteratedFDeriv ℝ j f u‖ ≤ B := by
  classical
  choose B hB using hf.2
  let C := 1 + ∑ j ∈ Finset.range (l+1), |B j|
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨C,hC,?_⟩
  intro j hj u hu
  have h := (Finset.single_le_sum (fun i _ => abs_nonneg (B i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  exact (hB j u hu).trans ((le_abs_self _).trans (h.trans (by dsimp [C]; linarith)))

theorem scaled_add {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : E (m+1) → Y} (hf : scaled f) (hg : scaled g) : scaled (fun x => f x + g x) := by
  refine ⟨fun l => (hf.1 l).add (hg.1 l),?_⟩
  intro l
  obtain ⟨A,hA⟩ := hf.2 l
  obtain ⟨B,hB⟩ := hg.2 l
  refine ⟨A+B,?_⟩
  intro u hu
  have h := (isOpen_half m).mem_nhds hu
  rw [fun_iteratedFDeriv_add_apply ((hf.1 l).contDiffAt h) ((hg.1 l).contDiffAt h)]
  have ht : 0 ≤ height u ^ l := pow_nonneg (le_of_lt hu) _
  calc
    _ ≤ height u ^ l * (‖iteratedFDeriv ℝ l f u‖ + ‖iteratedFDeriv ℝ l g u‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) ht
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hA u hu) (hB u hu)

theorem scaled_smul {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E (m+1) → ℝ} {g : E (m+1) → Y} (hf : scaled f) (hg : scaled g) :
    scaled (fun x => f x • g x) := by
  refine ⟨fun l => (hf.1 l).smul (hg.1 l),?_⟩
  intro l
  obtain ⟨A,hA,hfA⟩ := scaled_bound hf l
  obtain ⟨B,hB,hgB⟩ := scaled_bound hg l
  refine ⟨∑ i ∈ Finset.range (l+1), (l.choose i : ℝ)*A*B,?_⟩
  intro u hu
  have ho := isOpen_half m
  have hn := ho.mem_nhds hu
  have ht : 0 ≤ height u ^ l := pow_nonneg (le_of_lt hu) _
  have h := norm_iteratedFDerivWithin_smul_le (hf.1 l) (hg.1 l)
    ho.uniqueDiffOn hu (n:=l) le_rfl
  have hfg : ContDiffAt ℝ l (fun x => f x • g x) u :=
    ((hf.1 l).smul (hg.1 l)).contDiffAt hn
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn hfg hu] at h
  have hfi : ∀ i, iteratedFDerivWithin ℝ i f (half m) u = iteratedFDeriv ℝ i f u :=
    fun i => iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn ((hf.1 i).contDiffAt hn) hu
  have hgi : ∀ i, iteratedFDerivWithin ℝ i g (half m) u = iteratedFDeriv ℝ i g u :=
    fun i => iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn ((hg.1 i).contDiffAt hn) hu
  simp only [hfi,hgi] at h
  refine (mul_le_mul_of_nonneg_left h ht).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hit := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have heq : height u ^ l * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f u‖ *
        ‖iteratedFDeriv ℝ (l-i) g u‖) =
      (l.choose i : ℝ) * (height u^i*‖iteratedFDeriv ℝ i f u‖) *
        (height u^(l-i)*‖iteratedFDeriv ℝ (l-i) g u‖) := by
    have he : height u ^ i * height u ^ (l-i) = height u ^ l := by
      rw [← pow_add, Nat.add_sub_of_le hit]
    conv_lhs => rw [← he]
    ring
  rw [heq]
  have hgN : 0 ≤ height u ^ (l-i) * ‖iteratedFDeriv ℝ (l-i) g u‖ :=
    mul_nonneg (pow_nonneg (le_of_lt hu) _) (norm_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hfA i hit u hu) (by positivity))
    (hgB (l-i) (Nat.sub_le _ _) u hu) hgN (by positivity)

theorem scaled_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E (m+1) → X}
    {g : X → Y} (hf : scaled f) (hg : Velocity.Smooth g) (K : Set X)
    (hc : IsCompact K) (hK : MapsTo f (half m) K) : scaled (g ∘ f) := by
  refine ⟨fun l => (hg l).comp_contDiffOn (hf.1 l),?_⟩
  intro l
  obtain ⟨A,hA,hfA⟩ := scaled_bound hf l
  have hbound : ∀ i : ℕ, ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ B := by
    intro i
    have hcont := (hg i).continuous_iteratedFDeriv le_rfl
    by_cases hne : K.Nonempty
    · obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hne hcont.norm.continuousOn
      exact ⟨_,fun y hy => hmax hy⟩
    · exact ⟨0, fun x hx => (hne ⟨x,hx⟩).elim⟩
  choose B hB using hbound
  let C := 1 + ∑ i ∈ Finset.range (l+1), |B i|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(l.factorial : ℝ)*C*A^l,?_⟩
  intro u hu
  have ht : 0 < height u := hu
  have ho := isOpen_half m
  have hn := ho.mem_nhds hu
  have hderiv := norm_iteratedFDerivWithin_comp_le (hg l).contDiffOn (hf.1 l)
    (n:=l) le_rfl uniqueDiffOn_univ ho.uniqueDiffOn (mapsTo_univ _ _) hu
    (C:=C) (D:=A/height u)
    (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (l+1)) => abs_nonneg (B j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      exact (hB i _ (hK hu)).trans ((le_abs_self _).trans (hs.trans (by dsimp [C]; linarith))))
    (fun i hi' hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn ((hf.1 i).contDiffAt hn) hu,div_pow,le_div_iff₀ (pow_pos ht _)]
      rw [mul_comm]
      exact (hfA i hi u hu).trans (le_self_pow₀ hA (by omega : i ≠ 0)))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
    (((hg l).comp_contDiffOn (hf.1 l)).contDiffAt hn) hu] at hderiv
  refine (mul_le_mul_of_nonneg_left hderiv (pow_nonneg ht.le _)).trans_eq ?_
  rw [div_pow]
  field_simp

end BiLipschitzExtension
end

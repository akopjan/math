module

public import BiLipschitzExtension.Contracts
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section
noncomputable section
open Set ContractingWith
open scoped NNReal
namespace BiLipschitzExtension

theorem bl_iff {X Y : Type} [MetricSpace X] [MetricSpace Y] (L : ℝ) (hL : 0 ≤ L)
    (f : X → Y) :
    BL L univ f ↔ LipschitzWith L.toNNReal f ∧ AntilipschitzWith L.toNNReal f := by
  rw [lipschitzWith_iff_dist_le_mul, antilipschitzWith_iff_le_mul_dist]
  simp only [BL, mem_univ, true_implies, Pair, Real.coe_toNNReal L hL]
  constructor
  · intro h
    exact ⟨fun x y => (h x y).2, fun x y => (h x y).1⟩
  · rintro ⟨h,g⟩ x y
    exact ⟨g x y, h x y⟩

/-- A globally bi-Lipschitz surjection canonically determines a homeomorphism. -/
def homeomorphOfBL {X Y : Type} [MetricSpace X] [MetricSpace Y] {L : ℝ} (hL : 0 ≤ L)
    {f : X → Y} (hf : BL L univ f) (hs : Function.Surjective f) : X ≃ₜ Y := by
  let hl := (bl_iff L hL f).mp hf
  let e := Equiv.ofBijective f ⟨hl.2.injective,hs⟩
  refine ⟨e,hl.1.continuous,?_⟩
  have hs' : LipschitzWith L.toNNReal e.symm := by
    rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal L hL]
    intro x y
    have hh := (hf (e.symm x) (mem_univ _) (e.symm y) (mem_univ _)).1
    change _ ≤ L * dist (e (e.symm x)) (e (e.symm y)) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  exact hs'.continuous

theorem bl_symm {X Y : Type} [MetricSpace X] [MetricSpace Y] {L : ℝ}
    (T : X ≃ₜ Y) (hT : BL L univ T) : BL L univ T.symm := by
  intro x _ y _
  obtain ⟨a,b⟩ := hT (T.symm x) (mem_univ _) (T.symm y) (mem_univ _)
  exact ⟨by simpa using b, by simpa using a⟩

theorem perturb {n : ℕ} (p : E n → E n)
    (hp : ∀ x y, dist (p x) (p y) ≤ dist x y / 2) :
    ∃ T : E n ≃ₜ E n, BL 2 univ T ∧ ∀ x, T x = x + p x := by
  let g := fun x => x + p x
  have hg : BL 2 univ g := by
    intro x _ y _
    have h := hp x y
    rw [dist_eq_norm, dist_eq_norm] at h
    have ht := norm_add_le (x-y) (p x-p y)
    have ht' := norm_sub_le ((x-y)+(p x-p y)) (p x-p y)
    rw [add_sub_cancel_right] at ht'
    have he : g x - g y = (x-y)+(p x-p y) := by dsimp [g]; abel
    unfold Pair
    rw [dist_eq_norm, dist_eq_norm, he]
    constructor <;> linarith [norm_nonneg (x-y)]
  have hs : Function.Surjective g := by
    intro y
    let f := fun x => y - p x
    have hf : ContractingWith (1/2 : ℝ≥0) f := by
      refine ⟨by norm_num, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro x z
      have he : dist (f x) (f z) = dist (p x) (p z) := by
        simp only [f, dist_eq_norm]
        rw [show (y - p x) - (y - p z) = -(p x - p z) by abel, norm_neg]
      rw [he]
      convert hp x z using 1
      norm_num [div_eq_mul_inv, mul_comm]
    refine ⟨fixedPoint f hf,?_⟩
    have h := hf.fixedPoint_isFixedPt.eq
    change y - p (fixedPoint f hf) = fixedPoint f hf at h
    change fixedPoint f hf + p (fixedPoint f hf) = y
    exact (eq_add_of_sub_eq h).symm
  exact ⟨homeomorphOfBL (by norm_num) hg hs, hg, fun _ => rfl⟩

end BiLipschitzExtension
end

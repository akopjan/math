module

public import AntiDurer.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

/-!
# Facet incidence in three dimensions

Two distinct points lie on at most two distinct facets of a convex polyhedron.
The proof uses only supporting functionals and finite-dimensional linear algebra.
-/

namespace AntiDurer

open FlatDurer

private theorem opposite_coefficients {a b x y : ℝ} (hx : x < 0) (hy : y ≤ 0)
    (ha : a ≠ 0) (heq : a * x + b * y = 0) : a * b < 0 := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · have hax : 0 < a * x := mul_pos_of_neg_of_neg ha hx
    have hby : b * y < 0 := by linarith
    have hb : 0 < b := by
      by_contra hb
      have hb' : b ≤ 0 := le_of_not_gt hb
      have := mul_nonneg_of_nonpos_of_nonpos hb' hy
      linarith
    exact mul_neg_of_neg_of_pos ha hb
  · have hax : a * x < 0 := mul_neg_of_pos_of_neg ha hx
    have hby : 0 < b * y := by linarith
    have hb : b < 0 := by
      by_contra hb
      have hb' : 0 ≤ b := le_of_not_gt hb
      have := mul_nonpos_of_nonneg_of_nonpos hb' hy
      linarith
    exact mul_neg_of_pos_of_neg ha hb

private theorem first_coefficient_zero {α : Type*} (f g h : α → ℝ) (a b c : ℝ)
    (hrel : ∀ x, a * f x + b * g x + c * h x = 0)
    (hfg : ∃ x, f x = 0 ∧ g x < 0 ∧ h x ≤ 0)
    (hgf : ∃ x, g x = 0 ∧ f x < 0 ∧ h x ≤ 0)
    (hhf : ∃ x, h x = 0 ∧ f x < 0 ∧ g x ≤ 0) : a = 0 := by
  by_contra ha
  obtain ⟨x, hgx, hfx, hhx⟩ := hgf
  have hac : a * c < 0 := opposite_coefficients hfx hhx ha (by
    have := hrel x
    rw [hgx, mul_zero, add_zero] at this
    exact this)
  obtain ⟨y, hhy, hfy, hgy⟩ := hhf
  have hab : a * b < 0 := opposite_coefficients hfy hgy ha (by
    have := hrel y
    rw [hhy, mul_zero, add_zero] at this
    exact this)
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at hab
    exact (lt_irrefl 0) hab
  obtain ⟨z, hfz, hgz, hhz⟩ := hfg
  have hbc : b * c < 0 := opposite_coefficients hgz hhz hb (by
    have := hrel z
    rw [hfz, mul_zero, zero_add] at this
    exact this)
  rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases mul_neg_iff.mp hac with ⟨ha', hc⟩ | ⟨ha', hc⟩
  · exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hb.le hc.le)) hbc
  · linarith
  · linarith
  · exact (not_lt_of_ge (mul_nonneg hb.le hc.le)) hbc

/-- Three distinct facets through one point have linearly independent supporting normals. -/
theorem facet_normals_independent {S : Finset E3} (F : Fin 3 → Finset E3)
    (hF : ∀ i, IsFacet S (F i)) (hinj : Function.Injective F)
    (n : Fin 3 → E3) (b : Fin 3 → ℝ)
    (hon : ∀ i, ∀ x ∈ F i, inner ℝ (n i) x = b i)
    (hlt : ∀ i, ∀ x ∈ S, x ∉ F i → inner ℝ (n i) x < b i)
    {p : E3} (hp : ∀ i, p ∈ F i) : LinearIndependent ℝ n := by
  classical
  let val (i : Fin 3) (x : {x // x ∈ S}) : ℝ := inner ℝ (n i) (x.1 - p)
  have vle : ∀ i x, val i x ≤ 0 := by
    intro i x
    dsimp [val]
    rw [inner_sub_right, hon i p (hp i)]
    have := supported_le (hon i) (hlt i) x.1 x.2
    linarith
  have vz : ∀ i (x : {x // x ∈ S}), x.1 ∈ F i → val i x = 0 := by
    intro i x hx
    dsimp [val]
    rw [inner_sub_right, hon i x.1 hx, hon i p (hp i), sub_self]
  have vlt : ∀ i (x : {x // x ∈ S}), x.1 ∉ F i → val i x < 0 := by
    intro i x hx
    dsimp [val]
    rw [inner_sub_right, hon i p (hp i)]
    exact sub_neg.mpr (hlt i x.1 x.2 hx)
  have witness : ∀ i j k : Fin 3, i ≠ j →
      ∃ x : {x // x ∈ S}, val i x = 0 ∧ val j x < 0 ∧ val k x ≤ 0 := by
    intro i j k hij
    have hnot : ¬ F i ⊆ F j := by
      intro hsub
      exact hij (hinj (facet_eq_of_subset (hF i) (hF j) hsub))
    obtain ⟨x, hx, hxj⟩ := Finset.not_subset.mp hnot
    let y : {x // x ∈ S} := ⟨x, facet_subset (hF i) hx⟩
    exact ⟨y, vz i y hx, vlt j y hxj, vle k y⟩
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hrel : ∀ x, a 0 * val 0 x + a 1 * val 1 x + a 2 * val 2 x = 0 := by
    intro x
    have h := congrArg (fun v : E3 => inner ℝ v (x.1 - p)) ha
    simpa [sum_inner, inner_add_left, real_inner_smul_left, Fin.sum_univ_three, val] using h
  have h0 : a 0 = 0 := first_coefficient_zero (val 0) (val 1) (val 2) (a 0) (a 1) (a 2)
    hrel (witness 0 1 2 (by decide)) (witness 1 0 2 (by decide))
    (witness 2 0 1 (by decide))
  have h1 : a 1 = 0 := first_coefficient_zero (val 1) (val 0) (val 2) (a 1) (a 0) (a 2)
    (fun x => by linarith [hrel x]) (witness 1 0 2 (by decide))
    (witness 0 1 2 (by decide)) (witness 2 1 0 (by decide))
  have h2 : a 2 = 0 := first_coefficient_zero (val 2) (val 0) (val 1) (a 2) (a 0) (a 1)
    (fun x => by linarith [hrel x]) (witness 2 0 1 (by decide))
    (witness 0 2 1 (by decide)) (witness 1 2 0 (by decide))
  fin_cases i <;> assumption

/-- Three distinct facets cannot have two distinct points in common. -/
theorem no_three_facets_through_pair {S : Finset E3} (F : Fin 3 → Finset E3)
    (hF : ∀ i, IsFacet S (F i)) (hinj : Function.Injective F)
    {p q : E3} (hpq : p ≠ q) (hp : ∀ i, p ∈ F i) (hq : ∀ i, q ∈ F i) : False := by
  classical
  choose n b hon hlt using fun i => (hF i).1.2.2
  have hlin := facet_normals_independent F hF hinj n b hon hlt hp
  let L : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun v => inner ℝ (q - p) v
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := fun c x => by simp [real_inner_smul_right] }
  have hn : ∀ i, n i ∈ LinearMap.ker L := by
    intro i
    change inner ℝ (q - p) (n i) = 0
    rw [real_inner_comm, inner_sub_right, hon i q (hq i), hon i p (hp i), sub_self]
  have hspan : Submodule.span ℝ (Set.range n) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hn i
  have htop : Submodule.span ℝ (Set.range n) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank (by simp [E3])
  rw [htop] at hspan
  have hzero : inner ℝ (q - p) (q - p) = 0 :=
    hspan (show q - p ∈ (⊤ : Submodule ℝ E3) from Submodule.mem_top)
  have hqp : q - p = 0 := (inner_self_eq_zero.mp hzero)
  exact hpq (sub_eq_zero.mp hqp).symm

/-- The number of facets containing a prescribed pair of distinct points is at most two. -/
theorem facets_through_pair_card_le_two (S : Finset E3) {p q : E3} (hpq : p ≠ q) :
    ((facets S).filter fun F => p ∈ F ∧ q ∈ F).card ≤ 2 := by
  classical
  by_contra h
  have hlt : 2 < ((facets S).filter fun F => p ∈ F ∧ q ∈ F).card := by omega
  obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := Finset.two_lt_card.mp hlt
  obtain ⟨hA, hpA, hqA⟩ := Finset.mem_filter.mp hA
  obtain ⟨hB, hpB, hqB⟩ := Finset.mem_filter.mp hB
  obtain ⟨hC, hpC, hqC⟩ := Finset.mem_filter.mp hC
  apply no_three_facets_through_pair ![A, B, C]
      (fun i => by
        fin_cases i
        · exact mem_facets.mp hA
        · exact mem_facets.mp hB
        · exact mem_facets.mp hC)
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all)
      hpq
  · intro i
    fin_cases i <;> simp_all
  · intro i
    fin_cases i <;> simp_all

/-- A proper supported face containing three noncollinear points is a facet. -/
theorem isFacet_of_supported_independent {S F : Finset E3}
    (hF : Supported S F) (hproper : F ≠ S) {p q r : E3}
    (hp : p ∈ F) (hq : q ∈ F) (hr : r ∈ F)
    (hind : LinearIndependent ℝ ![q - p, r - p]) : IsFacet S F := by
  classical
  refine ⟨hF, hproper, ?_⟩
  intro G hG hGproper hFG
  obtain ⟨_, hFS, nF, bF, honF, hltF⟩ := hF
  obtain ⟨_, hGS, nG, bG, honG, hltG⟩ := hG
  let LF : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ nF x
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := fun a x => by simp [real_inner_smul_right] }
  let LG : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ nG x
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := fun a x => by simp [real_inner_smul_right] }
  let B : Submodule ℝ E3 := Submodule.span ℝ (Set.range ![q - p, r - p])
  have hBF : B ≤ LinearMap.ker LF := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change inner ℝ nF (q - p) = 0
      rw [inner_sub_right, honF q hq, honF p hp, sub_self]
    · change inner ℝ nF (r - p) = 0
      rw [inner_sub_right, honF r hr, honF p hp, sub_self]
  have hBG : B ≤ LinearMap.ker LG := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change inner ℝ nG (q - p) = 0
      rw [inner_sub_right, honG q (hFG hq), honG p (hFG hp), sub_self]
    · change inner ℝ nG (r - p) = 0
      rw [inner_sub_right, honG r (hFG hr), honG p (hFG hp), sub_self]
  have hLG : LG ≠ 0 := by
    intro hzero
    have hnot : ¬ S ⊆ G := fun h => hGproper (Finset.Subset.antisymm hGS h)
    obtain ⟨x, hx, hxG⟩ := Finset.not_subset.mp hnot
    have h := congrArg (fun L : E3 →ₗ[ℝ] ℝ => L (x - p)) hzero
    change inner ℝ nG (x - p) = 0 at h
    rw [inner_sub_right, honG p (hFG hp)] at h
    have := hltG x hx hxG
    linarith
  have hdimB : Module.finrank ℝ B = 2 := by
    simpa [B] using finrank_span_eq_card hind
  have hdimG : Module.finrank ℝ (LinearMap.ker LG) = 2 := by
    have hE3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hLG
    rw [hE3] at hdim
    omega
  have heq : B = LinearMap.ker LG :=
    Submodule.eq_of_le_of_finrank_eq hBG (hdimB.trans hdimG.symm)
  apply Finset.Subset.antisymm hFG
  intro x hx
  have hxG : x - p ∈ LinearMap.ker LG := by
    change inner ℝ nG (x - p) = 0
    rw [inner_sub_right, honG x hx, honG p (hFG hp), sub_self]
  have hxF := hBF (heq.symm ▸ hxG)
  change inner ℝ nF (x - p) = 0 at hxF
  rw [inner_sub_right, honF p hp] at hxF
  by_contra hxnot
  have := hltF x (hGS hx) hxnot
  linarith

end AntiDurer

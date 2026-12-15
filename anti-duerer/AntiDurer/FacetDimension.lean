module

public import AntiDurer.FacetGeometry
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

/-! # Maximal proper supported faces of a full-dimensional finite hull are two-dimensional -/

namespace AntiDurer

open FlatDurer

theorem exists_inner_sub_ne_zero {S : Finset E3} (hS : IsPolyhedron S)
    {p n : E3} (hp : p ∈ S) (hn : n ≠ 0) :
    ∃ x ∈ S, inner ℝ n (x - p) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  let L : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ n x
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := fun c x => by simp [real_inner_smul_right] }
  have hspan : Submodule.span ℝ ((fun x : E3 => x - p) '' (S : Set E3)) = ⊤ := by
    have hv : vectorSpan ℝ (S : Set E3) = ⊤ := by
      rw [← direction_affineSpan,
      affineSpan_eq_top_of_nonempty_interior hS, AffineSubspace.direction_top]
    simpa only [vsub_eq_sub] using (vectorSpan_eq_span_vsub_set_right ℝ hp).symm.trans hv
  have hker : Submodule.span ℝ ((fun x : E3 => x - p) '' (S : Set E3)) ≤
      LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro y ⟨x, hx, rfl⟩
    exact h x hx
  have hz : inner ℝ n n = 0 := hker (hspan.symm ▸ (Submodule.mem_top : n ∈ (⊤ : Submodule ℝ E3)))
  exact hn (inner_self_eq_zero.mp hz)

/-- Tilting a supporting normal until the first additional contact enlarges its face. -/
theorem exists_larger_supported_of_variation
    {S F : Finset E3} (hS : IsPolyhedron S) (hFS : F ⊆ S)
    {p n : E3} {b : ℝ} (hp : p ∈ F)
    (hon : ∀ x ∈ F, inner ℝ n x = b)
    (hlt : ∀ x ∈ S, x ∉ F → inner ℝ n x < b)
    (w : E3)
    (hwF : ∀ x ∈ F, inner ℝ w (x - p) = 0)
    (hwn : ∀ t : ℝ, n + t • w ≠ 0)
    (hwpos : ∃ x ∈ S, 0 < inner ℝ w (x - p)) :
    ∃ G : Finset E3, Supported S G ∧ G ≠ S ∧ F ⊆ G ∧ G ≠ F := by
  classical
  let A : Finset E3 := S.filter fun x => 0 < inner ℝ w (x - p)
  have hA : A.Nonempty := by
    obtain ⟨x, hx, hpos⟩ := hwpos
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hpos⟩⟩
  let ratio (x : E3) : ℝ := (b - inner ℝ n x) / inner ℝ w (x - p)
  obtain ⟨y, hyA, hmin⟩ := A.exists_min_image ratio hA
  have hyS : y ∈ S := (Finset.mem_filter.mp hyA).1
  have hypos : 0 < inner ℝ w (y - p) := (Finset.mem_filter.mp hyA).2
  have hynot : y ∉ F := by
    intro hy
    rw [hwF y hy] at hypos
    exact lt_irrefl _ hypos
  let t : ℝ := ratio y
  have ht : 0 < t := div_pos (sub_pos.mpr (hlt y hyS hynot)) hypos
  let n' : E3 := n + t • w
  have hn' : n' ≠ 0 := hwn t
  have hshift (x : E3) : inner ℝ n (x - p) = inner ℝ n x - b := by
    rw [inner_sub_right, hon p hp]
  have hnew (x : E3) : inner ℝ n' (x - p) =
      inner ℝ n x - b + t * inner ℝ w (x - p) := by
    simp only [n', inner_add_left, real_inner_smul_left, hshift]
  have hnew_le : ∀ x ∈ S, inner ℝ n' (x - p) ≤ 0 := by
    intro x hx
    rw [hnew]
    by_cases hxpos : 0 < inner ℝ w (x - p)
    · have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx, hxpos⟩
      have htmul : t * inner ℝ w (x - p) ≤ b - inner ℝ n x :=
        (le_div_iff₀ hxpos).mp (hmin x hxA)
      linarith
    · have hterm : t * inner ℝ w (x - p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hxpos)
      have hbase := supported_le hon hlt x hx
      linarith
  have hnew_zero : ∀ x ∈ F, inner ℝ n' (x - p) = 0 := by
    intro x hx
    rw [hnew, hon x hx, hwF x hx]
    ring
  have hyzero : inner ℝ n' (y - p) = 0 := by
    rw [hnew]
    have hty : t * inner ℝ w (y - p) = b - inner ℝ n y :=
      div_mul_cancel₀ _ hypos.ne'
    linarith
  let G : Finset E3 := S.filter fun x => inner ℝ n' (x - p) = 0
  have hFG : F ⊆ G := fun x hx => Finset.mem_filter.mpr ⟨hFS hx, hnew_zero x hx⟩
  have hGproper : G ≠ S := by
    intro heq
    obtain ⟨x, hx, hxn⟩ := exists_inner_sub_ne_zero hS (hFS hp) hn'
    have hxG : x ∈ G := heq.symm ▸ hx
    exact hxn (Finset.mem_filter.mp hxG).2
  refine ⟨G, ⟨⟨p, hFG hp⟩, Finset.filter_subset _ _, n', inner ℝ n' p, ?_, ?_⟩,
    hGproper, hFG, ?_⟩
  · intro x hx
    have hzero := (Finset.mem_filter.mp hx).2
    rw [inner_sub_right] at hzero
    exact sub_eq_zero.mp hzero
  · intro x hx hxG
    have hne : inner ℝ n' (x - p) ≠ 0 :=
      fun hz => hxG (Finset.mem_filter.mpr ⟨hx, hz⟩)
    have hneg := lt_of_le_of_ne (hnew_le x hx) hne
    rwa [inner_sub_right, sub_neg] at hneg
  · intro heq
    have hyG : y ∈ G := Finset.mem_filter.mpr ⟨hyS, hyzero⟩
    exact hynot (heq ▸ hyG)

/-- A maximal proper exposed face of a full-dimensional finite hull has dimension two. -/
theorem facet_vectorSpan_finrank {S F : Finset E3}
    (hS : IsPolyhedron S) (hF : IsFacet S F) :
    Module.finrank ℝ (vectorSpan ℝ (F : Set E3)) = 2 := by
  classical
  obtain ⟨hne, hFS, n, b, hon, hlt⟩ := hF.1
  obtain ⟨p, hp⟩ := hne
  have hn : n ≠ 0 := by
    intro hn
    have hnot : ¬ S ⊆ F := fun h => hF.2.1 (Finset.Subset.antisymm hFS h)
    obtain ⟨x, hxS, hxF⟩ := Finset.not_subset.mp hnot
    have h₀ := hon p hp
    have h₁ := hlt x hxS hxF
    simp only [hn, inner_zero_left] at h₀ h₁
    linarith
  let U : Submodule ℝ E3 := vectorSpan ℝ (F : Set E3)
  let L : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ n x
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := fun c x => by simp [real_inner_smul_right] }
  have hspanF : U = Submodule.span ℝ ((fun x : E3 => x - p) '' (F : Set E3)) := by
    simpa only [U, vsub_eq_sub] using vectorSpan_eq_span_vsub_set_right ℝ hp
  have hUL : U ≤ LinearMap.ker L := by
    rw [hspanF]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change inner ℝ n (x - p) = 0
    rw [inner_sub_right, hon x hx, hon p hp, sub_self]
  have hL : L ≠ 0 := by
    intro hL
    have hzero := congrArg (fun f : E3 →ₗ[ℝ] ℝ => f n) hL
    change inner ℝ n n = 0 at hzero
    exact hn (inner_self_eq_zero.mp hzero)
  have hdimKer : Module.finrank ℝ (LinearMap.ker L) = 2 := by
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hL
    have hE3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hE3] at hdim
    omega
  have hdimU : Module.finrank ℝ U ≤ 2 := (Submodule.finrank_mono hUL).trans_eq hdimKer
  change Module.finrank ℝ U = 2
  by_contra hdim
  have hdimO : 1 < Module.finrank ℝ Uᗮ := by
    have hsum := U.finrank_add_finrank_orthogonal
    have hE3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hE3] at hsum
    omega
  have hnO : n ∈ Uᗮ := (U.mem_orthogonal' n).mpr fun x hx => hUL hx
  have hnO0 : (⟨n, hnO⟩ : Uᗮ) ≠ 0 := by
    intro h
    exact hn (congrArg Subtype.val h)
  obtain ⟨m, hpair⟩ := exists_linearIndependent_pair_of_one_lt_finrank hdimO hnO0
  have hlin : LinearIndependent ℝ ![n, (m : E3)] := by
    have h := hpair.map_injOn Uᗮ.subtype (fun x y _ _ h => Subtype.ext h)
    convert h using 1
    funext i
    fin_cases i <;> rfl
  have hm0 : (m : E3) ≠ 0 := (linearIndependent_fin2.mp hlin).1
  have hmF : ∀ x ∈ F, inner ℝ (m : E3) (x - p) = 0 := by
    intro x hx
    have hxU : x - p ∈ U := by
      rw [hspanF]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal hxU m.property
  have impossible (w : E3) (hlinw : LinearIndependent ℝ ![n, w])
      (hwF : ∀ x ∈ F, inner ℝ w (x - p) = 0)
      (hwpos : ∃ x ∈ S, 0 < inner ℝ w (x - p)) : False := by
    have hwn : ∀ t : ℝ, n + t • w ≠ 0 := by
      intro t heq
      have hz := ((LinearIndependent.pair_iff.mp hlinw) 1 t (by simpa using heq)).1
      norm_num at hz
    obtain ⟨G, hG, hGproper, hFG, hGF⟩ :=
      exists_larger_supported_of_variation hS hFS hp hon hlt w hwF hwn hwpos
    exact hGF (hF.2.2 G hG hGproper hFG).symm
  obtain ⟨x, hx, hxne⟩ := exists_inner_sub_ne_zero hS (hFS hp) hm0
  rcases lt_or_gt_of_ne hxne with hxneg | hxpos
  · apply impossible (-(m : E3)) (by simpa using hlin)
    · intro y hy
      rw [inner_neg_left, hmF y hy, neg_zero]
    · exact ⟨x, hx, by simpa only [inner_neg_left] using neg_pos.mpr hxneg⟩
  · exact impossible (m : E3) hlin hmF ⟨x, hx, hxpos⟩

theorem facet_direction_finrank {S F : Finset E3}
    (hS : IsPolyhedron S) (hF : IsFacet S F) :
    Module.finrank ℝ (affineSpan ℝ (F : Set E3)).direction = 2 := by
  rw [direction_affineSpan]
  exact facet_vectorSpan_finrank hS hF

/-- Every facet contains three noncollinear generators. -/
theorem facet_has_independent_pair {S F : Finset E3}
    (hS : IsPolyhedron S) (hF : IsFacet S F) :
    ∃ p ∈ F, ∃ q ∈ F, ∃ r ∈ F, LinearIndependent ℝ ![q - p, r - p] := by
  classical
  obtain ⟨p, hp⟩ := hF.1.1
  have hdim := facet_vectorSpan_finrank hS hF
  have hspan : vectorSpan ℝ (F : Set E3) =
      Submodule.span ℝ ((fun x : E3 => x - p) '' (F : Set E3)) := by
    simpa only [vsub_eq_sub] using vectorSpan_eq_span_vsub_set_right ℝ hp
  have hq : ∃ q ∈ F, q - p ≠ 0 := by
    by_contra hq
    push Not at hq
    have hbot : vectorSpan ℝ (F : Set E3) = ⊥ := by
      apply le_antisymm ?_ bot_le
      rw [hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact hq x hx
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨q, hqF, hqp⟩ := hq
  have hr : ∃ r ∈ F, r - p ∉ Submodule.span ℝ ({q - p} : Set E3) := by
    by_contra hr
    push Not at hr
    have hle : vectorSpan ℝ (F : Set E3) ≤ Submodule.span ℝ ({q - p} : Set E3) := by
      rw [hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact hr x hx
    have hbound := Submodule.finrank_mono hle
    rw [hdim, finrank_span_singleton hqp] at hbound
    omega
  obtain ⟨r, hrF, hrline⟩ := hr
  refine ⟨p, hp, r, hrF, q, hqF, linearIndependent_fin2.mpr ⟨hqp, ?_⟩⟩
  intro a ha
  exact hrline (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)

end AntiDurer

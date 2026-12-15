module

public import FlatDurer.AllAxes.Linear

public section

/-!
# AllAxes: a polytope given by an explicit list of strict faces

`StrictFaces S 𝓕 nrm off` says that every `F ∈ 𝓕` is a triangle of points of `S` lying on the
plane `⟪nrm F, x⟫ = off F`, with all other points of `S` strictly on the side `< off F`.
If moreover the convex hull of `S` is the intersection of the half-spaces of the faces of `𝓕`
(an "H = V" statement, proved for the explicit polyhedron by the pencil argument), then

* every frontier point of the hull lies in the convex hull of a face of `𝓕`;
* every face of `S` in the sense of the Challenge belongs to `𝓕`, so `faces S = 𝓕`;
* a point strictly inside all half-spaces is an interior point;
* a point that is the unique maximizer of a linear functional on `S` is an extreme point.
-/

namespace FlatDurer
namespace AllAxes

open Set

/-- Explicit strict faces. -/
structure StrictFaces (S : Finset E3) (𝓕 : Finset (Finset E3)) (nrm : Finset E3 → E3)
    (off : Finset E3 → ℝ) : Prop where
  sub : ∀ F ∈ 𝓕, F ⊆ S
  card : ∀ F ∈ 𝓕, F.card = 3
  on : ∀ F ∈ 𝓕, ∀ p ∈ F, inner ℝ (nrm F) p = off F
  lt : ∀ F ∈ 𝓕, ∀ p ∈ S, p ∉ F → inner ℝ (nrm F) p < off F

theorem isLinearMap_inner (n : E3) : IsLinearMap ℝ (fun y : E3 => inner ℝ n y) :=
  ⟨fun x y => inner_add_right n x y, fun c x => real_inner_smul_right n x c⟩

theorem continuous_inner_left (n : E3) : Continuous (fun y : E3 => inner ℝ n y) :=
  Continuous.inner (𝕜 := ℝ) continuous_const continuous_id

theorem convex_halfspace (n : E3) (b : ℝ) : Convex ℝ {y : E3 | inner ℝ n y ≤ b} :=
  convex_halfSpace_le (isLinearMap_inner n) b

/-- If all points of `S` satisfy `⟪n, ·⟫ ≤ b`, so does the convex hull. -/
theorem hull_le {S : Finset E3} {n : E3} {b : ℝ} (h : ∀ q ∈ S, inner ℝ n q ≤ b) :
    ∀ y ∈ convexHull ℝ (S : Set E3), inner ℝ n y ≤ b := by
  intro y hy
  have : convexHull ℝ (S : Set E3) ⊆ {y : E3 | inner ℝ n y ≤ b} :=
    convexHull_min (fun q hq => h q hq) (convex_halfspace n b)
  exact this hy

/-- Weights of a convex combination lying on a supporting plane vanish off the plane. -/
theorem weight_zero_of_lt {S : Finset E3} {w : E3 → ℝ} (hw0 : ∀ q ∈ S, 0 ≤ w q)
    (hw1 : ∑ q ∈ S, w q = 1) {n : E3} {b : ℝ} (hle : ∀ q ∈ S, inner ℝ n q ≤ b)
    (hy : inner ℝ n (∑ q ∈ S, w q • q) = b) : ∀ q ∈ S, inner ℝ n q < b → w q = 0 := by
  have hsum : ∑ q ∈ S, w q * (b - inner ℝ n q) = 0 := by
    have e1 : ∑ q ∈ S, w q * (b - inner ℝ n q) =
        b * ∑ q ∈ S, w q - ∑ q ∈ S, w q * inner ℝ n q := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    have e2 : inner ℝ n (∑ q ∈ S, w q • q) = ∑ q ∈ S, w q * inner ℝ n q := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [real_inner_smul_right]
    rw [e1, hw1, ← e2, hy]; ring
  have hnn : ∀ q ∈ S, 0 ≤ w q * (b - inner ℝ n q) := fun q hq =>
    mul_nonneg (hw0 q hq) (by linarith [hle q hq])
  intro q hq hlt
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum q hq
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (by linarith)

/-- A point of the hull on the plane of a strict face lies in the hull of that face. -/
theorem mem_hull_face_of_on {S : Finset E3} {F : Finset E3} (hFS : F ⊆ S) {n : E3} {b : ℝ}
    (hle : ∀ q ∈ S, inner ℝ n q ≤ b) (hlt : ∀ q ∈ S, q ∉ F → inner ℝ n q < b)
    {y : E3} (hy : y ∈ convexHull ℝ (S : Set E3)) (hyb : inner ℝ n y = b) :
    y ∈ convexHull ℝ (F : Set E3) := by
  classical
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
  have hz : ∀ q ∈ S, q ∉ F → w q = 0 := fun q hq hqF =>
    weight_zero_of_lt hw0 hw1 hle hyb q hq (hlt q hq hqF)
  rw [Finset.mem_convexHull']
  refine ⟨w, fun q hq => hw0 q (hFS hq), ?_, ?_⟩
  · rw [← hw1]
    exact Finset.sum_subset hFS (fun q hq hqF => hz q hq hqF)
  · exact Finset.sum_subset hFS (fun q hq hqF => by rw [hz q hq hqF, zero_smul])

/-- A unique maximizer of a linear functional on `S` is an extreme point of the hull. -/
theorem mem_extremePoints_of_functional {S : Finset E3} {p : E3} (hp : p ∈ S) (n : E3) (b : ℝ)
    (hpb : inner ℝ n p = b) (hlt : ∀ q ∈ S, q ≠ p → inner ℝ n q < b) :
    p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ := by
  classical
  have hle : ∀ q ∈ S, inner ℝ n q ≤ b := fun q hq => by
    by_cases h : q = p
    · rw [h, hpb]
    · exact (hlt q hq h).le
  have key : ∀ y ∈ convexHull ℝ (S : Set E3), inner ℝ n y = b → y = p := by
    intro y hy hyb
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
    have hz : ∀ q ∈ S, q ≠ p → w q = 0 := fun q hq hqp =>
      weight_zero_of_lt hw0 hw1 hle hyb q hq (hlt q hq hqp)
    have hwp : w p = 1 := by
      rw [← hw1, Finset.sum_eq_single p (fun q hq hqp => hz q hq hqp) (fun h => absurd hp h)]
    rw [Finset.sum_eq_single p (fun q hq hqp => by rw [hz q hq hqp, zero_smul])
      (fun h => absurd hp h), hwp, one_smul]
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ hp, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨a, c, ha, hc, hac, hpx⟩ := hseg
  have h1 := hull_le hle x₁ hx₁
  have h2 := hull_le hle x₂ hx₂
  have hsum : a * inner ℝ n x₁ + c * inner ℝ n x₂ = b := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hpx, hpb]
  have t1 : 0 ≤ a * (b - inner ℝ n x₁) := mul_nonneg ha.le (by linarith)
  have t2 : 0 ≤ c * (b - inner ℝ n x₂) := mul_nonneg hc.le (by linarith)
  have t0 : a * (b - inner ℝ n x₁) + c * (b - inner ℝ n x₂) = 0 := by
    have : a * b + c * b = b := by rw [← add_mul, hac, one_mul]
    linarith
  have z1 : a * (b - inner ℝ n x₁) = 0 := by linarith
  have z2 : c * (b - inner ℝ n x₂) = 0 := by linarith
  have e1 : inner ℝ n x₁ = b := by
    rcases mul_eq_zero.1 z1 with h | h
    · exact absurd h ha.ne'
    · linarith
  have e2 : inner ℝ n x₂ = b := by
    rcases mul_eq_zero.1 z2 with h | h
    · exact absurd h hc.ne'
    · linarith
  exact ⟨key x₁ hx₁ e1, key x₂ hx₂ e2⟩

/-- A point strictly inside every face half-space is interior, given `H = V`. -/
theorem interior_nonempty_of_strict {S : Finset E3} {𝓕 : Finset (Finset E3)} {nrm : Finset E3 → E3}
    {off : Finset E3 → ℝ}
    (hHV : ∀ y, (∀ F ∈ 𝓕, inner ℝ (nrm F) y ≤ off F) → y ∈ convexHull ℝ (S : Set E3))
    {y₀ : E3} (hy₀ : ∀ F ∈ 𝓕, inner ℝ (nrm F) y₀ < off F) :
    (interior (convexHull ℝ (S : Set E3))).Nonempty := by
  refine ⟨y₀, ?_⟩
  let U : Set E3 := ⋂ F ∈ 𝓕, {y : E3 | inner ℝ (nrm F) y < off F}
  have hU : IsOpen U := isOpen_biInter_finset fun F _ =>
    isOpen_lt (continuous_inner_left _) continuous_const
  have hUK : U ⊆ convexHull ℝ (S : Set E3) := by
    intro y hy
    apply hHV y
    intro F hF
    have := Set.mem_iInter₂.1 hy F hF
    exact le_of_lt this
  exact interior_maximal hUK hU (Set.mem_iInter₂.2 fun F hF => hy₀ F hF)


/-- The centroid of `S` is strictly inside every strict face half-space, as soon as the face misses a
point of `S`. -/
theorem inner_centroid_lt {S F : Finset E3} {n : E3} {b : ℝ} (hFS : F ⊆ S)
    (hon : ∀ p ∈ F, inner ℝ n p = b) (hlt : ∀ p ∈ S, p ∉ F → inner ℝ n p < b)
    (hex : ∃ q ∈ S, q ∉ F) :
    inner ℝ n (((S.card : ℝ)⁻¹) • ∑ p ∈ S, p) < b := by
  classical
  obtain ⟨q, hqS, hqF⟩ := hex
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨q, hqS⟩
  have hle : ∀ p ∈ S, inner ℝ n p ≤ b := fun p hp => by
    by_cases h : p ∈ F
    · exact (hon p h).le
    · exact (hlt p hp h).le
  have hsum : ∑ p ∈ S, inner ℝ n p < ∑ p ∈ S, b :=
    Finset.sum_lt_sum hle ⟨q, hqS, hlt q hqS hqF⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [real_inner_smul_right, inner_sum]
  rw [inv_mul_lt_iff₀ hcard]
  linarith

section
variable {S : Finset E3} {𝓕 : Finset (Finset E3)} {nrm : Finset E3 → E3} {off : Finset E3 → ℝ}

/-- Every frontier point of the hull lies on a listed face. -/
theorem frontier_subset_faces (hSF : StrictFaces S 𝓕 nrm off)
    (hHV : ∀ y, (∀ F ∈ 𝓕, inner ℝ (nrm F) y ≤ off F) → y ∈ convexHull ℝ (S : Set E3)) :
    ∀ x ∈ frontier (convexHull ℝ (S : Set E3)), ∃ F ∈ 𝓕, x ∈ convexHull ℝ (F : Set E3) := by
  classical
  intro x hx
  have hclosed : IsClosed (convexHull ℝ (S : Set E3)) := Set.Finite.isClosed_convexHull (𝕜 := ℝ) S.finite_toSet
  have hxK : x ∈ convexHull ℝ (S : Set E3) := by
    have := frontier_subset_closure hx
    rwa [hclosed.closure_eq] at this
  have hle : ∀ F ∈ 𝓕, ∀ q ∈ S, inner ℝ (nrm F) q ≤ off F := fun F hF q hq => by
    by_cases h : q ∈ F
    · exact (hSF.on F hF q h).le
    · exact (hSF.lt F hF q hq h).le
  by_contra hno
  push Not at hno
  have hstrict : ∀ F ∈ 𝓕, inner ℝ (nrm F) x < off F := by
    intro F hF
    rcases lt_or_eq_of_le (hull_le (hle F hF) x hxK) with h | h
    · exact h
    · exact absurd (mem_hull_face_of_on (hSF.sub F hF) (hle F hF)
        (fun q hq hqF => hSF.lt F hF q hq hqF) hxK h) (hno F hF)
  let U : Set E3 := ⋂ F ∈ 𝓕, {y : E3 | inner ℝ (nrm F) y < off F}
  have hU : IsOpen U := isOpen_biInter_finset fun F _ =>
    isOpen_lt (continuous_inner_left _) continuous_const
  have hUK : U ⊆ convexHull ℝ (S : Set E3) := by
    intro y hy
    apply hHV y
    intro F hF
    exact le_of_lt (Set.mem_iInter₂.1 hy F hF)
  have hxint : x ∈ interior (convexHull ℝ (S : Set E3)) :=
    interior_maximal hUK hU (Set.mem_iInter₂.2 fun F hF => hstrict F hF)
  exact hx.2 hxint

/-- Every face of `S` (Challenge sense) is listed. -/
theorem mem_of_isFace (hSF : StrictFaces S 𝓕 nrm off)
    (hHV : ∀ y, (∀ F ∈ 𝓕, inner ℝ (nrm F) y ≤ off F) → y ∈ convexHull ℝ (S : Set E3))
    (hne : 𝓕.Nonempty) {T : Finset E3} (hT : IsFace S T) : T ∈ 𝓕 := by
  classical
  obtain ⟨hTS, hcard, n, c, hon, hlt⟩ := hT
  by_cases hn : n = 0
  · -- degenerate normal: `S = T`, and any listed face is all of `S`
    have hST : S ⊆ T := by
      intro q hq
      by_contra hqT
      have h1 := hlt q hq hqT
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [hcard]; norm_num : 0 < T.card)
      have h2 := hon p hp
      rw [hn, inner_zero_left] at h1 h2
      linarith
    obtain ⟨F, hF⟩ := hne
    have hFT : F = T := by
      apply Finset.eq_of_subset_of_card_le ((hSF.sub F hF).trans hST)
      rw [hcard, hSF.card F hF]
    rwa [← hFT]
  · -- centroid of `T`
    let g : E3 := (1 / 3 : ℝ) • ∑ p ∈ T, p
    have hgT : g ∈ convexHull ℝ (T : Set E3) := by
      rw [Finset.mem_convexHull']
      refine ⟨fun _ => (1 / 3 : ℝ), fun _ _ => by norm_num, ?_, ?_⟩
      · rw [Finset.sum_const, hcard]; norm_num
      · simp only [g, Finset.smul_sum]
    have hgK : g ∈ convexHull ℝ (S : Set E3) := convexHull_mono hTS hgT
    have hleS : ∀ q ∈ S, inner ℝ n q ≤ c := fun q hq => by
      by_cases h : q ∈ T
      · exact (hon q h).le
      · exact (hlt q hq h).le
    have hgc : inner ℝ n g = c := by
      simp only [g, real_inner_smul_right, inner_sum]
      rw [Finset.sum_congr rfl (fun p hp => hon p hp), Finset.sum_const, hcard]
      simp
    -- `g` is not interior
    have hgfr : g ∈ frontier (convexHull ℝ (S : Set E3)) := by
      refine ⟨subset_closure hgK, ?_⟩
      intro hint
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior g hint
      have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn
      let y : E3 := g + (ε / (2 * ‖n‖)) • n
      have hy : y ∈ Metric.ball g ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        field_simp
        linarith
      have hyK := interior_subset (hball hy)
      have := hull_le hleS y hyK
      simp only [y, inner_add_right, real_inner_smul_right, hgc, real_inner_self_eq_norm_sq] at this
      have : 0 < ε / (2 * ‖n‖) * ‖n‖ ^ 2 := by positivity
      linarith
    obtain ⟨F, hF, hgF⟩ := frontier_subset_faces hSF hHV g hgfr
    have hleF : ∀ q ∈ S, inner ℝ (nrm F) q ≤ off F := fun q hq => by
      by_cases h : q ∈ F
      · exact (hSF.on F hF q h).le
      · exact (hSF.lt F hF q hq h).le
    have hgoff : inner ℝ (nrm F) g = off F := by
      apply le_antisymm (hull_le hleF g hgK)
      have := hull_le (S := F) (n := -(nrm F)) (b := -(off F))
        (fun q hq => by rw [inner_neg_left, hSF.on F hF q hq]) g hgF
      rw [inner_neg_left] at this
      linarith
    -- every corner of `T` lies on the plane of `F`, hence in `F`
    have hTF : T ⊆ F := by
      intro p hp
      by_contra hpF
      have hlt' := hSF.lt F hF p (hTS hp) hpF
      have hsum : ∑ q ∈ T, inner ℝ (nrm F) q = 3 * off F := by
        have : inner ℝ (nrm F) g = (1 / 3 : ℝ) * ∑ q ∈ T, inner ℝ (nrm F) q := by
          simp only [g, real_inner_smul_right, inner_sum]
        rw [hgoff] at this
        linarith
      have hlt2 : ∑ q ∈ T, inner ℝ (nrm F) q < ∑ q ∈ T, off F :=
        Finset.sum_lt_sum (fun q hq => hleF q (hTS hq)) ⟨p, hp, hlt'⟩
      rw [Finset.sum_const, hcard] at hlt2
      simp at hlt2
      linarith
    have : T = F := Finset.eq_of_subset_of_card_le hTF (by rw [hcard, hSF.card F hF])
    rwa [this]

/-- With `H = V`, the faces of `S` are exactly the listed ones. -/
theorem faces_eq_of_strict (hSF : StrictFaces S 𝓕 nrm off)
    (hHV : ∀ y, (∀ F ∈ 𝓕, inner ℝ (nrm F) y ≤ off F) → y ∈ convexHull ℝ (S : Set E3))
    (hne : 𝓕.Nonempty) : faces S = 𝓕 := by
  ext T
  rw [mem_faces]
  constructor
  · exact mem_of_isFace hSF hHV hne
  · intro hT
    exact ⟨hSF.sub T hT, hSF.card T hT, nrm T, off T, hSF.on T hT, hSF.lt T hT⟩

/-- With `H = V`, extreme points and an interior point, `S` is a triangulated polytope. -/
theorem isTriangulatedPolytope_of_strict (hSF : StrictFaces S 𝓕 nrm off)
    (hHV : ∀ y, (∀ F ∈ 𝓕, inner ℝ (nrm F) y ≤ off F) → y ∈ convexHull ℝ (S : Set E3))
    (hext : ∀ p ∈ S, p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ)
    {y₀ : E3} (hy₀ : ∀ F ∈ 𝓕, inner ℝ (nrm F) y₀ < off F) :
    IsTriangulatedPolytope S := by
  refine ⟨hext, interior_nonempty_of_strict hHV hy₀, ?_⟩
  intro x hx
  obtain ⟨F, hF, hxF⟩ := frontier_subset_faces hSF hHV x hx
  exact ⟨F, ⟨hSF.sub F hF, hSF.card F hF, nrm F, off F, hSF.on F hF, hSF.lt F hF⟩, hxF⟩

end

end AllAxes
end FlatDurer

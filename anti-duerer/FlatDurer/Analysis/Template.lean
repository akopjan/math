module

public import FlatDurer.Analysis.TemplateData

public section

/-!
# Analysis: consequences of the template checks
-/

namespace FlatDurer
namespace Analysis

open Complex

set_option exponentiation.threshold 2000

/-- A set of faces containing `face0` and closed under crossing interior edges is everything. -/
theorem dual_closed (C : ℕ × ℕ × ℕ → Prop) (h0 : C face0)
    (hC : ∀ u v, tIntEdgeB u v = true → C (leftFace u v) → C (leftFace v u)) :
    ∀ f ∈ templateFaces, C f := by
  have key : ∀ n, n ≤ 137 → ∀ g ∈ bfsFaces.take n, C g := by
    intro n
    induction n with
    | zero => intro _ g hg; simp at hg
    | succ n ih =>
      intro hn g hg
      rw [List.take_add_one] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ih (by omega) g hg
      · have hlen : n < bfsFaces.length := by rw [bfsFaces_facts.2.1]; omega
        rw [List.getElem?_eq_getElem hlen] at hg
        simp only [Option.toList_some, List.mem_singleton] at hg
        subst hg
        rcases n with _ | i
        · have := bfsFaces_facts.1
          have e : bfsFaces.getD 0 (0, 0, 0) = bfsFaces[0] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
          rw [e] at this
          rw [this]; exact h0
        · obtain ⟨h1, h2, h3⟩ := bfsStepOK_all i (by omega)
          have e : bfsFaces.getD (i + 1) (0, 0, 0) = bfsFaces[i + 1] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
          rw [e] at h3
          rw [← h3]
          exact hC _ _ h1 (ih (by omega) _ h2)
  intro f hf
  have := bfsFaces_facts
  exact key 137 le_rfl f (by rw [List.take_of_length_le (by omega)]; exact this.2.2 f hf)

/-! ## Edges -/

/-- The facts about the two faces of an interior edge. -/
structure EdgeFacts (u v : ℕ) : Prop where
  memL : leftFace u v ∈ templateFaces
  memR : leftFace v u ∈ templateFaces
  dL : hasDEdge (leftFace u v) u v = true
  dR : hasDEdge (leftFace v u) v u = true
  thirdL : tmemB (succIn v (leftFace u v)) (leftFace v u) = false
  thirdR : tmemB (succIn u (leftFace v u)) (leftFace u v) = false
  long : 2 ^ 104 ≤ ((templateRow u).1 - (templateRow v).1) ^ 2 +
    ((templateRow u).2.1 - (templateRow v).2.1) ^ 2

theorem edgeFacts_of_edgeOK {u v : ℕ} (h : edgeOK u v = true) : EdgeFacts u v := by
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem EdgeFacts.symm {u v : ℕ} (h : EdgeFacts u v) : EdgeFacts v u :=
  ⟨h.memR, h.memL, h.dR, h.dL, h.thirdR, h.thirdL, by have := h.long; nlinarith⟩

theorem mem_nbrs {z w : ℕ} : w ∈ nbrs z ↔ tEdgeB z w = true := by
  simp only [nbrs, List.mem_filter, List.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨(tEdgeB_lt h).2.1, h⟩

theorem nbrs_nodup (z : ℕ) : (nbrs z).Nodup := (List.nodup_range).filter _

theorem edgeFacts_of_interior {z w : ℕ} (hz : 3 ≤ z) (h : tEdgeB z w = true) : EdgeFacts z w := by
  have hv := vertexOK_all z hz (tEdgeB_lt h).1
  simp only [vertexOK, Bool.and_eq_true, List.all_eq_true] at hv
  exact edgeFacts_of_edgeOK (hv.2 w (mem_nbrs.mpr h))

theorem edgeFacts_of_int {u v : ℕ} (h : tIntEdgeB u v = true) : EdgeFacts u v := by
  simp only [tIntEdgeB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨he, hu | hv⟩ := h
  · exact edgeFacts_of_interior hu he
  · exact (edgeFacts_of_interior hv (by rw [tEdgeB_comm]; exact he)).symm

theorem tIntEdgeB_of_interior {z w : ℕ} (hz : 3 ≤ z) (h : tEdgeB z w = true) :
    tIntEdgeB z w = true := by
  simp only [tIntEdgeB, h, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_lt]
  exact Or.inl hz

theorem tIntEdgeB_comm (u v : ℕ) : tIntEdgeB u v = tIntEdgeB v u := by
  simp only [tIntEdgeB, tEdgeB_comm u v, Bool.and_comm (decide (u < 3))]

/-! ## Fans -/

theorem fan_perm_left {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map (leftFace z)).Perm (facesAt z) := by
  have hv := vertexOK_all z hz hz'
  simp only [vertexOK, Bool.and_eq_true] at hv
  exact List.isPerm_iff.mp hv.1.1

theorem fan_perm_right {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map (fun w => leftFace w z)).Perm (facesAt z) := by
  have hv := vertexOK_all z hz hz'
  simp only [vertexOK, Bool.and_eq_true] at hv
  exact List.isPerm_iff.mp hv.1.2

theorem succIn_leftFace {z w : ℕ} (hz : 3 ≤ z) (h : tEdgeB z w = true) :
    succIn z (leftFace z w) = w := by
  have e := edgeFacts_of_interior hz h
  have hf := face_facts _ e.memL
  exact succIn_of_hasDEdge e.dL hf.2.1 hf.2.2.1 hf.2.2.2.1

/-! ## Metric facts -/

theorem Pc_re (i : ℕ) : (Pc i).re = ((templateRow i).1 : ℝ) / 2 ^ 168 := by
  simp [Pc, tP]

theorem Pc_im (i : ℕ) : (Pc i).im = ((templateRow i).2.1 : ℝ) / 2 ^ 168 := by
  simp [Pc, tP]

theorem normSq_Pc_le {i : ℕ} (hi : i < 71) : normSq (Pc i) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := row_in_triangle i hi
  have h1' : (0 : ℝ) ≤ (templateRow i).1 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ (templateRow i).2.1 := by exact_mod_cast h2
  have h3' : ((templateRow i).1 : ℝ) + (templateRow i).2.1 ≤ 2 ^ 168 := by exact_mod_cast h3
  rw [normSq_apply, Pc_re, Pc_im]
  set x := ((templateRow i).1 : ℝ)
  set y := ((templateRow i).2.1 : ℝ)
  have hp : (0 : ℝ) < 2 ^ 168 := by positivity
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_le_one (by positivity)]
  nlinarith

theorem norm_Pc_le {i : ℕ} (hi : i < 71) : ‖Pc i‖ ≤ 1 := by
  rw [Complex.norm_def]
  calc Real.sqrt (normSq (Pc i)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (normSq_Pc_le hi)
    _ = 1 := Real.sqrt_one

theorem normSq_edge_ge {u v : ℕ} (h : tIntEdgeB u v = true) :
    (1 / 2 : ℝ) ^ 232 ≤ normSq (Pc u - Pc v) := by
  have hl := (edgeFacts_of_int h).long
  have hl' : (2 : ℝ) ^ 104 ≤ (((templateRow u).1 : ℝ) - (templateRow v).1) ^ 2 +
      (((templateRow u).2.1 : ℝ) - (templateRow v).2.1) ^ 2 := by exact_mod_cast hl
  have e : normSq (Pc u - Pc v) = ((((templateRow u).1 : ℝ) - (templateRow v).1) ^ 2 +
      (((templateRow u).2.1 : ℝ) - (templateRow v).2.1) ^ 2) / 2 ^ 336 := by
    rw [normSq_apply, sub_re, sub_im, Pc_re, Pc_im, Pc_re, Pc_im]; ring
  rw [e, le_div_iff₀ (by positivity)]
  calc (1 / 2 : ℝ) ^ 232 * 2 ^ 336 = 2 ^ 104 := by norm_num
    _ ≤ _ := hl'

theorem face_cdet_ge {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    (1 / 2 : ℝ) ^ 282 ≤ cdet (Pc f.2.1 - Pc f.1) (Pc f.2.2 - Pc f.1) := by
  have h := (face_facts f hf).1
  have e : cdet (Pc f.2.1 - Pc f.1) (Pc f.2.2 - Pc f.1) =
      (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2) : ℝ) / 2 ^ 336 := by
    simp only [cdet, sub_re, sub_im, Pc_re, Pc_im, orient2]; push_cast; ring
  have h' : (2 : ℝ) ^ 54 ≤ (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2) : ℝ) := by
    exact_mod_cast h
  rw [e, le_div_iff₀ (by positivity)]
  calc (1 / 2 : ℝ) ^ 282 * 2 ^ 336 = 2 ^ 54 := by norm_num
    _ ≤ _ := h'

theorem Pc_inj {i j : ℕ} (hi : i < 71) (hj : j < 71) (h : Pc i = Pc j) : i = j := by
  by_contra hne
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Pc_re, Pc_re] at hre
  rw [Pc_im, Pc_im] at him
  have hre' : ((templateRow i).1 : ℝ) = (templateRow j).1 := by
    have := (div_left_inj' (by positivity : (2 : ℝ) ^ 168 ≠ 0)).mp hre; exact this
  have him' : ((templateRow i).2.1 : ℝ) = (templateRow j).2.1 := by
    have := (div_left_inj' (by positivity : (2 : ℝ) ^ 168 ≠ 0)).mp him; exact this
  rcases row_distinct i hi j hj hne with h1 | h1
  · exact h1 (by exact_mod_cast hre')
  · exact h1 (by exact_mod_cast him')

end Analysis
end FlatDurer

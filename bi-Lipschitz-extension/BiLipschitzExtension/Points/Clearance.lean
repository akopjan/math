module

public import BiLipschitzExtension.Points.Packing
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
noncomputable section

open Set Filter Topology AffineSubspace

namespace BiLipschitzExtension

/-- The affine segment parameterization, extended to all real parameters. -/
def onSeg {n : ℕ} (x y : E n) (t : ℝ) := (1-t) • x + t • y

private theorem line_ne_top {n : ℕ} (hn : 2 ≤ n) (x y : E n) :
    line[ℝ,x,y] ≠ ⊤ := by
  intro h
  have hd := (collinear_pair ℝ x y).finrank_le_one
  rw [← direction_affineSpan, h, direction_top, finrank_top, finrank_euclideanSpace_fin] at hd
  omega

private theorem dense_off_line {n : ℕ} (hn : 2 ≤ n) (x y : E n) :
    Dense (line[ℝ,x,y] : Set (E n))ᶜ := by
  apply interior_compl_eq_empty_iff_dense.mp
  rw [compl_compl]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hv := (line[ℝ,x,y]).convex.interior_nonempty_iff_affineSpan_eq_top.mp ⟨z,hz⟩
  rw [affineSpan_coe] at hv
  exact line_ne_top hn x y hv

private theorem offLine_ne_onSeg {n : ℕ} {x y z : E n}
    (hz : z ≠ x) (hoff : y ∉ line[ℝ,x,z]) (t : ℝ) : z ≠ onSeg x y t := by
  intro he
  have hz₁ : z ∈ line[ℝ,x,y] := by
    rw [he, onSeg, ← AffineMap.lineMap_apply_module]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hh : line[ℝ,x,z] = line[ℝ,x,y] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hz₁ hz.symm
  apply hoff
  rw [hh]
  exact right_mem_affineSpan_pair _ _ _

/-- At any configuration with neither endpoint among the obstacles, a two-segment
path has positive clearance from every obstacle. -/
private theorem clearance_for_configuration {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N)
    (B : ℝ) (hB : 0 < B) (q : E n) (z : Fin N → E n)
    (hzero : ∀ i, z i ≠ 0) (hq : ∀ i, z i ≠ q) :
    ∃ v : E n, ‖v‖ ≤ B ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ i t, t ∈ Icc (0:ℝ) 1 →
        ε ≤ dist (z i) (onSeg 0 v t) ∧ ε ≤ dist (z i) (onSeg v q t) := by
  have hd : Dense (⋂ i, (line[ℝ,(0 : E n),z i] : Set (E n))ᶜ ∩
      (line[ℝ,q,z i] : Set (E n))ᶜ) := by
    apply dense_iInter_of_isOpen
    · exact fun i => (line[ℝ,(0 : E n),z i]).isClosed_of_finiteDimensional.isOpen_compl.inter
        (line[ℝ,q,z i]).isClosed_of_finiteDimensional.isOpen_compl
    · exact fun i => (dense_off_line hn 0 (z i)).inter_of_isOpen_right
        (dense_off_line hn q (z i)) (line[ℝ,q,z i]).isClosed_of_finiteDimensional.isOpen_compl
  obtain ⟨v,hOff,hv⟩ := hd.exists_mem_open Metric.isOpen_ball
    (show (Metric.ball (0 : E n) B).Nonempty from ⟨0,Metric.mem_ball_self hB⟩)
  let C : Set (Fin N × ℝ) := univ ×ˢ Icc (0:ℝ) 1
  have hC : IsCompact C := isCompact_univ.prod isCompact_Icc
  have hCne : C.Nonempty := ⟨(⟨0,hN⟩,0),mem_univ _,le_rfl,zero_le_one⟩
  let m : Fin N × ℝ → ℝ := fun p =>
    min (dist (z p.1) (onSeg 0 v p.2)) (dist (z p.1) (onSeg v q p.2))
  have hz : Continuous z := continuous_of_discreteTopology
  have hm : Continuous m := by dsimp [m,onSeg]; fun_prop
  obtain ⟨p,hp,hmin⟩ := hC.exists_isMinOn hCne hm.continuousOn
  refine ⟨v, (show ‖v‖ < B by simpa [Metric.mem_ball,dist_zero_right] using hv).le, m p, ?_, ?_⟩
  · have ho := mem_iInter.mp hOff p.1
    have h₁ := offLine_ne_onSeg (hzero p.1) ho.1 p.2
    have h₂ := offLine_ne_onSeg (hq p.1) ho.2 (1-p.2)
    have he : onSeg q v (1-p.2) = onSeg v q p.2 := by
      dsimp [onSeg]
      rw [show (1-(1-p.2) : ℝ) = p.2 by ring, add_comm]
    rw [he] at h₂
    exact lt_min (dist_pos.mpr h₁) (dist_pos.mpr h₂)
  · intro i t ht
    have hp' : (i,t) ∈ C := ⟨mem_univ _,ht⟩
    exact ⟨hmin hp' |>.trans (min_le_left _ _), hmin hp' |>.trans (min_le_right _ _)⟩

private theorem onSeg_dist_right {n : ℕ} (x y y' : E n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (onSeg x y t) (onSeg x y' t) ≤ dist y y' := by
  rw [onSeg,onSeg,dist_add_left,dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left dist_nonneg ht.2

private theorem uniform_clearance_fin {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (q : E n) (z : Fin N → E n), ‖q‖ ≤ B →
        (∀ i, ‖z i‖ ≤ B+2 ∧ 1/25 ≤ ‖z i‖ ∧ 1/25 ≤ dist (z i) q) →
        ∃ v : E n, ‖v‖ ≤ B ∧ ∀ i t, t ∈ Icc (0:ℝ) 1 →
          ε ≤ dist (z i) (onSeg 0 v t) ∧ ε ≤ dist (z i) (onSeg v q t) := by
  classical
  by_contra h
  let Q := E n × (Fin N → E n)
  let Good : Set Q := {p | ‖p.1‖ ≤ B ∧
    ∀ i, ‖p.2 i‖ ≤ B+2 ∧ 1/25 ≤ ‖p.2 i‖ ∧ 1/25 ≤ dist (p.2 i) p.1}
  let Big : Set Q := Metric.closedBall 0 B ×ˢ ({z | ∀ i, z i ∈ Metric.closedBall (0 : E n) (B+2)})
  have hG : IsCompact Good := by
    have he : Good = Big ∩ (⋂ i : Fin N,
        {p : Q | 1/25 ≤ ‖p.2 i‖} ∩ {p : Q | 1/25 ≤ dist (p.2 i) p.1}) := by
      ext p
      simp only [Good,Big,mem_ofPred_eq,mem_inter_iff,mem_prod,Metric.mem_closedBall,dist_zero_right,
        mem_iInter]
      constructor
      · rintro ⟨hq,hz⟩
        exact ⟨⟨hq,fun i => (hz i).1⟩,fun i => (hz i).2⟩
      · rintro ⟨⟨hq,hz⟩,hh⟩
        exact ⟨hq,fun i => ⟨hz i,hh i⟩⟩
    rw [he]
    have hBig : IsCompact Big := isCompact_closedBall _ _ |>.prod (isCompact_pi_infinite fun _ => isCompact_closedBall _ _)
    apply hBig.inter_right
    apply isClosed_iInter
    intro i
    have hc : Continuous (fun p : E n × (Fin N → E n) => ‖p.2 i‖) := by fun_prop
    have hd : Continuous (fun p : E n × (Fin N → E n) => dist (p.2 i) p.1) := by fun_prop
    exact (isClosed_le continuous_const hc).inter (isClosed_le continuous_const hd)
  have hbad (k : ℕ) : ∃ p ∈ Good,
      ∀ v : E n, ‖v‖ ≤ B → ∃ i t, t ∈ Icc (0:ℝ) 1 ∧
        (dist (p.2 i) (onSeg 0 v t) < 1/((k:ℝ)+1) ∨
          dist (p.2 i) (onSeg v p.1 t) < 1/((k:ℝ)+1)) := by
    have hk : 0 < 1/((k:ℝ)+1) := by positivity
    have hk' : 1/((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    push Not at h
    obtain ⟨q,z,hq,hz,hh⟩ := h _ hk hk'
    refine ⟨(q,z),⟨hq,hz⟩,?_⟩
    intro v hv
    obtain ⟨i,t,ht,ht'⟩ := hh v hv
    exact ⟨i,t,ht, by by_cases hleft : 1/((k:ℝ)+1) ≤ dist (z i) (onSeg 0 v t); exact Or.inr (ht' hleft); exact Or.inl (lt_of_not_ge hleft)⟩
  choose p hp hOb using hbad
  obtain ⟨p₀,hp₀,k,hk,hT⟩ := hG.tendsto_subseq hp
  have hp₀' : ∀ i, 1/25 ≤ ‖p₀.2 i‖ ∧ 1/25 ≤ dist (p₀.2 i) p₀.1 :=
    fun i => (hp₀.2 i).2
  obtain ⟨v,hv,δ,hδ,hSep⟩ :=
    clearance_for_configuration hn hN B (by linarith) p₀.1 p₀.2
      (fun i hi => by have h₁ := (hp₀' i).1; rw [hi,norm_zero] at h₁; norm_num at h₁)
      (fun i hi => by have h₁ := (hp₀' i).2; rw [hi,dist_self] at h₁; norm_num at h₁)
  have ha : ∀ᶠ j in atTop, dist (p (k j)).1 p₀.1 < δ/4 :=
    ((continuous_fst.tendsto p₀).comp hT).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ/4))
  have hb : ∀ᶠ j in atTop, ∀ i, dist ((p (k j)).2 i) (p₀.2 i) < δ/4 := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun v : E n × (Fin N → E n) => v.2 i) := by fun_prop
    exact ((hc.tendsto p₀).comp hT).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ/4))
  have hc : ∀ᶠ j in atTop, 1/((k j:ℝ)+1) < δ/4 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop).eventually (gt_mem_nhds (by positivity : 0 < δ/4))
  obtain ⟨j,hja,hjb,hjc⟩ := (ha.and (hb.and hc)).exists
  obtain ⟨i,t,ht,hD⟩ := hOb (k j) v hv
  have hab := hSep i t ht
  rcases hD with hD | hD
  · have htri := dist_triangle (p₀.2 i) ((p (k j)).2 i) (onSeg 0 v t)
    rw [dist_comm (p₀.2 i) ((p (k j)).2 i)] at htri
    linarith [hab.1,hjb i]
  · have htri₁ := dist_triangle (p₀.2 i) ((p (k j)).2 i) (onSeg v p₀.1 t)
    have htri₂ := dist_triangle ((p (k j)).2 i) (onSeg v (p (k j)).1 t) (onSeg v p₀.1 t)
    have htri₃ := onSeg_dist_right v (p (k j)).1 p₀.1 t ht
    rw [dist_comm (p₀.2 i) ((p (k j)).2 i)] at htri₁
    linarith [hab.2,hjb i]

/-- Uniform two-segment clearance for a separated finite obstacle set. -/
theorem clearance (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 1 ≤ B) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧
      ∀ (q : E n) (Z : Finset (E n)), ‖q‖ ≤ B → 1/25 ≤ ‖q‖ →
        (∀ z ∈ Z, ‖z‖ ≤ B+1 ∧ 1/25 ≤ ‖z‖ ∧ 1/25 ≤ dist z q) →
        (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 1/25 ≤ dist z w) →
        ∃ v : E n, ‖v‖ ≤ B ∧ ∀ z ∈ Z, ∀ t ∈ Icc (0:ℝ) 1,
          ξ ≤ dist z (onSeg 0 v t) ∧ ξ ≤ dist z (onSeg v q t) := by
  classical
  obtain ⟨N,hN,hp⟩ := packing n (B+1) (1/25) (by norm_num)
  obtain ⟨ξ,hξ,hξ',hC⟩ := uniform_clearance_fin hn hN B hB
  refine ⟨ξ,hξ,hξ',?_⟩
  intro q Z hq _ hZ hSep
  obtain ⟨e⟩ := hp 0 (Z : Set (E n))
    (fun z hz => by simpa [Metric.mem_closedBall,dist_zero_right] using (hZ z hz).1) hSep
  let w : E n := EuclideanSpace.single ⟨0,by omega⟩ (B+2)
  have hW : ‖w‖ = B+2 := by simp [w, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ B+2)]
  let z : Fin N → E n := fun i =>
    if h : ∃ y : (Z : Set (E n)), e y = i then h.choose.val else w
  have he (x : (Z : Set (E n))) : z (e x) = x.val := by
    have hh : ∃ y : (Z : Set (E n)), e y = e x := ⟨x,rfl⟩
    exact (dite_eq_left hh).trans (congrArg Subtype.val (e.injective hh.choose_spec))
  have hz (i : Fin N) : ‖z i‖ ≤ B+2 ∧ 1/25 ≤ ‖z i‖ ∧ 1/25 ≤ dist (z i) q := by
    by_cases hh : ∃ y : (Z : Set (E n)), e y = i
    · have hl := hZ hh.choose.val hh.choose.property
      rw [show z i = hh.choose.val from dite_eq_left hh]
      exact ⟨hl.1.trans (by linarith), hl.2⟩
    · have htw : 1/25 ≤ dist w q := by
        have ht := dist_triangle w q 0
        simp only [dist_zero_right,hW] at ht
        linarith
      rw [show z i = w from dite_eq_right hh,hW]
      exact ⟨le_rfl,by linarith,htw⟩
  obtain ⟨v,hv,hV⟩ := hC q z hq hz
  refine ⟨v,hv,?_⟩
  intro x hx t ht
  have hh := hV (e ⟨x,hx⟩) t ht
  rwa [he] at hh

end BiLipschitzExtension
end

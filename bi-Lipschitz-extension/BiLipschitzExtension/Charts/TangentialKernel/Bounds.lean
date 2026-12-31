module

public import BiLipschitzExtension.Charts.HeightDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section

open Set Filter Topology
namespace BiLipschitzExtension

variable {m : ℕ}

theorem scaled_const {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : Y) : scaled (m:=m) (fun _ => c) := by
  refine ⟨fun _ => contDiffOn_const,?_⟩
  intro l
  refine ⟨‖c‖,?_⟩
  intro x _
  cases l with
  | zero => simp
  | succ l => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) c]

theorem scaled_prod {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E (m+1) → X} {g : E (m+1) → Y}
    (hf : scaled f) (hg : scaled g) : scaled (fun x => (f x,g x)) := by
  refine ⟨fun l => (hf.1 l).prodMk (hg.1 l),?_⟩
  intro l
  obtain ⟨A,hA⟩ := hf.2 l
  obtain ⟨B,hB⟩ := hg.2 l
  refine ⟨max A B,?_⟩
  intro x hx
  have h := (isOpen_half m).mem_nhds hx
  have ht : 0 ≤ height x ^ l := pow_nonneg (le_of_lt hx) _
  rw [iteratedFDeriv_prodMk ((hf.1 l).contDiffAt h) ((hg.1 l).contDiffAt h) le_rfl,
    ]
  let L := iteratedFDeriv ℝ l f x
  let Q := iteratedFDeriv ℝ l g x
  have hL : ‖L.prod Q‖ ≤ max ‖L‖ ‖Q‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (le_trans (norm_nonneg _) (le_max_left _ _))
    intro v
    change ‖(L v,Q v)‖ ≤ _
    rw [Prod.norm_def]
    exact max_le
      ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      ((Q.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  refine (mul_le_mul_of_nonneg_left hL ht).trans ?_
  rw [mul_max_of_nonneg _ _ ht]
  exact max_le_max (hA x hx) (hB x hx)

/-- Scaled composition when the outer map is smooth on an open neighborhood
of the compact range of the inner map. -/
theorem scaled_comp_open {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E (m+1) → X} {g : X → Y}
    {S : Set X} (hf : scaled f) (hoS : IsOpen S) (hg : allSmooth g S)
    (K : Set X) (hK : IsCompact K) (hKS : K ⊆ S)
    (hmap : MapsTo f (half m) K) : scaled (g ∘ f) := by
  have hm : MapsTo f (half m) S := hmap.mono_right hKS
  refine ⟨fun l => (hg l).comp (hf.1 l) hm,?_⟩
  intro l
  obtain ⟨A,hA,hfA⟩ := scaled_bound hf l
  have hbound : ∀ i : ℕ, ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i g S x‖ ≤ B := by
    intro i
    have hcont := (hg i).continuousOn_iteratedFDerivWithin le_rfl hoS.uniqueDiffOn
    by_cases hne : K.Nonempty
    · obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne (hcont.norm.mono hKS)
      exact ⟨_,fun y hy => hmax hy⟩
    · exact ⟨0, fun x hx => (hne ⟨x,hx⟩).elim⟩
  choose B hB using hbound
  let C := 1 + ∑ i ∈ Finset.range (l+1), |B i|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(l.factorial : ℝ)*C*A^l,?_⟩
  intro x hx
  have ht : 0 < height x := hx
  have ho := isOpen_half m
  have hn := ho.mem_nhds hx
  have hderiv := norm_iteratedFDerivWithin_comp_le (hg l) (hf.1 l)
    (n:=l) le_rfl hoS.uniqueDiffOn ho.uniqueDiffOn hm hx
    (C:=C) (D:=A/height x)
    (fun i hi => by
      have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (l+1)) => abs_nonneg (B j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      exact (hB i _ (hmap hx)).trans ((le_abs_self _).trans (hs.trans (by dsimp [C]; linarith))))
    (fun i hi' hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn ((hf.1 i).contDiffAt hn) hx,
        div_pow,le_div_iff₀ (pow_pos ht _),mul_comm]
      exact (hfA i hi x hx).trans (le_self_pow₀ hA (by omega : i ≠ 0)))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
    (((hg l).comp (hf.1 l) hm).contDiffAt hn) hx] at hderiv
  refine (mul_le_mul_of_nonneg_left hderiv (pow_nonneg ht.le _)).trans_eq ?_
  rw [div_pow]
  field_simp

theorem scaled_norm_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E (m+1) → Y} (hf : scaled f) : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ half m, ‖f x‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := scaled_bound hf 0
  exact ⟨B,hB,fun x hx => by simpa using h 0 le_rfl x hx⟩

theorem scaled_clm_apply {f : E (m+1) → Frame m} {g : E (m+1) → E (m+1)}
    (hf : scaled f) (hg : scaled g) : scaled (fun x => f x (g x)) := by
  let J : Frame m × E (m+1) → E (m+1) := fun p => p.1 p.2
  have hJ : Velocity.Smooth J := by
    intro l
    exact contDiff_fst.clm_apply contDiff_snd
  obtain ⟨B,hB,hfB⟩ := scaled_norm_bound hf
  obtain ⟨C,hC,hgC⟩ := scaled_norm_bound hg
  exact scaled_comp (scaled_prod hf hg) hJ
    (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 C)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) fun x hx =>
      ⟨by simpa using hfB x hx, by simpa using hgC x hx⟩

theorem frame_isInvertible (A : Frame m) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ v, μ*‖v‖ ≤ ‖A v‖) : A.IsInvertible := by
  have hinj : Function.Injective A := by
    intro v w hvw
    have hz := h (v-w)
    rw [map_sub,hvw,sub_self,norm_zero] at hz
    have he : ‖v-w‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hz hμ) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
  exact ⟨e,ContinuousLinearMap.ext fun _ => rfl⟩

theorem scaled_inverse {A : E (m+1) → Frame m}
    (hA : scaled A) {μ : ℝ} (hμ : 0 < μ) (hμA : ∀ x ∈ half m, ∀ v, μ*‖v‖ ≤ ‖A x v‖) :
    scaled (fun x => (A x).inverse) := by
  obtain ⟨B,_,hB⟩ := scaled_norm_bound hA
  let S : Set (Frame m) := {L | L.IsInvertible}
  let K : Set (Frame m) := Metric.closedBall 0 B ∩ ⋂ v : E (m+1), {L | μ*‖v‖ ≤ ‖L v‖}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    exact isClosed_iInter fun v => isClosed_le continuous_const (ContinuousLinearMap.apply ℝ _ v).continuous.norm
  have hKS : K ⊆ S := by
    intro L hL
    exact frame_isInvertible L hμ (fun v => mem_iInter.mp hL.2 v)
  have hInv : allSmooth ContinuousLinearMap.inverse S := fun _ _ hL =>
    (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hL).contDiffWithinAt
  exact scaled_comp_open hA ContinuousLinearMap.isOpen_setOfPred_isInvertible hInv K hK hKS
    (fun x hx => ⟨by simpa using hB x hx,mem_iInter.mpr (hμA x hx)⟩)

/-- The slow parameter \(A^{-1} X_j P\) has uniform scaled derivatives. -/
theorem scaled_tangent_parameter (F : Fields m) (j : Fin (m+1)) :
    ∃ w : E (m+1) → E (m+1), scaled w ∧
      (∀ x ∈ half m, F.A x (w x) = jac F x (basisVec j)) ∧
      EqOn w (fun _ => basisVec j) (regular F) := by
  obtain ⟨μ,hμ,hA⟩ := F.lower
  let w := fun x => (F.A x).inverse (jac F x (basisVec j))
  have hInv (x : E (m+1)) (hx : x ∈ half m) := frame_isInvertible (F.A x) hμ (hA x hx)
  refine ⟨w,scaled_clm_apply (scaled_inverse F.aBound hμ hA)
    (scaled_clm_apply (scaled_jac F) (scaled_const _)),?_,?_⟩
  · intro x hx
    exact ((hInv x hx).inverse_apply_eq).mp (rfl : (F.A x).inverse (jac F x (basisVec j)) = w x) |>.symm
  · intro x hx
    obtain ⟨hx',h⟩ := interior_subset hx
    exact ((hInv x hx').inverse_apply_eq).mpr (by rw [h])


/-- Integer translations of the phase preserve every total derivative, not
just the derivative in the phase direction. -/
theorem smooth_periodic_deriv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × ℝ → Y}
    (hp : ∀ w, Function.Periodic (fun s => f (w,s)) 1)
    (l : ℕ) (w : X) (s : ℝ) (k : ℤ) :
    iteratedFDeriv ℝ l f (w,s+(k:ℝ)) = iteratedFDeriv ℝ l f (w,s) := by
  have he : (fun p : X × ℝ => f (p + (0,(k:ℝ)))) = f := by
    funext p
    rcases p with ⟨x,t⟩
    simpa only [Prod.mk_add_mk,add_zero, mul_one] using (hp x).int_mul k t
  have h := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=f) l (0,(k:ℝ)) (w,s)
  rw [he] at h
  simpa only [Prod.mk_add_mk,add_zero] using h.symm

/-- Smooth period-one profiles have uniform weighted-independent derivatives
for all real phases and parameters in a compact set. -/
theorem smooth_periodic_bounds {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × ℝ → Y}
    (hf : Velocity.Smooth f) (hp : ∀ w, Function.Periodic (fun s => f (w,s)) 1)
    (K : Set X) (hK : IsCompact K) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ l, ∀ w ∈ K, ∀ s : ℝ, ‖iteratedFDeriv ℝ i f (w,s)‖ ≤ C := by
  have hB (i : ℕ) : ∃ C : ℝ, ∀ w ∈ K, ∀ s : ℝ, ‖iteratedFDeriv ℝ i f (w,s)‖ ≤ C := by
    let J := K ×ˢ Set.Icc (0:ℝ) 1
    have hJ : IsCompact J := hK.prod isCompact_Icc
    by_cases hne : J.Nonempty
    · obtain ⟨x,hx,hm⟩ := hJ.exists_isMaxOn hne
        ((hf i).continuous_iteratedFDeriv le_rfl).norm.continuousOn
      refine ⟨‖iteratedFDeriv ℝ i f x‖,?_⟩
      intro w hw s
      let t := s - (⌊s⌋:ℝ)
      have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s),
        (sub_le_iff_le_add').mpr (Int.lt_floor_add_one s).le⟩
      have h : ‖iteratedFDeriv ℝ i f (w,t)‖ ≤ ‖iteratedFDeriv ℝ i f x‖ :=
        hm (show (w,t) ∈ J from ⟨hw,ht⟩)
      have he := smooth_periodic_deriv hp i w t ⌊s⌋
      have hs : t + (⌊s⌋:ℝ) = s := sub_add_cancel _ _
      rw [hs] at he
      simpa only [← he] using h
    · exact ⟨0,fun w hw s => (hne ⟨(w,0),hw,le_rfl,zero_le_one⟩).elim⟩
  choose C hC using hB
  let D := 1 + ∑ i ∈ Finset.range (l+1), |C i|
  refine ⟨D,le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),?_⟩
  intro i hi w hw s
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (l+1)) => abs_nonneg (C j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (hC i w hw s).trans ((le_abs_self _).trans (h.trans (by dsimp [D]; linarith)))

end BiLipschitzExtension
end

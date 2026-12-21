module

public import Partial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open Set

namespace PL

section OnePoint
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The two-point form of the weighted join comparison (19). -/
theorem segment_join_short (p b p' b' : E) (q v q' v' : F) (t s : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (h₁ : ‖p - b‖ = ‖q - v‖) (h₂ : ‖p' - b'‖ = ‖q' - v'‖)
    (h₃ : ‖q - q'‖ ≤ ‖p - p'‖) (h₄ : ‖q - v'‖ ≤ ‖p - b'‖)
    (h₅ : ‖v - q'‖ ≤ ‖b - p'‖) (h₆ : ‖v - v'‖ ≤ ‖b - b'‖) :
    ‖(1-t) • q + t • v - ((1-s) • q' + s • v')‖ ≤
      ‖(1-t) • p + t • b - ((1-s) • p' + s • b')‖ := by
  let a : Fin 2 → ℝ := ![1-t,t]
  let w : Fin 2 → ℝ := ![1-s,s]
  let x : Fin 2 → E := ![p,b]
  let x' : Fin 2 → E := ![p',b']
  let y : Fin 2 → F := ![q,v]
  let y' : Fin 2 → F := ![q',v']
  have ha : ∑ i, a i = 1 := by simp [a, Fin.sum_univ_two]
  have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_two]
  have ha₀ : ∀ i, 0 ≤ a i := by
    intro i; fin_cases i <;> simp [a, ht.1, ht.2]
  have hw₀ : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i <;> simp [w, hs.1, hs.2]
  have hx : ∀ i j, ‖x i - x j‖ = ‖y i - y j‖ := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [x, y, h₁, norm_sub_rev b p, norm_sub_rev v q]
  have hx' : ∀ i j, ‖x' i - x' j‖ = ‖y' i - y' j‖ := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [x', y', h₂, norm_sub_rev b' p', norm_sub_rev v' q']
  have hcross : ∀ i j, ‖y i - y' j‖ ≤ ‖x i - x' j‖ := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [x, x', y, y', h₃, h₄, h₅, h₆]
  simpa [barycenter, a, w, x, x', y, y', Fin.sum_univ_two] using
    join_short a w x x' y y' ha hw ha₀ hw₀ hx hx' hcross

/-- Allowed values of a one-point Brehm correction. A point is either
already short relative to the prescribed pair, or is on a segment joining
the prescribed point to an exact contact. -/
def CorrectionGraph (U : E → F) (p : E) (q : F) (x : E) (v : F) : Prop :=
  (‖U x - q‖ ≤ ‖x - p‖ ∧ v = U x) ∨
    ∃ b : E, ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      ‖U b - q‖ = ‖b - p‖ ∧
      x = (1-t) • p + t • b ∧ v = (1-t) • q + t • U b

/-- Any two permissible values of a correction are short relative to one
another. In particular the graph is single-valued wherever it is defined. -/
theorem correctionGraph_short (U : E → F) (hU : LipschitzWith 1 U)
    (p : E) (q : F) {x y : E} {v w : F}
    (hx : CorrectionGraph U p q x v) (hy : CorrectionGraph U p q y w) :
    ‖v - w‖ ≤ ‖x - y‖ := by
  have hshort : ∀ a b, ‖U a - U b‖ ≤ ‖a - b‖ := by
    intro a b
    simpa [dist_eq_norm] using hU.dist_le_mul a b
  rcases hx with ⟨hx, rfl⟩ | ⟨b,t,ht,hb,rfl,rfl⟩
  · rcases hy with ⟨hy,rfl⟩ | ⟨b,s,hs,hb,rfl,rfl⟩
    · exact hshort x y
    · have h := segment_join_short x x p b (U x) (U x) q (U b) 0 s
          (by simp) hs (by simp) (by simpa [norm_sub_rev] using hb.symm)
          hx (hshort x b) hx (hshort x b)
      simpa using h
  · rcases hy with ⟨hy,rfl⟩ | ⟨b',s,hs,hb',rfl,rfl⟩
    · have h := segment_join_short p b y y q (U b) (U y) (U y) t 0 ht
          (by simp) (by simpa [norm_sub_rev] using hb.symm) (by simp)
          (by simpa [norm_sub_rev] using hy) (by simpa [norm_sub_rev] using hy)
          (hshort b y) (hshort b y)
      simpa using h
    · exact segment_join_short p b p b' q (U b) q (U b') t s ht hs
        (by simpa [norm_sub_rev] using hb.symm)
        (by simpa [norm_sub_rev] using hb'.symm)
        (by simp) (by simpa [norm_sub_rev] using hb'.le)
        hb.le (hshort b b')

/-- A corrected point on an exact contact ray preserves its distance to
the prescribed point. -/
theorem correction_ray_exact (p b : E) (q v : F) (t : ℝ)
    (h : ‖b-p‖ = ‖v-q‖) :
    ‖(1-t) • p + t • b - p‖ = ‖(1-t) • q + t • v - q‖ := by
  rw [show (1-t) • p + t • b - p = t • (b-p) by module,
      show (1-t) • q + t • v - q = t • (v-q) by module,
      norm_smul, norm_smul, h]

omit [InnerProductSpace ℝ F] in
/-- There is an exact boundary contact on a ray that starts inside the
violation region and eventually leaves it. -/
theorem correction_ray_contact (U : E → F) (hU : LipschitzWith 1 U)
    (p : E) (q : F) (x : E) (hx : ‖x-p‖ < ‖U x-q‖)
    (T : ℝ) (hT : 1 ≤ T)
    (hboundary : ‖U (p + T • (x-p))-q‖ ≤ ‖p + T • (x-p)-p‖) :
    ∃ b : E, ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      ‖U b-q‖ = ‖b-p‖ ∧ x = (1-t) • p + t • b := by
  let f : ℝ → ℝ := fun a => ‖U (p + a • (x-p))-q‖ - ‖p + a • (x-p)-p‖
  have hc : Continuous f := by
    unfold f
    exact ((hU.continuous.comp (by fun_prop)).sub continuous_const).norm.sub (by fun_prop)
  have hf₁ : 0 < f 1 := by
    change 0 < ‖U (p + (1:ℝ) • (x-p))-q‖ - ‖p + (1:ℝ) • (x-p)-p‖
    rw [one_smul, add_sub_cancel]
    exact sub_pos.mpr hx
  have hfT : f T ≤ 0 := sub_nonpos.mpr hboundary
  obtain ⟨a, ha, haz⟩ := intermediate_value_Icc' hT hc.continuousOn
    (show (0:ℝ) ∈ Icc (f T) (f 1) from ⟨hfT,hf₁.le⟩)
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha.1
  refine ⟨p + a • (x-p), a⁻¹, ⟨inv_nonneg.mpr ha₀.le, inv_le_one_of_one_le₀ ha.1⟩,
    sub_eq_zero.mp haz, ?_⟩
  rw [smul_add, smul_smul, inv_mul_cancel₀ ha₀.ne', one_smul]
  module

/-- The one-point metric correction, on a space where every violating ray
eventually leaves the violation region. No piecewise linear conclusion is
assumed. The map agrees with the old map at every nonviolating point. -/
theorem one_point_correction (U : E → F) (hU : LipschitzWith 1 U)
    (p : E) (q : F)
    (hcontact : ∃ b : E, ‖U b-q‖ = ‖b-p‖)
    (hescape : ∀ x : E, x ≠ p → ∃ T : ℝ, 1 ≤ T ∧
      ‖U (p + T • (x-p))-q‖ ≤ ‖p + T • (x-p)-p‖) :
    ∃ V : E → F, LipschitzWith 1 V ∧ V p = q ∧
      (∀ x, ‖U x-q‖ ≤ ‖x-p‖ → V x = U x) ∧
      ∀ x, CorrectionGraph U p q x (V x) := by
  have hp : CorrectionGraph U p q p q := by
    obtain ⟨b,hb⟩ := hcontact
    exact Or.inr ⟨b,0,by simp,hb,by simp,by simp⟩
  have hex : ∀ x, ∃ v, CorrectionGraph U p q x v := by
    intro x
    by_cases h : ‖U x-q‖ ≤ ‖x-p‖
    · exact ⟨U x, Or.inl ⟨h,rfl⟩⟩
    · by_cases hxp : x = p
      · subst x; exact ⟨q,hp⟩
      obtain ⟨T,hT,hout⟩ := hescape x hxp
      obtain ⟨b,t,ht,hb,hx⟩ := correction_ray_contact U hU p q x (lt_of_not_ge h) T hT hout
      exact ⟨(1-t) • q + t • U b, Or.inr ⟨b,t,ht,hb,hx,rfl⟩⟩
  choose V hV using hex
  have huniq : ∀ x v, CorrectionGraph U p q x v → V x = v := by
    intro x v hv
    have h := correctionGraph_short U hU p q (hV x) hv
    rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  refine ⟨V,LipschitzWith.of_dist_le_mul ?_,huniq p q hp,?_,hV⟩
  · intro x y
    simpa [dist_eq_norm] using correctionGraph_short U hU p q (hV x) (hV y)
  · intro x hx
    exact huniq x (U x) (Or.inl ⟨hx,rfl⟩)

/-- An exact contact cone over an isometric base is isometric. This is
the metric ingredient of the piecewise-isometric conclusion in §3. -/
theorem exact_contact_cone (p b b' : E) (q v v' : F) (t s : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hb : ‖b-p‖ = ‖v-q‖) (hb' : ‖b'-p‖ = ‖v'-q‖)
    (hc : ‖b-b'‖ = ‖v-v'‖) :
    ‖(1-t) • p + t • b - ((1-s) • p + s • b')‖ =
      ‖(1-t) • q + t • v - ((1-s) • q + s • v')‖ := by
  have h₁ : ‖p-b‖ = ‖q-v‖ := by simpa [norm_sub_rev] using hb
  have h₂ : ‖p-b'‖ = ‖q-v'‖ := by simpa [norm_sub_rev] using hb'
  apply le_antisymm
  · exact segment_join_short q v q v' p b p b' t s ht hs
      h₁.symm h₂.symm (by simp) h₂.le hb.le hc.le
  · exact segment_join_short p b p b' q v q v' t s ht hs
      h₁ h₂ (by simp) h₂.ge hb.ge hc.ge

omit [InnerProductSpace ℝ F] in
/-- Violation of a prescribed point is radially monotone: if a point is
already short relative to the prescribed pair, every further point on
that ray is short too. -/
theorem correction_ray_nonviolating (U : E → F) (hU : LipschitzWith 1 U)
    (p : E) (q : F) (x : E) (hx : ‖U x-q‖ ≤ ‖x-p‖)
    (a : ℝ) (ha : 1 ≤ a) :
    ‖U (p+a • (x-p))-q‖ ≤ ‖p+a • (x-p)-p‖ := by
  let y := p+a • (x-p)
  have hshort : ‖U y-U x‖ ≤ ‖y-x‖ := by
    simpa [dist_eq_norm] using hU.dist_le_mul y x
  have hrad : ‖y-x‖ = (a-1)*‖x-p‖ := by
    rw [show y-x = (a-1) • (x-p) by dsimp [y]; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha)]
  have hrad' : ‖y-p‖ = a*‖x-p‖ := by
    rw [show y-p = a • (x-p) by dsimp [y]; abel, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans ha)]
  change ‖U y-q‖ ≤ ‖y-p‖
  calc
    ‖U y-q‖ = ‖(U y-U x)+(U x-q)‖ := by abel_nf
    _ ≤ ‖U y-U x‖ + ‖U x-q‖ := norm_add_le _ _
    _ ≤ ‖y-x‖ + ‖x-p‖ := add_le_add hshort hx
    _ = ‖y-p‖ := by rw [hrad, hrad']; ring

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- Quantitative localization of violations when the original map is
uniformly close to a strict contraction, as in §3. -/
theorem correction_violation_radius (U G : E → F) (p x : E) (q : F)
    (c a b : ℝ) (hc : c < 1) (hnear : ‖U x-G x‖ ≤ a)
    (hmark : ‖G p-q‖ ≤ b) (hcontract : ‖G x-G p‖ ≤ c*‖x-p‖)
    (hviol : ‖x-p‖ < ‖U x-q‖) :
    ‖x-p‖ < (a+b)/(1-c) := by
  have h := calc
    ‖U x-q‖ = ‖(U x-G x) + (G x-G p) + (G p-q)‖ := by abel_nf
    _ ≤ ‖(U x-G x)+(G x-G p)‖ + ‖G p-q‖ := norm_add_le _ _
    _ ≤ (‖U x-G x‖ + ‖G x-G p‖) + ‖G p-q‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ a+c*‖x-p‖+b := add_le_add (add_le_add hnear hcontract) hmark
  apply (lt_div_iff₀ (sub_pos.mpr hc)).2
  nlinarith

/-- The local version of the graph of a one-point correction, with contact
points restricted to the domain of the original map. -/
def CorrectionGraphOn (K : Set E) (U : E → F) (p : E) (q : F)
    (x : E) (v : F) : Prop :=
  (x ∈ K ∧ ‖U x - q‖ ≤ ‖x - p‖ ∧ v = U x) ∨
    ∃ b ∈ K, ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      ‖U b - q‖ = ‖b - p‖ ∧
      x = (1-t) • p + t • b ∧ v = (1-t) • q + t • U b

theorem correctionGraphOn_short (K : Set E) (U : E → F)
    (hU : LipschitzOnWith 1 U K)
    (p : E) (q : F) {x y : E} {v w : F}
    (hx : CorrectionGraphOn K U p q x v) (hy : CorrectionGraphOn K U p q y w) :
    ‖v - w‖ ≤ ‖x - y‖ := by
  have hshort : ∀ a ∈ K, ∀ b ∈ K, ‖U a - U b‖ ≤ ‖a - b‖ := by
    intro a ha b hb
    simpa [dist_eq_norm] using hU.dist_le_mul a ha b hb
  rcases hx with ⟨hxK,hx,rfl⟩ | ⟨b,hbK,t,ht,hb,rfl,rfl⟩
  · rcases hy with ⟨hyK,hy,rfl⟩ | ⟨b,hbK,s,hs,hb,rfl,rfl⟩
    · exact hshort x hxK y hyK
    · have h := segment_join_short x x p b (U x) (U x) q (U b) 0 s
          (by simp) hs (by simp) (by simpa [norm_sub_rev] using hb.symm)
          hx (hshort x hxK b hbK) hx (hshort x hxK b hbK)
      simpa using h
  · rcases hy with ⟨hyK,hy,rfl⟩ | ⟨b',hb'K,s,hs,hb',rfl,rfl⟩
    · have h := segment_join_short p b y y q (U b) (U y) (U y) t 0 ht
          (by simp) (by simpa [norm_sub_rev] using hb.symm) (by simp)
          (by simpa [norm_sub_rev] using hy) (by simpa [norm_sub_rev] using hy)
          (hshort b hbK y hyK) (hshort b hbK y hyK)
      simpa using h
    · exact segment_join_short p b p b' q (U b) q (U b') t s ht hs
        (by simpa [norm_sub_rev] using hb.symm)
        (by simpa [norm_sub_rev] using hb'.symm)
        (by simp) (by simpa [norm_sub_rev] using hb'.le)
        hb.le (hshort b hbK b' hb'K)

omit [InnerProductSpace ℝ F] in
/-- Existence on a restricted domain, provided the path to the first
nonviolating point stays in that domain. -/
theorem correction_ray_contact_on (K : Set E) (U : E → F)
    (hU : ContinuousOn U K)
    (p : E) (q : F) (x : E) (hx : ‖x-p‖ < ‖U x-q‖)
    (T : ℝ) (hT : 1 ≤ T)
    (hpath : MapsTo (fun a : ℝ => p + a • (x-p)) (Icc 1 T) K)
    (hboundary : ‖U (p + T • (x-p))-q‖ ≤ ‖p + T • (x-p)-p‖) :
    ∃ b ∈ K, ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      ‖U b-q‖ = ‖b-p‖ ∧ x = (1-t) • p + t • b := by
  let f : ℝ → ℝ := fun a => ‖U (p + a • (x-p))-q‖ - ‖p + a • (x-p)-p‖
  have hpathc : Continuous (fun a : ℝ => p + a • (x-p)) := by fun_prop
  have hc : ContinuousOn f (Icc 1 T) := by
    unfold f
    exact ((hU.comp hpathc.continuousOn hpath).sub continuousOn_const).norm.sub
      (by fun_prop)
  have hf₁ : 0 < f 1 := by
    change 0 < ‖U (p + (1:ℝ) • (x-p))-q‖ - ‖p + (1:ℝ) • (x-p)-p‖
    rw [one_smul, add_sub_cancel]
    exact sub_pos.mpr hx
  have hfT : f T ≤ 0 := sub_nonpos.mpr hboundary
  obtain ⟨a, ha, haz⟩ := intermediate_value_Icc' hT hc
    (show (0:ℝ) ∈ Icc (f T) (f 1) from ⟨hfT,hf₁.le⟩)
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha.1
  refine ⟨p + a • (x-p), hpath ha, a⁻¹,
    ⟨inv_nonneg.mpr ha₀.le, inv_le_one_of_one_le₀ ha.1⟩,
    sub_eq_zero.mp haz, ?_⟩
  rw [smul_add, smul_smul, inv_mul_cancel₀ ha₀.ne', one_smul]
  module

/-- Metric one-point correction on a domain with ray exits. The output
preserves every previously short marked value in the domain. -/
theorem one_point_correction_on (K : Set E) (U : E → F)
    (hU : LipschitzOnWith 1 U K)
    (p : E) (q : F) (hpK : p ∈ K)
    (hcontact : ∃ b ∈ K, ‖U b-q‖ = ‖b-p‖)
    (hescape : ∀ x ∈ K, x ≠ p → ∃ T : ℝ, 1 ≤ T ∧
      MapsTo (fun a : ℝ => p + a • (x-p)) (Icc 1 T) K ∧
      ‖U (p + T • (x-p))-q‖ ≤ ‖p + T • (x-p)-p‖) :
    ∃ V : E → F, LipschitzOnWith 1 V K ∧ V p = q ∧
      (∀ x ∈ K, ‖U x-q‖ ≤ ‖x-p‖ → V x = U x) ∧
      ∀ x ∈ K, CorrectionGraphOn K U p q x (V x) := by
  classical
  have hp : CorrectionGraphOn K U p q p q := by
    obtain ⟨b,hbK,hb⟩ := hcontact
    exact Or.inr ⟨b,hbK,0,by simp,hb,by simp,by simp⟩
  have hex : ∀ x ∈ K, ∃ v, CorrectionGraphOn K U p q x v := by
    intro x hxK
    by_cases h : ‖U x-q‖ ≤ ‖x-p‖
    · exact ⟨U x, Or.inl ⟨hxK,h,rfl⟩⟩
    · by_cases hxp : x = p
      · subst x; exact ⟨q,hp⟩
      obtain ⟨T,hT,hpath,hout⟩ := hescape x hxK hxp
      obtain ⟨b,hbK,t,ht,hb,hx⟩ :=
        correction_ray_contact_on K U hU.continuousOn p q x (lt_of_not_ge h) T hT hpath hout
      exact ⟨(1-t) • q + t • U b, Or.inr ⟨b,hbK,t,ht,hb,hx,rfl⟩⟩
  let V : E → F := fun x => if hx : x ∈ K then Classical.choose (hex x hx) else U x
  have hV : ∀ x ∈ K, CorrectionGraphOn K U p q x (V x) := by
    intro x hx
    simp only [V, dite_eq_left hx]
    exact Classical.choose_spec (hex x hx)
  have huniq : ∀ x ∈ K, ∀ v, CorrectionGraphOn K U p q x v → V x = v := by
    intro x hx v hv
    have h := correctionGraphOn_short K U hU p q (hV x hx) hv
    rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  refine ⟨V,LipschitzOnWith.of_dist_le_mul ?_,huniq p hpK q hp,?_,hV⟩
  · intro x hx y hy
    simpa [dist_eq_norm] using correctionGraphOn_short K U hU p q (hV x hx) (hV y hy)
  · intro x hx h
    exact huniq x hx (U x) (Or.inl ⟨hx,h,rfl⟩)

omit [InnerProductSpace ℝ F] in
/-- Every nonconstant ray through a point of a compact convex domain
has a farthest point in the domain, lying on its boundary. -/
theorem compact_convex_ray_exit (K : Set E) (hK : IsCompact K)
    (hconv : Convex ℝ K) (p x : E) (hp : p ∈ K) (hx : x ∈ K) (hne : x ≠ p) :
    ∃ T : ℝ, 1 ≤ T ∧
      MapsTo (fun a : ℝ => p + a • (x-p)) (Icc 1 T) K ∧
      p + T • (x-p) ∈ K ∧ p + T • (x-p) ∉ interior K := by
  let ray : ℝ → E := fun a => p+a • (x-p)
  have hr : Continuous ray := by unfold ray; fun_prop
  have hnorm : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨C,hC⟩ := (hK.image (f := fun y : E => ‖y-p‖)
    (by fun_prop)).bddAbove
  let B := max 2 (C / ‖x-p‖ + 1)
  have hB : 1 ≤ B := le_trans (by norm_num) (le_max_left _ _)
  have hbound : ∀ a : ℝ, 1 ≤ a → ray a ∈ K → a < B := by
    intro a ha haK
    have h := hC (show ‖ray a-p‖ ∈ (fun y : E => ‖y-p‖) '' K from ⟨ray a,haK,rfl⟩)
    rw [show ray a-p = a • (x-p) by dsimp [ray]; abel,
      norm_smul, Real.norm_of_nonneg (zero_le_one.trans ha)] at h
    have h' : a ≤ C / ‖x-p‖ := (le_div_iff₀ hnorm).mpr h
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let S := Icc 1 B ∩ ray ⁻¹' K
  have hScomp : IsCompact S := isCompact_Icc.inter_right (hK.isClosed.preimage hr)
  have h1 : (1:ℝ) ∈ S := ⟨⟨le_rfl,hB⟩,by simpa [ray] using hx⟩
  obtain ⟨T,hT⟩ := hScomp.exists_isGreatest ⟨1,h1⟩
  have hT₁ : 1 ≤ T := hT.1.1.1
  have hTK : ray T ∈ K := hT.1.2
  refine ⟨T,hT₁,?_,hTK,?_⟩
  · intro a ha
    have ha' : a/T ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (zero_le_one.trans ha.1) (zero_le_one.trans hT₁),
        (div_le_one (zero_lt_one.trans_le hT₁)).2 ha.2⟩
    have h := hconv.add_smul_sub_mem hp hTK ha'
    have hT₀ : T ≠ 0 := (zero_lt_one.trans_le hT₁).ne'
    rw [show ray T-p = T • (x-p) by dsimp [ray]; abel, smul_smul,
      div_mul_cancel₀ _ hT₀] at h
    exact h
  · change ray T ∉ interior K
    intro hTi
    have hmem : T ∈ ray ⁻¹' interior K := hTi
    have hn : ray ⁻¹' interior K ∈ nhds T :=
      (isOpen_interior.preimage hr).mem_nhds hmem
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hn
    let t := T+d/2
    have htT : T < t := by dsimp [t]; linarith
    have htball : t ∈ Metric.ball T d := by
      rw [Metric.mem_ball, Real.dist_eq, show t-T = d/2 by dsimp [t]; ring,
        abs_of_pos (half_pos hd)]
      linarith
    have htK : ray t ∈ K := interior_subset (hball htball)
    have ht₁ : 1 ≤ t := hT₁.trans htT.le
    have htB : t < B := hbound t ht₁ htK
    exact htT.not_ge (hT.2 (show t ∈ S from ⟨⟨ht₁,htB.le⟩,htK⟩))

/-- Metric correction on a compact convex cell when the boundary is
already short relative to the prescribed pair. -/
theorem one_point_correction_convex (K : Set E) (hK : IsCompact K)
    (hconv : Convex ℝ K) (U : E → F) (hU : LipschitzOnWith 1 U K)
    (p : E) (q : F) (hp : p ∈ K)
    (hnontriv : ∃ x ∈ K, x ≠ p)
    (hboundary : ∀ x ∈ K, x ∉ interior K → ‖U x-q‖ ≤ ‖x-p‖) :
    ∃ V : E → F, LipschitzOnWith 1 V K ∧ V p = q ∧
      (∀ x ∈ K, ‖U x-q‖ ≤ ‖x-p‖ → V x = U x) ∧
      ∀ x ∈ K, CorrectionGraphOn K U p q x (V x) := by
  have hcontact : ∃ b ∈ K, ‖U b-q‖ = ‖b-p‖ := by
    by_cases heq : U p = q
    · exact ⟨p,hp,by simp [heq]⟩
    obtain ⟨x,hx,hne⟩ := hnontriv
    obtain ⟨T,hT,hmap,hTK,hTi⟩ := compact_convex_ray_exit K hK hconv p x hp hx hne
    let b := p + T • (x-p)
    let path : ℝ → E := fun t => p + t • (b-p)
    have hpath : MapsTo path (Icc 0 1) K := fun t ht => hconv.add_smul_sub_mem hp hTK ht
    have hpc : Continuous path := by unfold path; fun_prop
    let f : ℝ → ℝ := fun t => ‖U (path t)-q‖-‖path t-p‖
    have hfc : ContinuousOn f (Icc 0 1) :=
      ((hU.continuousOn.comp hpc.continuousOn hpath).sub continuousOn_const).norm.sub
        (by fun_prop)
    have hf0 : 0 ≤ f 0 := by simp [f,path]
    have hf1 : f 1 ≤ 0 := by
      simpa [f,path,b,one_smul,add_sub_cancel] using sub_nonpos.mpr (hboundary _ hTK hTi)
    obtain ⟨t,ht,hft⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hfc
      (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨hf1,hf0⟩)
    exact ⟨path t,hpath ht,sub_eq_zero.mp hft⟩
  apply one_point_correction_on K U hU p q hp hcontact
  intro x hx hne
  obtain ⟨T,hT,hmap,hTK,hTi⟩ := compact_convex_ray_exit K hK hconv p x hp hx hne
  exact ⟨T,hT,hmap,hboundary _ hTK hTi⟩

/-- A finite list of pairwise short marked values can be imposed in a
compact convex cell while preserving the original boundary values.

This is the metric part of the repeated correction construction in §3.
It does not yet assert a common finite piecewise-isometric subdivision. -/
theorem finite_mark_correction {ι : Type*} (I : Finset ι)
    (K : Set E) (hK : IsCompact K) (hconv : Convex ℝ K)
    (U : E → F) (hU : LipschitzOnWith 1 U K)
    (p : ι → E) (q : ι → F)
    (hp : ∀ i ∈ I, p i ∈ K)
    (hother : ∀ i ∈ I, ∃ x ∈ K, x ≠ p i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hboundary : ∀ x ∈ K, x ∉ interior K →
      ∀ i ∈ I, ‖U x-q i‖ ≤ ‖x-p i‖) :
    ∃ V : E → F, LipschitzOnWith 1 V K ∧
      (∀ x ∈ K, x ∉ interior K → V x = U x) ∧
      ∀ i ∈ I, V (p i) = q i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨U,hU,fun _ _ _ => rfl,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨W,hW,hWboundary,hWmarks⟩ := ih
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hother j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hpair j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk))
      (fun x hx hxi j hj => hboundary x hx hxi j (Finset.mem_insert_of_mem hj))
    have hb : ∀ x ∈ K, x ∉ interior K → ‖W x-q i‖ ≤ ‖x-p i‖ := by
      intro x hx hxi
      rw [hWboundary x hx hxi]
      exact hboundary x hx hxi i (Finset.mem_insert_self _ _)
    obtain ⟨V,hV,hVi,hVkeep,_⟩ :=
      one_point_correction_convex K hK hconv W hW (p i) (q i)
        (hp i (Finset.mem_insert_self _ _))
        (hother i (Finset.mem_insert_self _ _)) hb
    refine ⟨V,hV,?_,?_⟩
    · intro x hx hxi
      exact (hVkeep x hx (hb x hx hxi)).trans (hWboundary x hx hxi)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hVi
      · rw [hVkeep (p j) (hp j (Finset.mem_insert_of_mem hj)), hWmarks j hj]
        rw [hWmarks j hj]
        exact hpair j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)

/-- Agreement at the vertices of a distance-preserving weighted
configuration forces agreement at every convex combination, used to
synchronize the maps in overlapping charts in §3. -/
theorem rigid_barycenter {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (p : ι → E) (q : ι → F)
    (ha : ∑ i, a i = 1) (hn : ∀ i, 0 ≤ a i)
    (hmetric : ∀ i j, ‖p i-p j‖ = ‖q i-q j‖)
    (v : F) (hshort : ∀ i, ‖v-q i‖ ≤ ‖barycenter a p-p i‖) :
    v = barycenter a q := by
  have h := join_short (fun _ : Unit => (1:ℝ)) a
    (fun _ => barycenter a p) p (fun _ => v) q
    (by simp) ha (by simp) hn (by simp) hmetric (by intro i j; exact hshort j)
  have h' : ‖v-barycenter a q‖ ≤ 0 := by
    simpa [barycenter] using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h')

/-- A cone whose base is an exact contact subset of an old isometric
piece. The base need not be full dimensional. -/
def CorrectionCone (K : Set E) (U : E → F) (p : E) (q : F) : Set E :=
  {x | ∃ b ∈ K, ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      ‖U b-q‖ = ‖b-p‖ ∧ x = (1-t) • p + t • b}

/-- The actual corrected map is metric-exact on every cone over a
contact subset of an old distance-preserving piece. -/
theorem correction_cone_isometric_on (K C : Set E) (hsub : C ⊆ K)
    (hconv : Convex ℝ K) (p : E) (hp : p ∈ K) (q : F)
    (U V : E → F) (hU : LipschitzOnWith 1 U K)
    (hV : ∀ x ∈ K, CorrectionGraphOn K U p q x (V x))
    (hiso : ∀ x ∈ C, ∀ y ∈ C, ‖U x-U y‖ = ‖x-y‖) :
    ∀ x ∈ CorrectionCone C U p q, ∀ y ∈ CorrectionCone C U p q,
      ‖V x-V y‖ = ‖x-y‖ := by
  have hv : ∀ b ∈ K, ∀ t : ℝ, t ∈ Icc 0 1 → ‖U b-q‖ = ‖b-p‖ →
      V ((1-t) • p+t • b) = (1-t) • q+t • U b := by
    intro b hb t ht he
    have hx : (1-t) • p+t • b ∈ K := hconv hp hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have h := correctionGraphOn_short K U hU p q (hV _ hx)
      (Or.inr ⟨b,hb,t,ht,he,rfl,rfl⟩)
    rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  intro x hx y hy
  obtain ⟨b,hb,t,ht,he,rfl⟩ := hx
  obtain ⟨b',hb',s,hs,he',rfl⟩ := hy
  rw [hv b (hsub hb) t ht he, hv b' (hsub hb') s hs he']
  exact (exact_contact_cone p b b' q (U b) (U b') t s ht hs
    he.symm he'.symm (hiso b hb b' hb').symm).symm

/-- Finite metric-isometric cover after one correction. The pieces consist
of the unmodified part of each old piece and its contact cone. Proving
these sets are finite polyhedral cells is a separate geometric task. -/
theorem correction_finite_isometric_cover {ι : Type*} [Fintype ι]
    (K : Set E) (hconv : Convex ℝ K) (p : E) (hp : p ∈ K) (q : F)
    (U V : E → F) (hU : LipschitzOnWith 1 U K)
    (hV : ∀ x ∈ K, CorrectionGraphOn K U p q x (V x))
    (C : ι → Set E) (hsub : ∀ i, C i ⊆ K) (hcover : K ⊆ ⋃ i, C i)
    (hiso : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ‖U x-U y‖ = ‖x-y‖) :
    ∃ D : ι × Bool → Set E,
      (∀ i, D i ⊆ K) ∧ K ⊆ ⋃ i, D i ∧
      ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ‖V x-V y‖ = ‖x-y‖ := by
  let D : ι × Bool → Set E := fun i =>
    if i.2 then CorrectionCone (C i.1) U p q
    else {x ∈ C i.1 | ‖U x-q‖ ≤ ‖x-p‖}
  refine ⟨D,?_,?_,?_⟩
  · rintro ⟨i,b⟩
    cases b
    · exact fun x hx => hsub i hx.1
    · intro x hx
      obtain ⟨b,hb,t,ht,_,rfl⟩ := (show x ∈ CorrectionCone (C i) U p q from hx)
      exact hconv hp (hsub i hb) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · intro x hx
    rcases hV x hx with ⟨_,hgood,_⟩ | ⟨b,hb,t,ht,he,hxb,_⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
      exact mem_iUnion.mpr ⟨(i,false),show x ∈ D (i,false) from ⟨hi,hgood⟩⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hb)
      exact mem_iUnion.mpr ⟨(i,true),show x ∈ D (i,true) from ⟨b,hi,t,ht,he,hxb⟩⟩
  · rintro ⟨i,b⟩
    cases b
    · intro x hx y hy
      have hx' : x ∈ C i ∧ ‖U x-q‖ ≤ ‖x-p‖ := hx
      have hy' : y ∈ C i ∧ ‖U y-q‖ ≤ ‖y-p‖ := hy
      have hfix : ∀ z ∈ C i, ‖U z-q‖ ≤ ‖z-p‖ → V z = U z := by
        intro z hz hg
        have h := correctionGraphOn_short K U hU p q (hV z (hsub i hz))
          (Or.inl ⟨hsub i hz,hg,rfl⟩)
        rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
        exact h
      rw [hfix x hx'.1 hx'.2,hfix y hy'.1 hy'.2]
      exact hiso i x hx'.1 y hy'.1
    · exact correction_cone_isometric_on K (C i) (hsub i) hconv p hp q U V hU hV (hiso i)

/-- Along a straight segment on which the old map is affine and isometric,
the squared contact defect is affine. Thus the nonviolating half and
contact section of a polyhedral piece are linear cuts, as in §3. -/
theorem affine_contact_defect (p x y : E) (q u v : F) (t : ℝ)
    (h : ‖x-y‖ = ‖u-v‖) :
    ‖(1-t) • x+t • y-p‖^2 - ‖(1-t) • u+t • v-q‖^2 =
      (1-t)*(‖x-p‖^2-‖u-q‖^2) + t*(‖y-p‖^2-‖v-q‖^2) := by
  have hxy : ‖x-y‖^2 = ‖u-v‖^2 := by rw [h]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hxy
  rw [show (1-t) • x+t • y-p = (1-t) • (x-p)+t • (y-p) by module,
    show (1-t) • u+t • v-q = (1-t) • (u-q)+t • (v-q) by module]
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm y p, real_inner_comm v q]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  ring_nf at *
  nlinarith only [hxy, congrArg (fun z : ℝ => t*z) hxy,
    congrArg (fun z : ℝ => t^2*z) hxy]

/-- A repeated finite correction preserves a finite cover by
distance-preserving pieces. This does not yet establish polyhedrality
of the pieces or the existence of a compatible simplicial subdivision. -/
theorem finite_mark_correction_isometric_cover {ι : Type*} (I : Finset ι)
    (K : Set E) (hK : IsCompact K) (hconv : Convex ℝ K)
    (U : E → F) (hU : LipschitzOnWith 1 U K)
    (p : ι → E) (q : ι → F)
    (hp : ∀ i ∈ I, p i ∈ K)
    (hother : ∀ i ∈ I, ∃ x ∈ K, x ≠ p i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hboundary : ∀ x ∈ K, x ∉ interior K →
      ∀ i ∈ I, ‖U x-q i‖ ≤ ‖x-p i‖)
    (C : Finset (Set E)) (hsub : ∀ c ∈ C, c ⊆ K)
    (hcover : ∀ x ∈ K, ∃ c ∈ C, x ∈ c)
    (hiso : ∀ c ∈ C, ∀ x ∈ c, ∀ y ∈ c, ‖U x-U y‖ = ‖x-y‖) :
    ∃ V : E → F, LipschitzOnWith 1 V K ∧
      (∀ x ∈ K, x ∉ interior K → V x = U x) ∧
      (∀ i ∈ I, V (p i) = q i) ∧
      ∃ D : Finset (Set E), (∀ d ∈ D, d ⊆ K) ∧
        (∀ x ∈ K, ∃ d ∈ D, x ∈ d) ∧
        ∀ d ∈ D, ∀ x ∈ d, ∀ y ∈ d, ‖V x-V y‖ = ‖x-y‖ := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨U,hU,fun _ _ _ => rfl,by simp,C,hsub,hcover,hiso⟩
  | @insert i J hi ih =>
    obtain ⟨W,hW,hWboundary,hWmarks,C',hC'sub,hC'cover,hC'iso⟩ := ih
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hother j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hpair j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk))
      (fun x hx hxi j hj => hboundary x hx hxi j (Finset.mem_insert_of_mem hj))
    have hb : ∀ x ∈ K, x ∉ interior K → ‖W x-q i‖ ≤ ‖x-p i‖ := by
      intro x hx hxi
      rw [hWboundary x hx hxi]
      exact hboundary x hx hxi i (Finset.mem_insert_self _ _)
    obtain ⟨V,hV,hVi,hVkeep,hVgraph⟩ :=
      one_point_correction_convex K hK hconv W hW (p i) (q i)
        (hp i (Finset.mem_insert_self _ _))
        (hother i (Finset.mem_insert_self _ _)) hb
    have hcover' : K ⊆ ⋃ c : C', c.val := by
      intro x hx
      obtain ⟨c,hc,hxc⟩ := hC'cover x hx
      exact mem_iUnion.mpr ⟨⟨c,hc⟩,hxc⟩
    obtain ⟨D,hDsub,hDcover,hDiso⟩ := correction_finite_isometric_cover K hconv (p i)
      (hp i (Finset.mem_insert_self _ _)) (q i) W V hW hVgraph
      (fun c : C' => c.val) (fun c => hC'sub _ c.property) hcover'
      (fun c => hC'iso _ c.property)
    refine ⟨V,hV,?_,?_,Finset.univ.image D,?_,?_,?_⟩
    · intro x hx hxi
      exact (hVkeep x hx (hb x hx hxi)).trans (hWboundary x hx hxi)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hVi
      · rw [hVkeep (p j) (hp j (Finset.mem_insert_of_mem hj)), hWmarks j hj]
        rw [hWmarks j hj]
        exact hpair j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
    · intro d hd
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
      exact hDsub a
    · intro x hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp (hDcover hx)
      exact ⟨D a,Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩,ha⟩
    · intro d hd
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
      exact hDiso a

end OnePoint
end PL

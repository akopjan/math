module

public import ConeTube
public import OrthogonalRest
public import NormalFrames
public import ExteriorRetraction
public import UniformFan

@[expose] public section

/-! The pole of the conical form around an unprocessed face `τ` with cofaces:
a smooth unit normal field `e` near the admissible set of `τ`, whose opposite
direction stays away from the whole transverse fan. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Uniform constants -/

theorem uniform_large {ι : Type*} [Finite ι] {p : ι → ℝ → Prop}
    (hm : ∀ i a b, a ≤ b → p i a → p i b) (h : ∀ i, ∃ a > 0, p i a) : ∃ a > 0, ∀ i, p i a := by
  cases nonempty_fintype ι
  choose a ha hp using h
  have h0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => (ha i).le
  refine ⟨1+∑ i, a i,by linarith,fun i => hm i _ _ ?_ (hp i)⟩
  have := Finset.single_le_sum (f := a) (fun i _ => (ha i).le) (Finset.mem_univ i)
  linarith

theorem uniform_small {ι : Type*} [Finite ι] {p : ι → ℝ → Prop}
    (hm : ∀ i a b, 0 < b → b ≤ a → p i a → p i b) (h : ∀ i, ∃ a > 0, p i a) :
    ∃ a > 0, ∀ i, p i a := by
  cases nonempty_fintype ι
  choose a ha hp using h
  have h0 : 0 ≤ ∑ i, (a i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le
  have h1 : 0 < 1+∑ i, (a i)⁻¹ := by linarith
  refine ⟨(1+∑ i, (a i)⁻¹)⁻¹,inv_pos.mpr h1,fun i => hm i _ _ (inv_pos.mpr h1) ?_ (hp i)⟩
  have := Finset.single_le_sum (f := fun i => (a i)⁻¹) (fun i _ => (inv_pos.mpr (ha i)).le)
    (Finset.mem_univ i)
  exact inv_le_of_inv_le₀ (ha i) (by linarith)

theorem compact_small {E : Type*} [TopologicalSpace E] {C : Set E} (hC : IsCompact C)
    {p : E → ℝ → Prop} (hm : ∀ s a b, 0 < b → b ≤ a → p s a → p s b)
    (h : ∀ s ∈ C, ∃ a > 0, ∀ᶠ z in 𝓝 s, p z a) : ∃ a > 0, ∀ s ∈ C, p s a := by
  refine hC.induction_on (p := fun S => ∃ a > 0, ∀ s ∈ S, p s a) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S S' hS ⟨a,ha,h1⟩; exact ⟨a,ha,fun s hs => h1 s (hS hs)⟩
  · rintro S S' ⟨a,ha,h1⟩ ⟨b,hb,h2⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    rintro s (hs | hs)
    · exact hm s _ _ (lt_min ha hb) (min_le_left _ _) (h1 s hs)
    · exact hm s _ _ (lt_min ha hb) (min_le_right _ _) (h2 s hs)
  · intro s hs
    obtain ⟨a,ha,h1⟩ := h s hs
    exact ⟨{z | p z a},mem_nhdsWithin_of_mem_nhds h1,a,ha,fun z hz => hz⟩

/-! ### Algebra of the pole -/

section Algebra
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Tilting the opposite of `q` by a normal direction. -/
theorem pole_alg {q ν : F} (hq : ‖q‖ = 1) (hν : ‖ν‖ = 1) (h0 : ⟪q,ν⟫ = 0) {a k : ℝ} (ha : 0 < a)
    (hak : a ≤ k/2) (hk : k ≤ 1) :
    ‖(-(√(1+a^2))⁻¹) • (q+a • ν)‖ = 1 ∧
      (∀ w, ⟪ν,w⟫ = 0 →
        (1-(√(1+a^2))⁻¹)*‖w‖ ≤ poleHeight ((-(√(1+a^2))⁻¹) • (q+a • ν)) w) ∧
      ∀ w, ⟪q,w⟫ ≤ (1-k)*‖w‖ →
        k/2*‖w‖ ≤ poleHeight ((-(√(1+a^2))⁻¹) • (q+a • ν)) w := by
  have hs : 0 < 1+a^2 := by positivity
  set D := √(1+a^2) with hD
  have hD0 : 0 < D := Real.sqrt_pos.mpr hs
  have hD2 : D^2 = 1+a^2 := Real.sq_sqrt hs.le
  have hD1 : 1 ≤ D := by
    by_contra h
    have : D^2 < 1 := by nlinarith
    nlinarith [sq_nonneg a]
  have hi : 0 < D⁻¹ := inv_pos.mpr hD0
  have hi1 : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1
  have hn : ‖q+a • ν‖ = D := by
    have h1 : ‖q+a • ν‖^2 = D^2 := by
      rw [norm_add_sq_real,inner_smul_right,h0,norm_smul,hq,hν,Real.norm_eq_abs,hD2,mul_one,sq_abs]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) hD0.le two_ne_zero).mp h1
  have hin (w : F) : ⟪(-D⁻¹) • (q+a • ν),w⟫ = -(D⁻¹*(⟪q,w⟫+a*⟪ν,w⟫)) := by
    rw [inner_smul_left,inner_add_left,inner_smul_left]; simp
  refine ⟨?_,fun w hw => ?_,fun w hw => ?_⟩
  · rw [norm_smul,hn,norm_neg,Real.norm_eq_abs,abs_of_pos hi,inv_mul_cancel₀ hD0.ne']
  · unfold poleHeight
    rw [hin,hw,mul_zero,add_zero]
    have h1 : ⟪q,w⟫ ≤ ‖w‖ := by
      have := real_inner_le_norm q w; rwa [hq,one_mul] at this
    have := mul_le_mul_of_nonneg_left h1 hi.le
    linarith
  · unfold poleHeight
    rw [hin]
    have h1 : ⟪ν,w⟫ ≤ ‖w‖ := by
      have := real_inner_le_norm ν w; rwa [hν,one_mul] at this
    have h2 : ⟪q,w⟫+a*⟪ν,w⟫ ≤ (1-k/2)*‖w‖ := by
      have h3 := mul_le_mul_of_nonneg_left h1 ha.le
      have h4 := mul_le_mul_of_nonneg_right hak (norm_nonneg w)
      linarith
    have h5 : 0 ≤ (1-k/2)*‖w‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have h6 : D⁻¹*(⟪q,w⟫+a*⟪ν,w⟫) ≤ (1-k/2)*‖w‖ :=
      (mul_le_mul_of_nonneg_left h2 hi.le).trans (mul_le_of_le_one_left h5 hi1)
    linarith

/-- A ray at positive distance from `q` makes a definite angle with `q`. -/
theorem pole_angle {q w : F} {c M : ℝ} (hc : 0 < c) (hM : ‖q‖ ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → c ≤ ‖q-t • w‖) :
    ⟪q,w⟫ ≤ (1-c^2/(2*M^2))*(‖q‖*‖w‖) := by
  have h0 := h 0 le_rfl
  rw [zero_smul,sub_zero] at h0
  have hq : 0 < ‖q‖ := hc.trans_le h0
  have hM0 : 0 < M := hq.trans_le hM
  set k := c^2/(2*M^2) with hk
  have hkM : k*(2*M^2) = c^2 := by rw [hk]; field_simp
  have hq2 : ‖q‖^2 ≤ M^2 := pow_le_pow_left₀ hq.le hM 2
  have hc2 : c^2 ≤ ‖q‖^2 := pow_le_pow_left₀ hc.le h0 2
  have hk0 : 0 ≤ k := by positivity
  have hk1 : 2*k ≤ 1 := by
    have : 2*k*M^2 ≤ 1*M^2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hr : 0 ≤ (1-k)*(‖q‖*‖w‖) := mul_nonneg (by linarith) (by positivity)
  by_cases hp : ⟪q,w⟫ ≤ 0
  · exact hp.trans hr
  push_neg at hp
  have hw : 0 < ‖w‖ := by
    rw [norm_pos_iff]; rintro rfl; simp at hp
  have h1 := h (⟪q,w⟫/‖w‖^2) (by positivity)
  have h2 : ‖q-(⟪q,w⟫/‖w‖^2) • w‖^2 = ‖q‖^2-⟪q,w⟫^2/‖w‖^2 := by
    rw [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp
    ring
  have h3 : c^2 ≤ ‖q‖^2-⟪q,w⟫^2/‖w‖^2 := by
    rw [← h2]; exact pow_le_pow_left₀ hc.le h1 2
  have h4 : ⟪q,w⟫^2 ≤ (‖q‖^2-c^2)*‖w‖^2 := by
    have h5 : ⟪q,w⟫^2/‖w‖^2 ≤ ‖q‖^2-c^2 := by linarith
    rwa [div_le_iff₀ (by positivity)] at h5
  refine le_of_sq_le_sq ?_ hr
  have h5 : ‖q‖^2-c^2 ≤ (1-2*k)*‖q‖^2 := by nlinarith
  have h6 : (1-2*k)*‖q‖^2 ≤ (1-k)^2*‖q‖^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg k]) (sq_nonneg _)
  calc ⟪q,w⟫^2 ≤ (‖q‖^2-c^2)*‖w‖^2 := h4
    _ ≤ (1-k)^2*‖q‖^2*‖w‖^2 := mul_le_mul_of_nonneg_right (h5.trans h6) (sq_nonneg _)
    _ = ((1-k)*(‖q‖*‖w‖))^2 := by ring

theorem poleHeight_near {e e' w w' : F} (he : ‖e‖ = 1) {δ : ℝ} (h1 : ‖e'-e‖ ≤ δ)
    (h2 : ‖w'-w‖ ≤ δ*‖w‖) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {κ : ℝ} (hκ : κ*‖w‖ ≤ poleHeight e w)
    {κ' : ℝ} (hκ' : 0 ≤ κ') (h : κ'*(1+δ)+4*δ ≤ κ) : κ'*‖w'‖ ≤ poleHeight e' w' := by
  have a1 : ‖w'‖ ≤ (1+δ)*‖w‖ := by
    have := norm_add_le w (w'-w); rw [add_sub_cancel] at this; linarith
  have a2 : ‖w‖ ≤ ‖w'‖+δ*‖w‖ := by
    have := norm_sub_le w' (w'-w); rw [sub_sub_cancel] at this; linarith
  have a3 : ⟪e',w'⟫ = ⟪e,w⟫+⟪e,w'-w⟫+⟪e'-e,w'⟫ := by
    rw [inner_sub_right,inner_sub_left]; ring
  have a4 := (abs_le.mp (abs_real_inner_le_norm e (w'-w))).1
  have a5 := (abs_le.mp (abs_real_inner_le_norm (e'-e) w')).1
  rw [he,one_mul] at a4
  have a6 : ‖e'-e‖*‖w'‖ ≤ δ*(2*‖w‖) := by
    refine mul_le_mul h1 (a1.trans ?_) (norm_nonneg _) hδ
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have a7 := mul_le_mul_of_nonneg_left a1 hκ'
  have a8 := mul_le_mul_of_nonneg_right h (norm_nonneg w)
  unfold poleHeight at hκ ⊢
  rw [a3]
  nlinarith

end Algebra

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-! ### Transverse parts -/

/-- Transverse part of a vector of a coface. -/
def Polyhedron.tr (X : Polyhedron n) (τ σ : X.K.faces) (u : PL.𝔼 X.m) : PL.𝔼 X.m :=
  u-X.axPart τ σ u

/-- The transverse part in the chart. -/
def Polyhedron.trv (X : Polyhedron n) (τ σ : X.K.faces) (u : PL.𝔼 X.m) : PL.𝔼 n :=
  X.perpLin τ σ (X.lin σ u)

/-- Directions of a coface at the centre of `τ`. -/
def Polyhedron.sec (X : Polyhedron n) (τ σ : X.K.faces) : Set (PL.𝔼 X.m) :=
  tangentSector σ.val (X.ctr τ)

theorem ctr_interior (τ : X.K.faces) : X.ctr τ ∈ intrinsicInterior ℝ (simplex τ.val) := by
  have hne := X.K.nonempty_of_mem_faces τ.property
  have hk : (0:ℝ) < τ.val.card := by exact_mod_cast hne.card_pos
  have h := positive_weights_intrinsicInterior τ.val hne (fun _ => (τ.val.card:ℝ)⁻¹)
    (fun _ _ => inv_pos.mpr hk) (by
      rw [Finset.sum_const,nsmul_eq_mul]; exact mul_inv_cancel₀ hk.ne')
  rw [← Finset.smul_sum] at h
  exact h

theorem ctr_face (h : X.ctr τ ∈ simplex σ.val) : τ.val ⊆ σ.val := by
  classical
  intro v hv
  have hne := X.K.nonempty_of_mem_faces τ.property
  have hk : (0:ℝ) < τ.val.card := by exact_mod_cast hne.card_pos
  have h1 := positive_weight_mem_common_face X τ σ (fun v : τ.val => v.val)
    (fun _ => (τ.val.card:ℝ)⁻¹) (fun _ => (inv_pos.mpr hk).le)
    (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      exact mul_inv_cancel₀ hk.ne')
    (fun v => subset_convexHull ℝ _ v.property)
    (by
      have : ∑ v : τ.val, (τ.val.card:ℝ)⁻¹ • v.val = X.ctr τ := by
        unfold Polyhedron.ctr simplexBarycenter
        rw [← Finset.smul_sum]
        congr 1
        exact Finset.sum_coe_sort τ.val (fun v => v)
      rw [this]; exact ⟨X.ctr_mem τ,h⟩) ⟨v,hv⟩ (inv_pos.mpr hk)
  have hv1 : ({v} : Finset (PL.𝔼 X.m)) ∈ X.K.faces :=
    X.K.down_closed τ.property (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have h2 : v ∈ convexHull ℝ (σ.val : Set (PL.𝔼 X.m)) ∩
      convexHull ℝ (({v} : Finset (PL.𝔼 X.m)) : Set (PL.𝔼 X.m)) :=
    ⟨h1.2,subset_convexHull ℝ _ (by simp)⟩
  rw [X.K.convexHull_inter_convexHull σ.property hv1,← Finset.coe_inter] at h2
  obtain ⟨w,hw⟩ := convexHull_nonempty_iff.mp ⟨v,h2⟩
  have h3 := Finset.mem_inter.mp (Finset.mem_coe.mp hw)
  exact (Finset.mem_singleton.mp h3.2) ▸ h3.1

theorem tr_sec (h : τ.val ⊆ σ.val) {u : PL.𝔼 X.m} (hu : u ∈ X.sec τ σ) : X.tr τ σ u ∈ X.sec τ σ := by
  unfold Polyhedron.tr
  rw [sub_eq_add_neg]
  exact sector_add_axis h (ctr_interior τ) hu (Submodule.neg_mem _ (axPart_mem _))

theorem zero_sec (h : τ.val ⊆ σ.val) : (0 : PL.𝔼 X.m) ∈ X.sec τ σ := by
  have := sub_mem_sector (simplex_mono h (X.ctr_mem τ)) (simplex_mono h (X.ctr_mem τ))
  rwa [sub_self] at this

theorem tr_zero : X.tr τ σ 0 = 0 := by unfold Polyhedron.tr; rw [map_zero,sub_zero]

theorem trv_zero : X.trv τ σ 0 = 0 := by unfold Polyhedron.trv; rw [map_zero,map_zero]

theorem tr_smul (a : ℝ) (u : PL.𝔼 X.m) : X.tr τ σ (a • u) = a • X.tr τ σ u := by
  unfold Polyhedron.tr; rw [map_smul,smul_sub]

theorem trv_smul (a : ℝ) (u : PL.𝔼 X.m) : X.trv τ σ (a • u) = a • X.trv τ σ u := by
  unfold Polyhedron.trv; rw [map_smul,map_smul]

theorem lin_tr (h : τ.val ⊆ σ.val) (u : PL.𝔼 X.m) : X.lin σ (X.tr τ σ u) = X.trv τ σ u :=
  lin_trPart h u

theorem trv_tr (h : τ.val ⊆ σ.val) (u : PL.𝔼 X.m) : X.trv τ σ (X.tr τ σ u) = X.trv τ σ u := by
  have h1 := lin_tr h u
  unfold Polyhedron.trv at h1 ⊢
  rw [h1,perpLin_perpLin]

theorem perp_chart (y : PL.𝔼 X.m) : X.perp τ σ (X.chart σ y) = X.trv τ σ (y-X.ctr τ) := by
  unfold Polyhedron.perp Polyhedron.trv; rw [X.lin_sub]

/-- Two cofaces: coherent maps and radii are Lipschitz in the common
realization. -/
theorem fan_pair {st : SkeletonState X N} (hτ : τ.val ∉ st.S) (h1 : τ.val ⊆ σ.val)
    (h2 : τ.val ⊆ θ.val) : ∃ K > 0, ∀ u ∈ X.sec τ σ, ∀ v ∈ X.sec τ θ,
      (∀ P ∈ X.coherent N τ, ‖P σ (X.trv τ σ u)-P θ (X.trv τ θ v)‖ ≤
        K*(‖P‖*‖X.tr τ σ u-X.tr τ θ v‖)) ∧
      |‖X.trv τ σ u‖-‖X.trv τ θ v‖| ≤ K*‖X.tr τ σ u-X.tr τ θ v‖ := by
  obtain ⟨K,hK,hl⟩ := SkeletonState.link_faces (st := st) hτ h1 h2
  refine ⟨K,hK,fun u hu v hv => ?_⟩
  obtain ⟨ε₁,hε₁,k1⟩ := tr_sec h1 hu
  obtain ⟨ε₂,hε₂,k2⟩ := tr_sec h2 hv
  let t := min ε₁ ε₂/2
  have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have ht : 0 < t := half_pos hm
  have htm : t < min ε₁ ε₂ := half_lt_self hm
  have hy := k1 t ⟨ht,htm.trans_le (min_le_left _ _)⟩
  have hz := k2 t ⟨ht,htm.trans_le (min_le_right _ _)⟩
  set y := X.ctr τ+t • X.tr τ σ u with hyd
  set z := X.ctr τ+t • X.tr τ θ v with hzd
  obtain ⟨p,q,l1,-,l3,l4,-⟩ := hl y hy z hz
  have e1 : X.perp τ σ (X.chart σ y) = t • X.trv τ σ u := by
    rw [perp_chart,hyd,add_sub_cancel_left,trv_smul,trv_tr h1]
  have e2 : X.perp τ θ (X.chart θ z) = t • X.trv τ θ v := by
    rw [perp_chart,hzd,add_sub_cancel_left,trv_smul,trv_tr h2]
  have e3 : ‖y-z‖ = t*‖X.tr τ σ u-X.tr τ θ v‖ := by
    have : y-z = t • (X.tr τ σ u-X.tr τ θ v) := by rw [hyd,hzd]; module
    rw [this,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  have a1 := SkeletonState.perp_lip (X := X) (τ := τ) (σ := σ) (X.chart σ y) p
  have a2 := SkeletonState.perp_lip (X := X) (τ := τ) (σ := θ) q (X.chart θ z)
  rw [e1] at a1
  rw [e2] at a2
  constructor
  · intro P hP
    have b1 : ‖P σ (t • X.trv τ σ u)-P σ (X.perp τ σ p)‖ ≤ ‖P‖*‖X.chart σ y-p‖ := by
      rw [← map_sub]
      exact ((P σ).le_opNorm _).trans
        (mul_le_mul (norm_le_pi_norm P σ) a1 (norm_nonneg _) (norm_nonneg _))
    have b2 : ‖P θ (X.perp τ θ q)-P θ (t • X.trv τ θ v)‖ ≤ ‖P‖*‖q-X.chart θ z‖ := by
      rw [← map_sub]
      exact ((P θ).le_opNorm _).trans
        (mul_le_mul (norm_le_pi_norm P θ) a2 (norm_nonneg _) (norm_nonneg _))
    have b3 : t • (P σ (X.trv τ σ u)-P θ (X.trv τ θ v)) =
        (P σ (t • X.trv τ σ u)-P σ (X.perp τ σ p))+(P θ (X.perp τ θ q)-P θ (t • X.trv τ θ v)) := by
      rw [l4 P hP,map_smul,map_smul,smul_sub]; abel
    have b4 : t*‖P σ (X.trv τ σ u)-P θ (X.trv τ θ v)‖ ≤
        t*(K*(‖P‖*‖X.tr τ σ u-X.tr τ θ v‖)) := by
      have b5 : ‖t • (P σ (X.trv τ σ u)-P θ (X.trv τ θ v))‖ =
          t*‖P σ (X.trv τ σ u)-P θ (X.trv τ θ v)‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      rw [← b5,b3]
      refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
      rw [← mul_add]
      refine (mul_le_mul_of_nonneg_left l1 (norm_nonneg _)).trans (le_of_eq ?_)
      rw [e3]; ring
    exact le_of_mul_le_mul_left b4 ht
  · have b1 := (abs_norm_sub_norm_le (t • X.trv τ σ u) (X.perp τ σ p)).trans a1
    have b2 := (abs_norm_sub_norm_le (X.perp τ θ q) (t • X.trv τ θ v)).trans a2
    have b3 : t*|‖X.trv τ σ u‖-‖X.trv τ θ v‖| ≤ t*(K*‖X.tr τ σ u-X.tr τ θ v‖) := by
      have b4 : t*|‖X.trv τ σ u‖-‖X.trv τ θ v‖| = |‖t • X.trv τ σ u‖-‖t • X.trv τ θ v‖| := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← mul_sub,abs_mul,abs_of_pos ht]
      have b5 : ‖t • X.trv τ σ u‖-‖t • X.trv τ θ v‖ = (‖t • X.trv τ σ u‖-‖X.perp τ σ p‖)+
          (‖X.perp τ θ q‖-‖t • X.trv τ θ v‖) := by rw [l3]; ring
      rw [b4,b5]
      refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (l1.trans (le_of_eq ?_)))
      rw [e3]; ring
    exact le_of_mul_le_mul_left b3 ht

/-- One constant for all pairs of cofaces. -/
theorem fan_const {st : SkeletonState X N} (hτ : τ.val ∉ st.S) : ∃ K > 0, ∀ σ θ : X.K.faces,
    τ.val ⊆ σ.val → τ.val ⊆ θ.val → ∀ u ∈ X.sec τ σ, ∀ v ∈ X.sec τ θ,
      (∀ P ∈ X.coherent N τ, ‖P σ (X.trv τ σ u)-P θ (X.trv τ θ v)‖ ≤
        K*(‖P‖*‖X.tr τ σ u-X.tr τ θ v‖)) ∧
      |‖X.trv τ σ u‖-‖X.trv τ θ v‖| ≤ K*‖X.tr τ σ u-X.tr τ θ v‖ := by
  haveI : Finite X.K.faces := X.finite.to_subtype
  obtain ⟨K,hK,h⟩ := uniform_large (ι := {p : X.K.faces × X.K.faces // τ.val ⊆ p.1.val ∧ τ.val ⊆ p.2.val})
    (p := fun p K => ∀ u ∈ X.sec τ p.val.1, ∀ v ∈ X.sec τ p.val.2,
      (∀ P ∈ X.coherent N τ, ‖P p.val.1 (X.trv τ p.val.1 u)-P p.val.2 (X.trv τ p.val.2 v)‖ ≤
        K*(‖P‖*‖X.tr τ p.val.1 u-X.tr τ p.val.2 v‖)) ∧
      |‖X.trv τ p.val.1 u‖-‖X.trv τ p.val.2 v‖| ≤ K*‖X.tr τ p.val.1 u-X.tr τ p.val.2 v‖)
    (fun p a b hab h u hu v hv => ⟨fun P hP => ((h u hu v hv).1 P hP).trans
        (mul_le_mul_of_nonneg_right hab (by positivity)),
      (h u hu v hv).2.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩)
    (fun p => fan_pair hτ p.property.1 p.property.2)
  exact ⟨K,hK,fun σ θ h1 h2 => h ⟨(σ,θ),h1,h2⟩⟩

/-- Uniform injectivity on the transverse fan. -/
def FanLow (τ : X.K.faces) (T : X.Fam N) (c : ℝ) : Prop := ∀ σ θ : X.K.faces, τ.val ⊆ σ.val →
  τ.val ⊆ θ.val → ∀ u ∈ X.sec τ σ, ∀ v ∈ X.sec τ θ,
    c*‖X.tr τ σ u-X.tr τ θ v‖ ≤ ‖T σ (X.trv τ σ u)-T θ (X.trv τ θ v)‖

theorem FanLow.mono {T : X.Fam N} {c c' : ℝ} (h : FanLow τ T c) (hc : c' ≤ c) : FanLow τ T c' :=
  fun σ θ h1 h2 u hu v hv =>
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (h σ θ h1 h2 u hu v hv)

theorem FanLow.single {T : X.Fam N} {c : ℝ} (h : FanLow τ T c) (h1 : τ.val ⊆ σ.val) {u : PL.𝔼 X.m}
    (hu : u ∈ X.sec τ σ) : c*‖X.tr τ σ u‖ ≤ ‖T σ (X.trv τ σ u)‖ := by
  have := h σ σ h1 h1 u hu 0 (zero_sec h1)
  rwa [tr_zero,trv_zero,map_zero,sub_zero,sub_zero] at this

theorem FanLow.near {st : SkeletonState X N} (hτ : τ.val ∉ st.S) {T : PL.𝔼 n → X.Fam N}
    (hT : Continuous T) (hTc : ∀ s, T s ∈ X.coherent N τ) {s₀ : PL.𝔼 n} {c : ℝ} (hc : 0 < c)
    (h : FanLow τ (T s₀) c) : ∀ᶠ s in 𝓝 s₀, FanLow τ (T s) (c/2) := by
  obtain ⟨K,hK,hf⟩ := fan_const (N := N) (st := st) hτ
  have hδ : 0 < c/(2*K) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hT.continuousAt.tendsto _ hδ] with s hs σ θ h1 h2 u hu v hv
  rw [dist_eq_norm] at hs
  have a1 := (hf σ θ h1 h2 u hu v hv).1 (T s-T s₀) (Submodule.sub_mem _ (hTc s) (hTc s₀))
  have a2 := h σ θ h1 h2 u hu v hv
  set d := ‖X.tr τ σ u-X.tr τ θ v‖
  have a3 : K*(‖T s-T s₀‖*d) ≤ c/2*d := by
    have h3 := mul_le_mul_of_nonneg_right hs.le (norm_nonneg (X.tr τ σ u-X.tr τ θ v))
    calc K*(‖T s-T s₀‖*d) ≤ K*(c/(2*K)*d) := mul_le_mul_of_nonneg_left h3 hK.le
      _ = c/2*d := by field_simp
  have a4 : T s₀ σ (X.trv τ σ u)-T s₀ θ (X.trv τ θ v) = (T s σ (X.trv τ σ u)-T s θ (X.trv τ θ v))-
      ((T s-T s₀) σ (X.trv τ σ u)-(T s-T s₀) θ (X.trv τ θ v)) := by
    change _ = _-((T s σ (X.trv τ σ u)-T s₀ σ (X.trv τ σ u))-
      (T s θ (X.trv τ θ v)-T s₀ θ (X.trv τ θ v)))
    abel
  rw [a4] at a2
  have a5 := a2.trans (norm_sub_le _ _)
  linarith

namespace SkeletonState

/-- Transverse linear form of the exterior maps near the admissible set. -/
structure ConeBase (st : SkeletonState X N) (τ : X.K.faces) (T : PL.𝔼 n → X.Fam N)
    (O : Set (PL.𝔼 n)) : Prop where
  open_ : IsOpen O
  adm : st.extAdm τ ⊆ O
  dom : O ⊆ st.extDom τ
  axis : ContDiffOn ℝ ∞ₛ (st.extMap τ) O
  smooth : ContDiff ℝ ∞ₛ T
  coh : ∀ s, T s ∈ X.coherent N τ
  small : ∀ s σ, ‖T s σ‖ ≤ 1
  normal : ∀ s ∈ O, s ∈ X.axPlane τ → ∀ σ z, ∀ w ∈ X.axSub τ τ,
    ⟪T s σ z,fderiv ℝ (st.extMap τ) s w⟫ = 0
  deriv : ∀ s ∈ O, s ∈ X.axPlane τ → ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ z,
    fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s)) z =
      fderiv ℝ (st.extMap τ) s (X.footLin τ σ z)+T s σ (X.perpLin τ σ z)

variable {st : SkeletonState X N} {T : PL.𝔼 n → X.Fam N} {O : Set (PL.𝔼 n)}

theorem ConeBase.deriv_tr (B : st.ConeBase τ T O) {s : PL.𝔼 n} (hs : s ∈ O)
    (hp : s ∈ X.axPlane τ) (h : τ.val ⊆ σ.val) (u : PL.𝔼 X.m) :
    fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s)) (X.lin σ (X.tr τ σ u)) =
      T s σ (X.trv τ σ u) := by
  rw [B.deriv s hs hp σ h,lin_tr h]
  unfold Polyhedron.trv
  rw [footLin_perpLin,map_zero,zero_add,perpLin_perpLin]

/-- Lower bound on the fan over the admissible set. -/
theorem ConeBase.fan_adm (B : st.ConeBase τ T O) (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) :
    ∃ c > 0, ∀ s ∈ st.extAdm τ, FanLow τ (T s) c := by
  obtain ⟨c,hc,hlow⟩ := st.uniform_incident_secant_lower_next_face τ hτ hbdry
  refine ⟨c,hc,fun s hs σ θ h1 h2 u hu v hv => ?_⟩
  have hp := st.adm_plane hτ hs
  have hch : X.chart τ (X.axPt τ s) = s := chart_axPt hp
  have hs' : X.chart τ (X.axPt τ s) ∈ st.extAdm τ := by rw [hch]; exact hs
  have hx : X.axPt τ s ∈ simplex τ.val := (R s (st.extAdm_sub τ hτ hs) hp).1
  have hrel := st.admissible_trace_relativeInterior τ hτ hbdry _ hx hs'
  have hsec (σ : X.K.faces) (h : τ.val ⊆ σ.val) : tangentSector σ.val (X.axPt τ s) = X.sec τ σ :=
    tangentSector_eq_of_same_relative_face τ.val σ.val h _ _ hrel (ctr_interior τ)
  have h3 := hlow _ hx hs' σ θ (st.coface_not_mem hτ h1) (st.coface_not_mem hτ h2) h1 h2
    (X.tr τ σ u) (by rw [hsec σ h1]; exact tr_sec h1 hu)
    (X.tr τ θ v) (by rw [hsec θ h2]; exact tr_sec h2 hv)
  rw [← B.deriv_tr (B.adm hs) hp h1 u,← B.deriv_tr (B.adm hs) hp h2 v]
  exact h3

/-- Lower bound on all transverse vectors. -/
def PerpLow (τ : X.K.faces) (T : X.Fam N) (c : ℝ) : Prop := ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ z,
  c*‖X.perpLin τ σ z‖ ≤ ‖T σ (X.perpLin τ σ z)‖

theorem ConeBase.perp_low (B : st.ConeBase τ T O) (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    {s : PL.𝔼 n} (hs : s ∈ O) (hp : s ∈ X.axPlane τ) : ∃ c > 0, PerpLow τ (T s) c := by
  haveI : Finite X.K.faces := X.finite.to_subtype
  have hd := (R s (B.dom hs) hp).2.2
  obtain ⟨c,hc,h⟩ := uniform_small (ι := {σ : X.K.faces // τ.val ⊆ σ.val})
    (p := fun σ c => ∀ z, c*‖X.perpLin τ σ.val z‖ ≤ ‖T s σ.val (X.perpLin τ σ.val z)‖)
    (fun σ a b _ hab h z => (mul_le_mul_of_nonneg_right hab (norm_nonneg _)).trans (h z))
    (fun σ => by
      have hinj := st.extMap_imm σ.val (st.coface_not_mem hτ σ.property) _ (hd σ.val σ.property)
      obtain ⟨K,hK,hl⟩ := (fderiv ℝ (st.extMap σ.val)
        (X.chart σ.val (X.axPt τ s))).toLinearMap.exists_antilipschitzWith
          (LinearMap.ker_eq_bot.mpr hinj)
      have hK' : (0:ℝ) < K := hK
      refine ⟨(K:ℝ)⁻¹,inv_pos.mpr hK',fun z => ?_⟩
      have h1 := hl.le_mul_dist (X.perpLin τ σ.val z) 0
      rw [dist_zero_right,map_zero,dist_zero_right] at h1
      have h2 := B.deriv s hs hp σ.val σ.property (X.perpLin τ σ.val z)
      rw [footLin_perpLin,map_zero,zero_add,perpLin_perpLin] at h2
      rw [← h2,inv_mul_le_iff₀ hK']; exact h1)
  exact ⟨c,hc,fun σ hσ => h ⟨σ,hσ⟩⟩

theorem ConeBase.perp_low_compact (B : st.ConeBase τ T O) (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    {C : Set (PL.𝔼 n)} (hC : IsCompact C) (hCO : C ⊆ O) :
    ∃ c > 0, ∀ s ∈ C, s ∈ X.axPlane τ → PerpLow τ (T s) c := by
  obtain ⟨c,hc,h⟩ := compact_small (hC.inter_right (axPlane_closed (X := X) (τ := τ)))
    (p := fun s c => PerpLow τ (T s) c)
    (fun s a b _ hab h σ hσ z => (mul_le_mul_of_nonneg_right hab (norm_nonneg _)).trans (h σ hσ z))
    (fun s hs => by
      obtain ⟨c,hc,h⟩ := B.perp_low R hτ (hCO hs.1) hs.2
      refine ⟨c/2,half_pos hc,?_⟩
      filter_upwards [Metric.tendsto_nhds.mp B.smooth.continuous.continuousAt.tendsto _
        (half_pos hc)] with z hz σ hσ v
      rw [dist_eq_norm] at hz
      have a1 := h σ hσ v
      have a2 : ‖(T z σ-T s σ) (X.perpLin τ σ v)‖ ≤ c/2*‖X.perpLin τ σ v‖ :=
        ((T z σ-T s σ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((norm_le_pi_norm (T z-T s) σ).trans hz.le) (norm_nonneg _))
      have a3 : T s σ (X.perpLin τ σ v) = T z σ (X.perpLin τ σ v)-(T z σ-T s σ) (X.perpLin τ σ v) := by
        change _ = _-(T z σ (X.perpLin τ σ v)-T s σ (X.perpLin τ σ v)); abel
      rw [a3] at a1
      have := a1.trans (norm_sub_le _ _)
      linarith)
  exact ⟨c,hc,fun s hs hp => h s ⟨hs,hp⟩⟩

/-! ### Retraction to the admissible set -/

/-- A compact star-shaped set around the admissible set of `τ`, retracted to it. -/
theorem adm_retraction (st : SkeletonState X N) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) :
    ∃ (K' : Set (PL.𝔼 n)) (y₀ : PL.𝔼 n) (ρ : PL.𝔼 n → PL.𝔼 n), y₀ ∈ st.extAdm τ ∧ IsCompact K' ∧
      y₀ ∈ K' ∧ StarConvex ℝ y₀ K' ∧ st.extAdm τ ⊆ K' ∧ ContinuousOn ρ K' ∧
      (∀ y ∈ K', ρ y ∈ st.extAdm τ) ∧ ∀ y ∈ st.extAdm τ, ρ y = y := by
  classical
  let K := st.extAdm τ
  have hK : IsCompact K := st.extAdm_compact τ hτ
  let D : Set (PL.𝔼 n) := X.chart τ '' {x ∈ simplex τ.val | ∀ ω ∈ st.S, x ∉ simplex ω}
  have hD : Convex ℝ D := (st.convex_unprocessed_in_face τ).affine_image (X.chart τ)
  have hKs (y) (hy : y ∈ K) : ∃ x ∈ simplex τ.val, X.chart τ x = y ∧ ∀ ω ∈ st.S, x ∉ simplex ω := by
    have h1 := hy
    change y ∈ st.extAdm τ at h1
    rw [st.extAdm_eq τ hτ] at h1
    obtain ⟨x,hx,rfl⟩ := h1.2.1
    exact ⟨x,hx,rfl,st.extAdm_disjoint_S τ hτ x hx hy⟩
  have hKD : K ⊆ D := fun y hy => by
    obtain ⟨x,hx,rfl,hx'⟩ := hKs y hy
    exact ⟨x,⟨hx,hx'⟩,rfl⟩
  obtain ⟨c,hc0,hc1,hs⟩ := st.extMap_strict_short τ hτ
  have hFc : ContinuousOn (st.extMap τ) K :=
    ((st.extMap_smooth τ hτ).continuousOn).mono (st.extAdm_sub τ hτ)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hFc
  obtain ⟨U,hU,-⟩ := extend_small_variation K hK.isClosed (st.extMap τ) hFc (max M 1)
    (lt_max_of_lt_right one_pos) (fun x hx => (hM x hx).trans (le_max_left _ _))
  let p : st.faceMarks τ → PL.𝔼 n := fun i => X.chart τ (st.marks i.val).p
  let q : st.faceMarks τ → PL.𝔼 N := fun i => (st.marks i.val).q
  have hadm (y) (hy : y ∈ K) (i : st.faceMarks τ) : ‖st.extMap τ y-q i‖ ≤ ‖y-p i‖ := by
    have h1 := hy
    change y ∈ st.extAdm τ at h1
    rw [st.extAdm_eq τ hτ] at h1
    exact contactDefect_nonpos_iff.mp (h1.2.2 i.val (st.faceMarks_mem τ i))
  obtain ⟨r,hr,-⟩ := exterior_retraction p q U K D hK hKD U.continuous (st.face_marks_short τ) c
    hc0 hc1 (fun x hx y hy => by
      rw [hU x hx,hU y hy,← dist_eq_norm,← dist_eq_norm]
      exact hs x (st.extAdm_sub τ hτ hx) y (st.extAdm_sub τ hτ hy))
    (fun y hy i => by rw [hU y hy]; exact hadm y hy i)
    (by
      rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
      obtain ⟨J,hJ,-,hJp,-⟩ := st.old_join_repr τ hτ ⟨x,X.K.convexHull_subset_space τ.property hx⟩
        hx hx'
      have h1 : st.extMap τ J.y = U J.y := (hU _ hJ).symm
      exact ⟨J.congrMap h1,hJ,(J.congrMap_point h1).trans hJp⟩)
    (by
      intro J hJ hJD
      refine lt_of_le_of_ne (J.nonneg none) fun h0 => ?_
      obtain ⟨x,⟨hx,hx'⟩,hxe⟩ := hJD
      have h1 : U J.y = st.extMap τ J.y := hU _ hJ
      have hsum := J.total
      rw [Fintype.sum_option,← h0,zero_add] at hsum
      have hpt : ∑ i, J.weight (some i) • p i = X.chart τ x := by
        rw [hxe]
        simp only [MarkedJoin.point,barycenter,Fintype.sum_option]
        rw [← h0,zero_smul,zero_add]; rfl
      -- the active marks lie in one processed face
      let act := Finset.univ.filter fun i : Fin st.numMarks =>
        (st.marks i).p ∈ simplex τ.val ∧ contactDefect X τ (st.extMap τ) (st.marks i) J.y = 0
      have hact (i : st.faceMarks τ) (hi : 0 < J.weight (some i)) : i.val ∈ act := by
        have h2 := J.contact i hi
        rw [h1] at h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,st.faceMarks_mem τ i,?_⟩
        unfold contactDefect
        rw [dist_eq_norm,dist_eq_norm,h2]; ring
      obtain ⟨i₀,hi₀⟩ : ∃ i, 0 < J.weight (some i) := by
        by_contra hn
        push_neg at hn
        have : ∑ i, J.weight (some i) = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (hn i) (J.nonneg _)
        rw [this] at hsum
        exact zero_ne_one hsum
      obtain ⟨ω,hω,-,hωm,-⟩ := st.active_in_processed_face τ hτ J.y hJ ⟨i₀.val,hact i₀ hi₀⟩
      apply hx' ω hω
      have h3 : ∑ i, J.weight (some i) • (st.marks i.val).p ∈ simplex ω := by
        have h4 := (convex_convexHull ℝ (ω : Set (PL.𝔼 X.m))).sum_mem
          (t := Finset.univ.filter fun i : st.faceMarks τ => 0 < J.weight (some i))
          (w := fun i => J.weight (some i)) (z := fun i => (st.marks i.val).p)
          (fun i _ => J.nonneg _) ?_ (fun i hi => hωm i.val (hact i (Finset.mem_filter.mp hi).2))
        · rw [Finset.sum_filter_of_ne] at h4
          · exact h4
          · intro i _ hne
            refine lt_of_le_of_ne (J.nonneg _) fun h5 => hne ?_
            rw [← h5,zero_smul]
        · rw [Finset.sum_filter_of_ne,hsum]
          intro i _ hne
          exact lt_of_le_of_ne (J.nonneg _) (Ne.symm hne)
      have h5 : ∑ i, J.weight (some i) • (st.marks i.val).p ∈ simplex τ.val :=
        (convex_convexHull ℝ (τ.val : Set (PL.𝔼 X.m))).sum_mem (fun i _ => J.nonneg _) hsum
          (fun i _ => st.faceMarks_mem τ i)
      have h6 : X.chart τ (∑ i, J.weight (some i) • (st.marks i.val).p) = X.chart τ x := by
        rw [← hpt]
        have h7 : X.chart τ (∑ i, J.weight (some i) • (st.marks i.val).p) =
            X.chart τ (X.ctr τ)+X.lin τ (∑ i, J.weight (some i) • ((st.marks i.val).p-X.ctr τ)) := by
          rw [← X.chart_add]
          congr 1
          simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul]; abel
        rw [h7,map_sum]
        simp_rw [map_smul,X.lin_sub,smul_sub]
        rw [Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul]
        simp only [p]; abel
      have h8 : X.axPt τ (X.chart τ x) = x := axPt_chart hx
      rw [← h8,← h6,axPt_chart h5]
      exact h3)
  obtain ⟨-,hb⟩ := st.barycenter_admissible τ hτ
  set y₀ := X.chart τ (faceBarycenter τ.val)
  let g : ℝ × PL.𝔼 n → PL.𝔼 n := fun z => (1-z.1) • y₀+z.1 • z.2
  have hg : Continuous g := by fun_prop
  let K' := g '' (Icc (0:ℝ) 1 ×ˢ K)
  have hK' : IsCompact K' := (isCompact_Icc.prod hK).image hg
  have hKK : K ⊆ K' := fun y hy => ⟨(1,y),⟨⟨zero_le_one,le_rfl⟩,hy⟩,by simp [g]⟩
  have hK'D : K' ⊆ D := by
    rintro _ ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
    exact hD (hKD hb) (hKD hy) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let ρ (y : PL.𝔼 n) : PL.𝔼 n := if h : y ∈ D then (r ⟨y,h⟩).val else 0
  have hρ (y) (h : y ∈ D) : ρ y = (r ⟨y,h⟩).val := dif_pos h
  refine ⟨K',y₀,ρ,hb,hK',hKK hb,?_,hKK,?_,fun y hy => ?_,fun y hy => ?_⟩
  · rintro _ ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩ a b ha hb' hab
    refine ⟨(b*t,y),⟨⟨mul_nonneg hb' ht.1,mul_le_one₀ (by linarith) ht.1 ht.2⟩,hy⟩,?_⟩
    have : a = 1-b := by linarith
    simp only [g]; rw [this]; module
  · have h1 : ContinuousOn ρ D := by
      rw [continuousOn_iff_continuous_restrict]
      exact (continuous_subtype_val.comp r.continuous).congr fun y => (hρ y.val y.property).symm
    exact h1.mono hK'D
  · rw [hρ y (hK'D hy)]; exact (r _).property
  · rw [hρ y (hKD hy)]; exact congrArg Subtype.val (hr ⟨y,hy⟩)

/-! ### The pole -/

/-- The centre of a maximal coface has a definite distance to the other cofaces. -/
theorem far_coface {σ₀ : X.K.faces} (h0 : τ.val ⊆ σ₀.val)
    (hmax : ∀ σ : X.K.faces, σ₀.val ⊆ σ.val → σ = σ₀) :
    ∃ c > 0, ∀ σ : X.K.faces, τ.val ⊆ σ.val → σ ≠ σ₀ → ∀ v ∈ X.sec τ σ,
      c ≤ ‖X.tr τ σ₀ (X.ctr σ₀-X.ctr τ)-X.tr τ σ v‖ := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  set u₀ := X.ctr σ₀-X.ctr τ with hu₀
  obtain ⟨c,hc,h⟩ := uniform_small (ι := {σ : X.K.faces // τ.val ⊆ σ.val ∧ σ ≠ σ₀})
    (p := fun σ c => ∀ v ∈ X.sec τ σ.val, c ≤ ‖X.tr τ σ₀ u₀-X.tr τ σ.val v‖)
    (fun σ a b _ hab h v hv => hab.trans (h v hv)) (fun σ => by
      obtain ⟨σ,h1,h2⟩ := σ
      change ∃ c > 0, ∀ v ∈ X.sec τ σ, c ≤ ‖X.tr τ σ₀ u₀-X.tr τ σ v‖
      have hcl : IsClosed (X.sec τ σ) := by
        unfold Polyhedron.sec
        rw [tangentSector_eq_cone _ _ (simplex_mono h1 (X.ctr_mem τ))]
        exact isClosed_polyhedralCone_general _
      have hn : u₀ ∉ X.sec τ σ := by
        rintro ⟨ε,hε,hh⟩
        let t := min ε 1/2
        have hm : 0 < min ε 1 := lt_min hε one_pos
        have ht : 0 < t := half_pos hm
        have htm : t < min ε 1 := half_lt_self hm
        have ht1 : t < 1 := htm.trans_le (min_le_right _ _)
        have h3 := hh t ⟨ht,htm.trans_le (min_le_left _ _)⟩
        have e : X.ctr τ+t • u₀ = (1-t) • X.ctr τ+t • X.ctr σ₀ := by rw [hu₀]; module
        rw [e] at h3
        have h4 : (1-t) • X.ctr τ+t • X.ctr σ₀ ∈ simplex σ₀.val :=
          (convex_convexHull ℝ _) (simplex_mono h0 (X.ctr_mem τ)) (X.ctr_mem σ₀)
            (sub_nonneg.mpr ht1.le) ht.le (by ring)
        have h5 := positive_weight_mem_common_face X σ₀ σ ![X.ctr τ,X.ctr σ₀] ![1-t,t]
          (by
            intro i; fin_cases i
            · exact sub_nonneg.mpr ht1.le
            · exact ht.le) (by simp [Fin.sum_univ_two])
          (by
            intro i; fin_cases i
            · exact simplex_mono h0 (X.ctr_mem τ)
            · exact X.ctr_mem σ₀)
          (by simpa [Fin.sum_univ_two] using ⟨h4,h3⟩) 1 ht
        exact h2 (hmax σ (ctr_face h5.2))
      have hd : 0 < infDist u₀ (X.sec τ σ) := (hcl.notMem_iff_infDist_pos ⟨0,zero_sec h1⟩).mp hn
      refine ⟨_,hd,fun v hv => ?_⟩
      have h3 : v+(X.axPart τ σ₀ u₀-X.axPart τ σ v) ∈ X.sec τ σ :=
        sector_add_axis h1 (ctr_interior τ) hv (Submodule.sub_mem _ (axPart_mem _) (axPart_mem _))
      refine (infDist_le_dist_of_mem h3).trans (le_of_eq ?_)
      rw [dist_eq_norm]
      congr 1
      unfold Polyhedron.tr; abel)
  exact ⟨c,hc,fun σ h1 h2 => h ⟨σ,h1,h2⟩⟩

set_option maxHeartbeats 1000000 in
/-- The unit normal field `e` with its pole bound near the admissible set. -/
theorem ConeBase.exists_pole (B : st.ConeBase τ T O) (hcodim : n < N) (R : st.AxisReady τ)
    (hτ : τ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hcof : ∃ σ : X.K.faces, τ.val ⊂ σ.val) :
    ∃ (e : PL.𝔼 n → PL.𝔼 N) (O' : Set (PL.𝔼 n)), IsOpen O' ∧ st.extAdm τ ⊆ O' ∧ O' ⊆ O ∧
      ContDiffOn ℝ ∞ₛ e O' ∧ (∀ s ∈ O', ‖e s‖ = 1) ∧
      (∀ s ∈ O', ∀ w ∈ X.axSub τ τ, ⟪e s,fderiv ℝ (st.extMap τ) s w⟫ = 0) ∧
      ∃ c > 0, ∃ κ > 0, κ ≤ 1 ∧ ∀ s ∈ O', FanLow τ (T s) c ∧
        ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ u ∈ X.sec τ σ,
          κ*‖T s σ (X.trv τ σ u)‖ ≤ poleHeight (e s) (T s σ (X.trv τ σ u)) := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  have hK : IsCompact (st.extAdm τ) := st.extAdm_compact τ hτ
  obtain ⟨σ₀,hσ₀,hmax⟩ := Set.exists_max_image {σ : X.K.faces | τ.val ⊂ σ.val}
    (fun σ => σ.val.card) (Set.toFinite _) hcof
  have hσ₀' : τ.val ⊂ σ₀.val := hσ₀
  have h0 : τ.val ⊆ σ₀.val := hσ₀'.subset
  have hmax' (σ : X.K.faces) (h : σ₀.val ⊆ σ.val) : σ = σ₀ :=
    Subtype.ext (Finset.eq_of_subset_of_card_le h (hmax σ (hσ₀'.trans_subset h))).symm
  have hτσ : τ ≠ σ₀ := by rintro rfl; exact (hσ₀'.ne rfl)
  obtain ⟨c₃,hc₃,hfar⟩ := far_coface h0 hmax'
  obtain ⟨c,hc,hfan⟩ := B.fan_adm R hτ hbdry
  obtain ⟨K₁,hK₁,hK1⟩ := fan_const (N := N) (st := st) hτ
  let u₀ := X.ctr σ₀-X.ctr τ
  have hu₀ : u₀ ∈ X.sec τ σ₀ := sub_mem_sector (simplex_mono h0 (X.ctr_mem τ)) (X.ctr_mem σ₀)
  let q (s : PL.𝔼 n) : PL.𝔼 N := T s σ₀ (X.trv τ σ₀ u₀)
  have hqc : Continuous q := ((continuous_apply σ₀).comp B.smooth.continuous).clm_apply
    continuous_const
  let M := ‖X.trv τ σ₀ u₀‖+1
  have hM : 0 < M := by positivity
  have hqM (s) : ‖q s‖ ≤ M := by
    refine ((T s σ₀).le_opNorm _).trans ?_
    have := mul_le_mul_of_nonneg_right (B.small s σ₀) (norm_nonneg (X.trv τ σ₀ u₀))
    simp only [M]; linarith
  have hc₄ : 0 < c*c₃ := mul_pos hc hc₃
  have hqd (s) (hs : s ∈ st.extAdm τ) (σ : X.K.faces) (h1 : τ.val ⊆ σ.val) (h2 : σ ≠ σ₀) (v)
      (hv : v ∈ X.sec τ σ) (t : ℝ) (ht : 0 ≤ t) : c*c₃ ≤ ‖q s-t • T s σ (X.trv τ σ v)‖ := by
    have h3 : t • v ∈ X.sec τ σ := sector_scale h1 (ctr_interior τ) hv ht
    have h4 := hfan s hs σ₀ σ h0 h1 u₀ hu₀ (t • v) h3
    rw [trv_smul,map_smul] at h4
    exact (mul_le_mul_of_nonneg_left (hfar σ h1 h2 _ h3) hc.le).trans h4
  have hq0 (s) (hs : s ∈ st.extAdm τ) : c*c₃ ≤ ‖q s‖ := by
    have := hqd s hs τ (Finset.Subset.refl _) hτσ 0 (zero_sec (Finset.Subset.refl _)) 0 le_rfl
    rwa [zero_smul,sub_zero] at this
  obtain ⟨K',y₀,ρ,hy₀,hK',hy₀',hstar,hKK,hρ,hρK,hρi⟩ := st.adm_retraction hτ hbdry
  let k := (c*c₃)^2/(2*M^2)
  have hk : 0 < k := by positivity
  have hk1 : k ≤ 1 := by
    have h1 := pow_le_pow_left₀ hc₄.le ((hq0 y₀ hy₀).trans (hqM y₀)) 2
    simp only [k]; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg M]
  -- the normal of the maximal coface
  let A (s : PL.𝔼 n) : PL.𝔼 n →L[ℝ] PL.𝔼 N := fderiv ℝ (st.extMap σ₀) (X.chart σ₀ (X.axPt τ s))
  have hσ₀S := st.coface_not_mem hτ h0
  have hpt (s) (hs : s ∈ st.extAdm τ) : s ∈ X.axPlane τ ∧ X.chart σ₀ (X.axPt τ s) ∈ st.extDom σ₀ :=
    ⟨st.adm_plane hτ hs,(R s (st.extAdm_sub τ hτ hs) (st.adm_plane hτ hs)).2.2 σ₀ h0⟩
  have hAc : ContinuousOn A (st.extAdm τ) :=
    ((st.extMap_smooth σ₀ hσ₀S).continuousOn_fderiv_of_isOpen (st.extDom_open σ₀ hσ₀S)
      (by norm_num)).comp ((X.chart_continuous σ₀).comp axPt_continuous).continuousOn
        (fun s hs => (hpt s hs).2)
  obtain ⟨f,hf,hf'⟩ := exists_normal_frame_retract (r := 1) (G := PL.𝔼 n) (F := PL.𝔼 N) (by
      rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]; exact hcodim)
    hK' hy₀' hstar hKK ρ hρ hρK hρi A hAc
    (fun s hs => st.extMap_imm σ₀ hσ₀S _ (hpt s hs).2)
  let ν (s : PL.𝔼 n) : PL.𝔼 N := f s 0
  have hνc : ContinuousOn ν (st.extAdm τ) := (continuous_apply (0 : Fin 1)).comp_continuousOn hf
  have hν1 (s) (hs : s ∈ st.extAdm τ) : ‖ν s‖ = 1 := (hf' s hs).1.1 0
  have hνA (s) (hs : s ∈ st.extAdm τ) (z) : ⟪ν s,A s z⟫ = 0 := (hf' s hs).2 0 z
  have hνT (s) (hs : s ∈ st.extAdm τ) (u) : ⟪ν s,T s σ₀ (X.trv τ σ₀ u)⟫ = 0 := by
    rw [← B.deriv_tr (B.adm hs) (hpt s hs).1 h0 u]; exact hνA s hs _
  have hνd (s) (hs : s ∈ st.extAdm τ) (w) (hw : w ∈ X.axSub τ τ) :
      ⟪ν s,fderiv ℝ (st.extMap τ) s w⟫ = 0 := by
    obtain ⟨w',hw',hw2,-⟩ := exists_ax_lift (X := X) (τ := τ) (σ := τ) (Finset.Subset.refl _) w
    rw [axProj_of_mem hw] at hw2
    have h1 := B.deriv s (B.adm hs) (hpt s hs).1 σ₀ h0 (X.lin σ₀ w')
    rw [footLin_lin h0 hw',perpLin_of_mem (lin_mem_axSub hw'),map_zero,add_zero,hw2] at h1
    rw [← h1]; exact hνA s hs _
  -- the continuous pole
  let a := k/2
  have ha : 0 < a := half_pos hk
  let e₀ (s : PL.𝔼 n) : PL.𝔼 N := (-(√(1+a^2))⁻¹) • (‖q s‖⁻¹ • q s+a • ν s)
  have hqn (s) (hs : s ∈ st.extAdm τ) : 0 < ‖q s‖ := hc₄.trans_le (hq0 s hs)
  have halg (s) (hs : s ∈ st.extAdm τ) := pole_alg (q := ‖q s‖⁻¹ • q s) (ν := ν s) (a := a) (k := k)
    (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (hqn s hs).ne']) (hν1 s hs)
    (by rw [inner_smul_left,real_inner_comm,hνT s hs u₀,mul_zero]) ha le_rfl hk1
  have hD1 : (√(1+a^2))⁻¹ < 1 := by
    apply inv_lt_one_of_one_lt₀
    rw [Real.lt_sqrt zero_le_one]
    nlinarith [pow_pos ha 2]
  let κ₀ := min (1-(√(1+a^2))⁻¹) (k/2)
  have hκ₀ : 0 < κ₀ := lt_min (by linarith) (half_pos hk)
  have hκ₀1 : κ₀ ≤ 1 := (min_le_right _ _).trans (by linarith)
  have hpole₀ (s) (hs : s ∈ st.extAdm τ) (σ : X.K.faces) (h1 : τ.val ⊆ σ.val) (u)
      (hu : u ∈ X.sec τ σ) :
      κ₀*‖T s σ (X.trv τ σ u)‖ ≤ poleHeight (e₀ s) (T s σ (X.trv τ σ u)) := by
    by_cases h2 : σ = σ₀
    · subst h2
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
        ((halg s hs).2.1 _ (hνT s hs u))
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
        ((halg s hs).2.2 _ ?_)
      have h3 := pole_angle hc₄ (hqM s) (fun t ht => hqd s hs σ h1 h2 u hu t ht)
      rw [inner_smul_left]
      have h4 : ‖q s‖⁻¹*⟪q s,T s σ (X.trv τ σ u)⟫ ≤
          ‖q s‖⁻¹*((1-k)*(‖q s‖*‖T s σ (X.trv τ σ u)‖)) :=
        mul_le_mul_of_nonneg_left h3 (inv_pos.mpr (hqn s hs)).le
      refine h4.trans (le_of_eq ?_)
      have := (hqn s hs).ne'
      field_simp
  have he₀c : ContinuousOn e₀ (st.extAdm τ) := by
    have h5 : ContinuousOn (fun s => ‖q s‖⁻¹ • q s) (st.extAdm τ) :=
      (hqc.norm.continuousOn.inv₀ fun s hs => (hqn s hs).ne').smul hqc.continuousOn
    have h6 : ContinuousOn (fun s => a • ν s) (st.extAdm τ) := hνc.const_smul a
    have h7 : ContinuousOn (fun s => ‖q s‖⁻¹ • q s+a • ν s) (st.extAdm τ) := h5.add h6
    exact h7.const_smul (-(√(1+a^2))⁻¹ : ℝ)
  have he₀d (s) (hs : s ∈ st.extAdm τ) (w) (hw : w ∈ X.axSub τ τ) :
      ⟪e₀ s,fderiv ℝ (st.extMap τ) s w⟫ = 0 := by
    simp only [e₀]
    rw [inner_smul_left,inner_add_left,inner_smul_left,inner_smul_left,hνd s hs w hw,
      B.normal s (B.adm hs) (hpt s hs).1 σ₀ _ w hw]
    ring
  -- smoothing
  obtain ⟨g,O₁,hO₁,hKO₁,hO₁O,hg,hg1,hg2⟩ := smooth_normal_frame (r := 1) hK B.open_ B.adm
    (st.axB τ) (fun s hs => (axB_smooth B.open_ B.axis hs).contDiffWithinAt)
    (fun s hs => axB_inj hτ (B.dom hs)) (fun s _ => e₀ s) (continuousOn_pi.mpr fun _ => he₀c)
    (fun s hs => ⟨fun _ => (halg s hs).1,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩)
    (fun s hs _ w => he₀d s hs w.val w.property) (ε := κ₀/16) (by positivity)
  let e (s : PL.𝔼 n) : PL.𝔼 N := g s 0
  have hec (s) (hs : s ∈ O₁) : ContinuousAt e s :=
    (continuous_apply (0 : Fin 1)).continuousAt.comp
      ((hg.continuousOn.continuousAt (hO₁.mem_nhds hs)))
  have hgood : ∀ s₀ ∈ st.extAdm τ, ∀ᶠ s in 𝓝 s₀, FanLow τ (T s) (c/2) ∧
      ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ u ∈ X.sec τ σ,
        κ₀/4*‖T s σ (X.trv τ σ u)‖ ≤ poleHeight (e s) (T s σ (X.trv τ σ u)) := by
    intro s₀ hs₀
    have hfl := hfan s₀ hs₀
    have hδ : 0 < κ₀/16 := by positivity
    filter_upwards [hfl.near hτ B.smooth.continuous B.coh hc,
      Metric.tendsto_nhds.mp (hec s₀ (hKO₁ hs₀)).tendsto (κ₀/16) hδ,
      Metric.tendsto_nhds.mp B.smooth.continuous.continuousAt.tendsto (κ₀/16*(c/K₁)) (by positivity)]
      with s s1 s2 s3
    refine ⟨s1,fun σ h1 u hu => ?_⟩
    rw [dist_eq_norm] at s2 s3
    have a1 : ‖e s-e₀ s₀‖ ≤ κ₀/8 := by
      have h3 : e s-e₀ s₀ = (e s-e s₀)+(e s₀-e₀ s₀) := by abel
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      have := hg2 s₀ hs₀ 0
      change ‖e s₀-e₀ s₀‖ ≤ _ at this
      linarith
    have a2 : ‖X.trv τ σ u‖ ≤ K₁/c*‖T s₀ σ (X.trv τ σ u)‖ := by
      have h3 := (hK1 σ σ h1 h1 u hu 0 (zero_sec h1)).2
      rw [trv_zero,tr_zero,norm_zero,sub_zero,sub_zero,abs_of_nonneg (norm_nonneg _)] at h3
      have h4 := hfl.single h1 hu
      have h5 : ‖X.tr τ σ u‖ ≤ ‖T s₀ σ (X.trv τ σ u)‖/c := by
        rw [le_div_iff₀ hc,mul_comm]; exact h4
      calc _ ≤ K₁*(‖T s₀ σ (X.trv τ σ u)‖/c) := h3.trans (mul_le_mul_of_nonneg_left h5 hK₁.le)
        _ = _ := by ring
    have a3 : ‖T s σ (X.trv τ σ u)-T s₀ σ (X.trv τ σ u)‖ ≤ κ₀/8*‖T s₀ σ (X.trv τ σ u)‖ := by
      have h3 : ‖(T s σ-T s₀ σ) (X.trv τ σ u)‖ ≤ κ₀/16*(c/K₁)*(K₁/c*‖T s₀ σ (X.trv τ σ u)‖) :=
        ((T s σ-T s₀ σ).le_opNorm _).trans (mul_le_mul
          ((norm_le_pi_norm (T s-T s₀) σ).trans s3.le) a2 (norm_nonneg _) (by positivity))
      refine h3.trans ?_
      have h4 : κ₀/16*(c/K₁)*(K₁/c*‖T s₀ σ (X.trv τ σ u)‖) = κ₀/16*‖T s₀ σ (X.trv τ σ u)‖ := by
        field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    exact poleHeight_near (halg s₀ hs₀).1 a1 a3 (by positivity) (by linarith)
      (hpole₀ s₀ hs₀ σ h1 u hu) (by positivity) (by nlinarith)
  let G : Set (PL.𝔼 n) := {s | FanLow τ (T s) (c/2) ∧
      ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ u ∈ X.sec τ σ,
        κ₀/4*‖T s σ (X.trv τ σ u)‖ ≤ poleHeight (e s) (T s σ (X.trv τ σ u))}
  refine ⟨e,O₁ ∩ interior G,hO₁.inter isOpen_interior,
    fun s hs => ⟨hKO₁ hs,mem_interior_iff_mem_nhds.mpr (hgood s hs)⟩,fun s hs => hO₁O hs.1,
    ((contDiff_apply ℝ (fun _ : Fin 1 => PL.𝔼 N) (0 : Fin 1)).comp_contDiffOn hg).mono inter_subset_left,
    fun s hs => (hg1 s hs.1).1.1 0,fun s hs w hw => (hg1 s hs.1).2 0 ⟨w,hw⟩,
    c/2,half_pos hc,κ₀/4,by positivity,by linarith,fun s hs => interior_subset hs.2⟩

end SkeletonState
end PL

module

public import ConeTube
public import TubePerturbation

@[expose] public section

/-! A family of conical profiles gives a tube perturbation. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

theorem immExterior_some (h : τ.val ⊂ σ.val) {O : Set (PL.𝔼 n)} {y : PL.𝔼 n}
    (hy : y ∈ immExterior X (some τ.val) σ O) :
    y ∈ O ∧ X.perp τ σ y ≠ 0 ∧ y ∈ X.chart σ '' simplex σ.val := by
  classical
  unfold immExterior at hy
  simp only [if_pos h] at hy
  exact ⟨(regularExterior_some h hy.1).1,(regularExterior_some h hy.1).2,hy.2⟩

namespace SkeletonState
variable {st : SkeletonState X N}
variable {T : PL.𝔼 n → X.Fam N} {C : Set (PL.𝔼 n)} {Ψ : X.K.faces → ConePar n × PL.𝔼 n → PL.𝔼 N}
  {κ : PL.𝔼 n → ℝ} {χ : ℕ → ℝ → ℝ} {L Λ : ℕ → ℝ}

/-- Possible limits of the derivatives on the axis. -/
def coneLim (st : SkeletonState X N) (τ σ : X.K.faces) (s₀ : PL.𝔼 n) :
    Set (PL.𝔼 n →L[ℝ] PL.𝔼 N) :=
  {D | (∀ v ∈ X.axSub τ σ, D v = 0) ∧
    Function.Injective (fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀))+D)}

theorem perp_add_smul (y v : PL.𝔼 n) (t : ℝ) :
    X.perp τ σ (y+t • v)-X.perp τ σ y = t • X.perpLin τ σ v := by
  rw [perp_sub,add_sub_cancel_left,map_smul]

/-- Approximate values of the derivatives off the axis. -/
theorem ConeFam.quotient (F : st.ConeFam τ T C Ψ) (O : OrthCut κ χ L Λ) (hκ : ContDiff ℝ ∞ₛ κ)
    {s₀ : PL.𝔼 n} (hs : s₀ ∈ C) (hp : s₀ ∈ X.axPlane τ) (hb : X.axPt τ s₀ ∈ simplex τ.val)
    (h : τ.val ⊂ σ.val) : ∃ c > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop, ∀ y,
      dist y (X.chart σ (X.axPt τ s₀)) < δ → X.perp τ σ y ≠ 0 → y ∈ X.chart σ '' simplex σ.val →
      ∀ v, ∀ e > 0, ∃ q : PL.𝔼 N,
        ‖q-(T s₀ σ (X.perpLin τ σ v)+fderiv ℝ (coneMap τ κ χ Ψ m σ) y v)‖ ≤ ε*‖v‖+e ∧
        (v ∈ X.axSub τ σ → q = 0) ∧
        (∀ w ∈ X.axSub τ τ, ⟪q,fderiv ℝ (st.extMap τ) s₀ w⟫ = 0) ∧
        c*‖X.perpLin τ σ v‖ ≤ ‖q‖ ∧ ‖q‖ ≤ ‖v‖ := by
  obtain ⟨c₁,hc0,hc1,hsh⟩ := F.short
  obtain ⟨c,hc,hnear⟩ := F.near s₀ hs hp σ h
  refine ⟨c,hc,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hev⟩ := F.germ O hκ hp hb hε h.subset
  refine ⟨δ,hδ,hev.mono fun m hm y hy hy0 hyS v e he => ?_⟩
  obtain ⟨u,hu,hg⟩ := hm y hy
  let φ : PL.𝔼 n → PL.𝔼 N := fun z => coneFull T Ψ s₀ u σ (X.perp τ σ z)
  let G : PL.𝔼 n → PL.𝔼 N := fun z => T s₀ σ (X.perp τ σ z)+conePre τ κ χ Ψ m σ z
  have hG : HasFDerivAt G ((T s₀ σ).comp (X.perpLin τ σ)+fderiv ℝ (coneMap τ κ χ Ψ m σ) y) y := by
    refine HasFDerivAt.add ((T s₀ σ).hasFDerivAt.comp y (hasFDerivAt_perp y)) ?_
    rw [coneMap_coface h]
    exact ((conePar_smooth O hκ F.smooth m σ hy0).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ᶠ z in 𝓝 y, ‖(G z-G y)-(φ z-φ y)‖ ≤ ε*‖z-y‖ := by
    filter_upwards [hg] with z hz
    convert hz using 2
    simp only [G,φ,coneFull]; abel
  obtain ⟨t,ht,hQ,hq⟩ := exists_quotient hG h1 v (hnear u hu y hyS hy0) he
  have ht' : 0 < t⁻¹ := inv_pos.mpr ht
  have e1 : X.perp τ σ (y+t • v)-X.perp τ σ y = t • X.perpLin τ σ v := perp_add_smul y v t
  have e2 : ‖X.perp τ σ (y+t • v)-X.perp τ σ y‖ = t*‖X.perpLin τ σ v‖ := by
    rw [e1,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  refine ⟨t⁻¹ • (φ (y+t • v)-φ y),hq,fun hv => ?_,fun w hw => ?_,?_,?_⟩
  · have h2 : X.perp τ σ (y+t • v) = X.perp τ σ y := by
      rw [← sub_eq_zero,e1,perpLin_of_mem hv,smul_zero]
    simp only [φ]
    rw [h2,sub_self,smul_zero]
  · have h2 (z : PL.𝔼 n) : ⟪φ z,fderiv ℝ (st.extMap τ) s₀ w⟫ = 0 :=
      F.normal s₀ hs hp σ h.subset u hu _ w hw
    rw [inner_smul_left,inner_sub_left,h2,h2,sub_zero,mul_zero]
  · rw [e2] at hQ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    calc c*‖X.perpLin τ σ v‖ = t⁻¹*(c*(t*‖X.perpLin τ σ v‖)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ ht'.le
  · have h2 : ‖φ (y+t • v)-φ y‖ ≤ c₁*‖X.perp τ σ (y+t • v)-X.perp τ σ y‖ :=
      hsh s₀ hs hp σ h.subset u hu _ _
    rw [e2] at h2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    calc _ ≤ t⁻¹*(c₁*(t*‖X.perpLin τ σ v‖)) := mul_le_mul_of_nonneg_left h2 ht'.le
      _ = c₁*‖X.perpLin τ σ v‖ := by field_simp
      _ ≤ 1*‖v‖ := mul_le_mul hc1.le (perpLin_le v) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

theorem ConeFam.lim (F : st.ConeFam τ T C Ψ) (O : OrthCut κ χ L Λ) (hκ : ContDiff ℝ ∞ₛ κ)
    (hτ : τ.val ∉ st.S) {s₀ : PL.𝔼 n} (hs : s₀ ∈ C) (hp : s₀ ∈ X.axPlane τ)
    (hb : X.axPt τ s₀ ∈ simplex τ.val) (hd : s₀ ∈ st.extDom τ) (h : τ.val ⊂ σ.val) :
    DerivLim (fun m => coneMap τ κ χ Ψ m σ) (immExterior X (some τ.val) σ (st.extDom σ))
      (X.chart σ (X.axPt τ s₀)) (st.coneLim τ σ s₀) := by
  intro k hk y hyR hy
  obtain ⟨c,hc,hquot⟩ := F.quotient O hκ hs hp hb h
  let T' : PL.𝔼 n →L[ℝ] PL.𝔼 N := (T s₀ σ).comp (X.perpLin τ σ)
  let D' : ℕ → PL.𝔼 n →L[ℝ] PL.𝔼 N := fun j => fderiv ℝ (coneMap τ κ χ Ψ (k j) σ) (y j)
  have hq (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ v, ∀ e > 0, ∃ q : PL.𝔼 N,
      ‖q-(T' v+D' j v)‖ ≤ ε*‖v‖+e ∧ (v ∈ X.axSub τ σ → q = 0) ∧
        (∀ w ∈ X.axSub τ τ, ⟪q,fderiv ℝ (st.extMap τ) s₀ w⟫ = 0) ∧
        c*‖X.perpLin τ σ v‖ ≤ ‖q‖ ∧ ‖q‖ ≤ ‖v‖ := by
    obtain ⟨δ,hδ,hev⟩ := hquot ε hε
    filter_upwards [hk.eventually hev,(Metric.tendsto_nhds.mp hy) δ hδ] with j h1 h2
    obtain ⟨-,h3,h4⟩ := immExterior_some h (hyR j)
    exact h1 (y j) h2 h3 h4
  have hbd : ∀ᶠ j in atTop, D' j ∈ closedBall (0 : PL.𝔼 n →L[ℝ] PL.𝔼 N) (2+‖T'‖) := by
    filter_upwards [hq 1 one_pos] with j hj
    rw [mem_closedBall,dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : ‖T' v+D' j v‖ ≤ 2*‖v‖ := by
      refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨q,q1,-,-,-,q5⟩ := hj v e he
      have := norm_sub_norm_le (T' v+D' j v) q
      rw [norm_sub_rev] at this
      linarith
    have h2 : D' j v = (T' v+D' j v)-T' v := by abel
    rw [h2]
    have := T'.le_opNorm v
    calc _ ≤ ‖T' v+D' j v‖+‖T' v‖ := norm_sub_le _ _
      _ ≤ 2*‖v‖+‖T'‖*‖v‖ := add_le_add h1 this
      _ = _ := by ring
  haveI : ProperSpace (PL.𝔼 n →L[ℝ] PL.𝔼 N) := FiniteDimensional.proper ℝ _
  obtain ⟨D,-,φ,hφ,hl⟩ := (isCompact_closedBall (0 : PL.𝔼 n →L[ℝ] PL.𝔼 N) (2+‖T'‖)).tendsto_subseq'
    hbd.frequently
  have hV (v : PL.𝔼 n) (e : ℝ) (he : 0 < e) : ∃ q : PL.𝔼 N, ‖q-(T' v+D v)‖ ≤ e ∧
      (v ∈ X.axSub τ σ → q = 0) ∧ (∀ w ∈ X.axSub τ τ, ⟪q,fderiv ℝ (st.extMap τ) s₀ w⟫ = 0) ∧
      c*‖X.perpLin τ σ v‖ ≤ ‖q‖ := by
    have h1 : Tendsto (fun j => D' (φ j) v) atTop (𝓝 (D v)) :=
      ((ContinuousLinearMap.apply ℝ (PL.𝔼 N) v).continuous.tendsto D).comp hl
    have hv : 0 < ‖v‖+1 := by positivity
    obtain ⟨j,j1,j2⟩ := (((Metric.tendsto_nhds.mp h1) (e/3) (by positivity)).and
      (hφ.tendsto_atTop.eventually (hq (e/(3*(‖v‖+1))) (by positivity)))).exists
    obtain ⟨q,q1,q2,q3,q4,-⟩ := j2 v (e/3) (by positivity)
    refine ⟨q,?_,q2,q3,q4⟩
    have h2 : e/(3*(‖v‖+1))*‖v‖ ≤ e/3 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg v]
    rw [dist_eq_norm] at j1
    have h3 : q-(T' v+D v) = (q-(T' v+D' (φ j) v))+(D' (φ j) v-D v) := by abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hax (v) (hv : v ∈ X.axSub τ σ) : T' v+D v = 0 := by
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun e he => ?_) (norm_nonneg _))
    obtain ⟨q,q1,q2,-,-⟩ := hV v e he
    rwa [q2 hv,zero_sub,norm_neg,← zero_add e] at q1
  have horth (v) (w) (hw : w ∈ X.axSub τ τ) :
      ⟪T' v+D v,fderiv ℝ (st.extMap τ) s₀ w⟫ = 0 := by
    set a := fderiv ℝ (st.extMap τ) s₀ w
    have h1 : |⟪T' v+D v,a⟫| ≤ 0 := by
      refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨q,q1,-,q3,-⟩ := hV v (e/(‖a‖+1)) (by positivity)
      have h2 : ⟪T' v+D v,a⟫ = -⟪q-(T' v+D v),a⟫ := by rw [inner_sub_left,q3 w hw]; ring
      rw [h2,abs_neg,zero_add]
      calc _ ≤ ‖q-(T' v+D v)‖*‖a‖ := abs_real_inner_le_norm _ _
        _ ≤ e/(‖a‖+1)*(‖a‖+1) := mul_le_mul q1 (by linarith) (norm_nonneg _) (by positivity)
        _ = e := by field_simp
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have hlow (v) : c*‖X.perpLin τ σ v‖ ≤ ‖T' v+D v‖ := by
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨q,q1,-,-,q4⟩ := hV v e he
    have := norm_sub_norm_le q (T' v+D v)
    linarith
  refine ⟨φ,hφ,D,⟨fun v hv => ?_,?_⟩,hl⟩
  · have h1 := hax v hv
    have h2 : T' v = 0 := by
      change T s₀ σ (X.perpLin τ σ v) = 0
      rw [perpLin_of_mem hv,map_zero]
    rwa [h2,zero_add] at h1
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ v)+(T' v+D v) = 0 := by
      have h2 : fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀)) v+D v = 0 := hv
      rw [F.deriv s₀ hs hp σ h.subset v] at h2
      rw [← h2]; change _+(T s₀ σ (X.perpLin τ σ v)+D v) = _; abel
    have h2 := horth v _ (footLin_mem h.subset v)
    have h3 := norm_sq_orth h2
    rw [h1,norm_zero] at h3
    have h4 : ‖fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ v)‖ = 0 := by
      nlinarith [sq_nonneg ‖fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ v)‖,sq_nonneg ‖T' v+D v‖]
    have h5 : ‖T' v+D v‖ = 0 := by
      nlinarith [sq_nonneg ‖fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ v)‖,sq_nonneg ‖T' v+D v‖]
    have h6 : X.footLin τ σ v = 0 := by
      apply st.extMap_imm τ hτ _ hd; rw [norm_eq_zero.mp h4,map_zero]
    have h7 : ‖X.perpLin τ σ v‖ = 0 := by
      have := hlow v
      rw [h5] at this
      exact le_antisymm (nonpos_of_mul_nonpos_right this hc) (norm_nonneg _)
    have h8 := tube_pythag (τ := τ) (σ := σ) v
    rw [h6,h7,norm_zero] at h8
    have h9 : ‖v‖^2 = 0 := by rw [h8]; ring
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h9)

/-- Frozen secants are short. -/
theorem ConeFam.frozen_short (F : st.ConeFam τ T C Ψ) (hτ : τ.val ∉ st.S) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → s₀ ∈ st.extDom τ →
      ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ u ∈ Icc (0:ℝ) 1, ∀ y z,
        ‖fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀)) (y-z)+
          (coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ y)-coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ z))‖ ≤
            c*‖y-z‖ := by
  obtain ⟨c₁,hc0,hc1,hsh⟩ := F.short
  obtain ⟨c₂,hd0,hd1,hA⟩ := st.fderiv_short hτ
  have hm : 0 ≤ max c₁ c₂ := hc0.trans (le_max_left _ _)
  refine ⟨max c₁ c₂,hm,max_lt hc1 hd1,fun s₀ hs hp hd σ h u hu y z => ?_⟩
  have e : fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀)) (y-z)+
      (coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ y)-coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ z)) =
      fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ (y-z))+
        (coneFull T Ψ s₀ u σ (X.perp τ σ y)-coneFull T Ψ s₀ u σ (X.perp τ σ z)) := by
    rw [F.deriv s₀ hs hp σ h,← perp_sub,map_sub (T s₀ σ)]; unfold coneFull; abel
  have ho : ⟪coneFull T Ψ s₀ u σ (X.perp τ σ y)-coneFull T Ψ s₀ u σ (X.perp τ σ z),
      fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ (y-z))⟫ = 0 := by
    have h2 (w : PL.𝔼 n) := F.normal s₀ hs hp σ h u hu (w-X.chart σ (X.ctr τ)) _ (footLin_mem h (y-z))
    have h3 : ∀ w, X.perp τ σ w = X.perpLin τ σ (w-X.chart σ (X.ctr τ)) := fun w => rfl
    rw [inner_sub_left,h3 y,h3 z,h2 y,h2 z,sub_zero]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_orth ho,mul_pow,tube_pythag (τ := τ) (σ := σ) (y-z),mul_add]
  have a1 : ‖fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ (y-z))‖ ≤ max c₁ c₂*‖X.footLin τ σ (y-z)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hA s₀ hd).trans (le_max_right _ _)) (norm_nonneg _))
  have a2 : ‖coneFull T Ψ s₀ u σ (X.perp τ σ y)-coneFull T Ψ s₀ u σ (X.perp τ σ z)‖ ≤
      max c₁ c₂*‖X.perpLin τ σ (y-z)‖ := by
    rw [← perp_sub]
    exact (hsh s₀ hs hp σ h u hu _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
  have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
  rw [mul_pow] at b1 b2
  linarith

theorem ConeFam.loc (F : st.ConeFam τ T C Ψ) (O : OrthCut κ χ L Λ) (R : st.AxisReady τ)
    (hτ : τ.val ∉ st.S) (hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ) (h : τ.val ⊆ σ.val) :
    ∃ c : ℝ, c < 1 ∧ ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∃ δ > 0,
      ∀ᶠ m in atTop, ∀ y z, dist y (X.chart σ (X.axPt τ s₀)) < δ →
        dist z (X.chart σ (X.axPt τ s₀)) < δ →
          dist (st.newMap (coneMap τ κ χ Ψ) m σ y) (st.newMap (coneMap τ κ χ Ψ) m σ z) ≤
            c*dist y z := by
  have hσ := st.coface_not_mem hτ h
  by_cases h' : τ.val ⊂ σ.val
  swap
  · obtain ⟨c,-,hc1,hs⟩ := st.extMap_strict_short σ hσ
    refine ⟨c,hc1,fun s₀ hs₀ hp => ?_⟩
    obtain ⟨-,-,b3⟩ := R s₀ (hCD s₀ hs₀ hp) hp
    obtain ⟨δ,hδ,h1⟩ := Metric.isOpen_iff.mp (st.extDom_open σ hσ) _ (b3 σ h)
    refine ⟨δ,hδ,Eventually.of_forall fun m y z hy hz => ?_⟩
    simp only [newMap]
    rw [coneMap_off h',coneMap_off h',add_zero,add_zero]
    exact hs y (h1 hy) z (h1 hz)
  obtain ⟨c,hc0,hc1,hs⟩ := F.frozen_short hτ
  refine ⟨(c+1)/2,by linarith,fun s₀ hs₀ hp => ?_⟩
  have hd := hCD s₀ hs₀ hp
  obtain ⟨b1,-,b3⟩ := R s₀ hd hp
  have he : 0 < (1-c)/4 := by linarith
  obtain ⟨δ₁,hδ₁,k1⟩ := strict_near hσ (b3 σ h) he
  obtain ⟨δ₂,hδ₂,ε',hε',k2⟩ := F.pair hp b1 one_pos he h h
  obtain ⟨δ₃,hδ₃,k3⟩ := weight_pair (X := X) (τ := τ) O one_pos hε'
  refine ⟨min δ₁ (min (δ₂/2) δ₃),lt_min hδ₁ (lt_min (half_pos hδ₂) hδ₃),k3.mono fun m hm => ?_⟩
  have key (y z : PL.𝔼 n) (hy : dist y (X.chart σ (X.axPt τ s₀)) < min δ₁ (min (δ₂/2) δ₃))
      (hz : dist z (X.chart σ (X.axPt τ s₀)) < min δ₁ (min (δ₂/2) δ₃))
      (hr : ‖X.perp τ σ z‖ ≤ ‖X.perp τ σ y‖) :
      dist (st.newMap (coneMap τ κ χ Ψ) m σ y) (st.newMap (coneMap τ κ χ Ψ) m σ z) ≤
        (c+1)/2*dist y z := by
    have hy2 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hz2 := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hyz : ‖y-z‖ < δ₂ := by
      rw [← dist_eq_norm]
      have := dist_triangle_right y z (X.chart σ (X.axPt τ s₀))
      linarith
    have hz3 : ‖X.perp τ σ z‖ < δ₃ := by
      have h4 := perp_lip (X := X) (τ := τ) (σ := σ) z (X.chart σ (X.axPt τ s₀))
      rw [perp_axis b1,sub_zero,← dist_eq_norm] at h4
      exact h4.trans_lt (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hlip := perp_lip (X := X) (τ := τ) (σ := σ) y z
    have hflip := foot_lip (X := X) (τ := τ) (σ := σ) y z
    have hrr := (norm_sub_norm_le (X.perp τ σ y) (X.perp τ σ z)).trans hlip
    have a1 := (k1 y z (hy.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))).2
    have a2 := hm σ σ y z ‖y-z‖ hz3 (by linarith) (by linarith) hr
    have a3 := k2 y z ‖y-z‖ (orthWeight X τ κ χ m σ y) (orthWeight X τ κ χ m σ z)
      (hy2.trans (half_lt_self hδ₂)) (hz2.trans (half_lt_self hδ₂)) (norm_nonneg _) hyz
      (link_self y z) a2
    have a4 := hs s₀ hs₀ hp hd σ h _ (weight_mem (τ := τ) O m σ y) y z
    rw [dist_eq_norm,dist_eq_norm]
    simp only [newMap]
    rw [coneMap_coface h']
    set u := orthWeight X τ κ χ m σ y
    set A := coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ y)-coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ z)
    have e : st.extMap σ y+conePre τ κ χ Ψ m σ y-(st.extMap σ z+conePre τ κ χ Ψ m σ z) =
        (st.extMap σ y-st.extMap σ z-fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀)) (y-z))+
        ((conePre τ κ χ Ψ m σ y-conePre τ κ χ Ψ m σ z)-A)+
        (fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀)) (y-z)+A) := by abel
    rw [e]
    have a3' : ‖(conePre τ κ χ Ψ m σ y-conePre τ κ χ Ψ m σ z)-A‖ ≤ (1-c)/4*‖y-z‖ := a3
    refine (norm_add₃_le).trans ?_
    linarith
  intro y z hy hz
  rcases le_total ‖X.perp τ σ z‖ ‖X.perp τ σ y‖ with hr | hr
  · exact key y z hy hz hr
  · rw [dist_comm,dist_comm y z]; exact key z y hz hy hr

/-- A linear lower bound for the derivative of the map of `τ` along `τ`. -/
theorem axis_lower (hτ : τ.val ∉ st.S) {s : PL.𝔼 n} (hs : s ∈ st.extDom τ) :
    ∃ c > 0, ∀ w ∈ X.axSub τ τ, c*‖w‖ ≤ ‖fderiv ℝ (st.extMap τ) s w‖ := by
  obtain ⟨K,hK,hl⟩ := (fderiv ℝ (st.extMap τ) s).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr (st.extMap_imm τ hτ s hs))
  have hK' : (0:ℝ) < K := hK
  refine ⟨(K:ℝ)⁻¹,inv_pos.mpr hK',fun w _ => ?_⟩
  have h1 := hl.le_mul_dist w 0
  rw [dist_zero_right,map_zero,dist_zero_right] at h1
  rw [inv_mul_le_iff₀ hK']; exact h1

theorem ConeFam.pairs (F : st.ConeFam τ T C Ψ) (O : OrthCut κ χ L Λ) (R : st.AxisReady τ)
    (hτ : τ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ) (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) (ha : X.chart τ x ∈ st.extAdm τ)
    (hC : X.chart τ x ∈ C) : ∃ c > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop,
      ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val, ‖y-x‖ < δ → ‖z-x‖ < δ →
        ∃ D, ‖coneMap τ κ χ Ψ m σ (X.chart σ y)-coneMap τ κ χ Ψ m θ (X.chart θ z)-D‖ ≤ ε*‖y-z‖ ∧
          c*‖y-z‖ ≤ ‖st.dext σ x (y-x)-st.dext θ x (z-x)+D‖ ∧
          st.PairBound σ θ x st.η₀ (y-x) (z-x) (st.dext σ x (y-x)-st.dext θ x (z-x)+D) := by
  have hσ := st.coface_not_mem hτ h1
  have hθ := st.coface_not_mem hτ h2
  have hp := chart_mem_plane (X := X) hx
  have hxe : X.axPt τ (X.chart τ x) = x := axPt_chart hx
  have hd := hCD _ hC hp
  obtain ⟨b1,-,b3⟩ := R _ hd hp
  have hxσ := simplex_mono h1 hx
  have hxθ := simplex_mono h2 hx
  have hrel := st.admissible_trace_relativeInterior τ hτ hbdry x hx ha
  have haσ := (st.adm_face_trace σ τ hσ h1 x hx).mpr ha
  obtain ⟨c₁,hc₁,hlow⟩ := F.lower _ hC hp σ θ h1 h2
  obtain ⟨c₂,hc₂,hA⟩ := axis_lower hτ hd
  obtain ⟨c₃,hc₃,hlin⟩ := X.lin_lower τ
  obtain ⟨K,hK,hlink⟩ := link_faces (st := st) hτ h1 h2
  let A := fderiv ℝ (st.extMap τ) (X.chart τ x)
  let S := 1/c₁+1/(c₃*c₂)
  have hS : 0 < S := by positivity
  refine ⟨1/S,by positivity,fun ε hε => ?_⟩
  obtain ⟨δ₁,hδ₁,ε',hε',k1⟩ := F.pair hp b1 hK hε h1 h2
  obtain ⟨δ₂,hδ₂,ε'',hε'',k2⟩ := F.pair hp b1 hK hε h2 h1
  obtain ⟨δ₃,hδ₃,k3⟩ := weight_pair (X := X) (τ := τ) O hK hε'
  obtain ⟨δ₄,hδ₄,k4⟩ := weight_pair (X := X) (τ := τ) O hK hε''
  rw [hxe] at k1 k2
  let δ₀ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  obtain ⟨δ₅,hδ₅,k5⟩ := Metric.continuous_iff.mp (X.chart_continuous σ) x δ₀ hδ₀
  obtain ⟨δ₆,hδ₆,k6⟩ := Metric.continuous_iff.mp (X.chart_continuous θ) x δ₀ hδ₀
  refine ⟨min (δ₀/2) (min δ₅ δ₆),lt_min (half_pos hδ₀) (lt_min hδ₅ hδ₆),?_⟩
  filter_upwards [k3,k4] with m m3 m4 y hy z hz hyx hzx
  have hdyz : ‖y-z‖ < δ₀ := by
    have e1 : y-z = (y-x)-(z-x) := by abel
    rw [e1]
    have := norm_sub_le (y-x) (z-x)
    have := hyx.trans_le (min_le_left _ _)
    have := hzx.trans_le (min_le_left _ _)
    linarith
  have hy' := k5 y (by rw [dist_eq_norm]; exact hyx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hz' := k6 z (by rw [dist_eq_norm]; exact hzx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hl := hlink y hy z hz
  have hrad (ω : X.K.faces) (w : PL.𝔼 X.m) (hw : dist (X.chart ω w) (X.chart ω x) < δ₀) :
      ‖X.perp τ ω (X.chart ω w)‖ < δ₀ := by
    have h4 := perp_lip (X := X) (τ := τ) (σ := ω) (X.chart ω w) (X.chart ω x)
    rw [perp_axis hx,sub_zero,← dist_eq_norm] at h4
    exact h4.trans_lt hw
  -- the comparison with frozen parameters
  have hcmp : ∃ u ∈ Icc (0:ℝ) 1, ‖coneMap τ κ χ Ψ m σ (X.chart σ y)-
      coneMap τ κ χ Ψ m θ (X.chart θ z)-
        (coneVal (Ψ σ) (u,X.chart τ x,0) (X.perp τ σ (X.chart σ y))-
          coneVal (Ψ θ) (u,X.chart τ x,0) (X.perp τ θ (X.chart θ z)))‖ ≤ ε*‖y-z‖ := by
    rw [coneMap_face h1 m hy,coneMap_face h2 m hz]
    rcases le_total ‖X.perp τ θ (X.chart θ z)‖ ‖X.perp τ σ (X.chart σ y)‖ with hr | hr
    · refine ⟨_,weight_mem (τ := τ) O m σ (X.chart σ y),?_⟩
      exact k1 _ _ ‖y-z‖ _ _ (hy'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (hz'.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (norm_nonneg _)
        (hdyz.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hl
        (m3 σ θ _ _ _ ((hrad θ z hz').trans_le ((min_le_right _ _).trans (min_le_left _ _))) hl.foot
          hl.radius hr)
    · refine ⟨_,weight_mem (τ := τ) O m θ (X.chart θ z),?_⟩
      have hls := hl.symm
      have := k2 _ _ ‖y-z‖ _ _ (hz'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        (hy'.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (norm_nonneg _)
        (hdyz.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hls
        (m4 θ σ _ _ _ ((hrad σ y hy').trans_le ((min_le_right _ _).trans (min_le_right _ _))) hls.foot
          hls.radius hr)
      rw [← norm_neg] at this
      convert this using 2
      unfold conePre conePar
      abel
  obtain ⟨u,hu,hcmp⟩ := hcmp
  refine ⟨_,hcmp,?_⟩
  -- longitudinal and transverse parts
  let Δ := X.foot τ σ (X.chart σ y)-X.foot τ θ (X.chart θ z)
  let q := coneFull T Ψ (X.chart τ x) u σ (X.perp τ σ (X.chart σ y))-
    coneFull T Ψ (X.chart τ x) u θ (X.perp τ θ (X.chart θ z))
  have hdext (ω : X.K.faces) (ho : τ.val ⊆ ω.val) (w : PL.𝔼 X.m) : st.dext ω x (w-x) =
      A (X.foot τ ω (X.chart ω w)-X.chart τ x)+T (X.chart τ x) ω (X.perp τ ω (X.chart ω w)) := by
    have h3 := F.deriv _ hC hp ω ho (X.lin ω (w-x))
    rw [hxe] at h3
    change fderiv ℝ (st.extMap ω) (X.chart ω x) (X.lin ω (w-x)) = _
    rw [h3,X.lin_sub,← foot_sub,← perp_sub,foot_axis ho hx,perp_axis hx,sub_zero]
  have hW : st.dext σ x (y-x)-st.dext θ x (z-x)+
      (coneVal (Ψ σ) (u,X.chart τ x,0) (X.perp τ σ (X.chart σ y))-
        coneVal (Ψ θ) (u,X.chart τ x,0) (X.perp τ θ (X.chart θ z))) = A Δ+q := by
    rw [hdext σ h1,hdext θ h2]
    simp only [Δ,q,coneFull,map_sub]; abel
  rw [hW]
  have hΔ : Δ ∈ X.axSub τ τ := by
    have e : Δ = X.footLin τ σ (X.chart σ y-X.chart σ (X.ctr τ))-
        X.footLin τ θ (X.chart θ z-X.chart θ (X.ctr τ)) := by
      simp only [Δ,Polyhedron.foot]; abel
    rw [e]; exact Submodule.sub_mem _ (footLin_mem h1 _) (footLin_mem h2 _)
  have hq (w : PL.𝔼 n) (hw : w ∈ X.axSub τ τ) : ⟪q,A w⟫ = 0 := by
    simp only [q]
    rw [inner_sub_left]
    have e1 := F.normal _ hC hp σ h1 u hu (X.chart σ y-X.chart σ (X.ctr τ)) w hw
    have e2 := F.normal _ hC hp θ h2 u hu (X.chart θ z-X.chart θ (X.ctr τ)) w hw
    change ⟪coneFull T Ψ (X.chart τ x) u σ (X.perp τ σ (X.chart σ y)),A w⟫ = 0 at e1
    change ⟪coneFull T Ψ (X.chart τ x) u θ (X.perp τ θ (X.chart θ z)),A w⟫ = 0 at e2
    rw [e1,e2,sub_zero]
  constructor
  · have n1 := le_orth_left (hq Δ hΔ)
    have n2 := le_orth_right (hq Δ hΔ)
    have n3 := hlow u hu y hy z hz
    have n4 := hA Δ hΔ
    let a := X.axPart τ σ (y-X.ctr τ)
    let b := X.axPart τ θ (z-X.ctr τ)
    have n5 : c₃*‖a-b‖ ≤ ‖Δ‖ := by
      have h3 := hlin (a-b) (Submodule.sub_mem _ (axPart_mem _) (axPart_mem _))
      have h4 : X.lin τ (a-b) = Δ := by
        rw [map_sub,(lin_axPart h1 _).2,(lin_axPart h2 _).2,X.lin_sub,X.lin_sub]
        simp only [Δ,Polyhedron.foot]; abel
      rwa [h4] at h3
    have n6 : ‖y-z‖ ≤ ‖((y-X.ctr τ)-a)-((z-X.ctr τ)-b)‖+‖a-b‖ := by
      have : y-z = (((y-X.ctr τ)-a)-((z-X.ctr τ)-b))+(a-b) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have m1 : ‖((y-X.ctr τ)-a)-((z-X.ctr τ)-b)‖ ≤ 1/c₁*‖A Δ+q‖ := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ hc₁,mul_comm]
      exact n3.trans n2
    have m2 : ‖a-b‖ ≤ 1/(c₃*c₂)*‖A Δ+q‖ := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      calc ‖a-b‖*(c₃*c₂) = c₂*(c₃*‖a-b‖) := by ring
        _ ≤ c₂*‖Δ‖ := mul_le_mul_of_nonneg_left n5 hc₂.le
        _ ≤ _ := n4.trans n1
    rw [one_div,← div_eq_inv_mul,div_le_iff₀ hS]
    calc ‖y-z‖ ≤ 1/c₁*‖A Δ+q‖+1/(c₃*c₂)*‖A Δ+q‖ := by linarith
      _ = _ := by simp only [S]; ring
  · intro I r L' hL z' t
    have hLm (z) : L' z ∈ faceSpan τ.val := hL.mem_carrier hσ haσ τ hx h1 z
    have e1 (z) : st.dext σ x (L' z) = A (X.lin τ (L' z)) :=
      st.deriv_axis hτ h1 hx hd (hxe ▸ b3 σ h1) (hLm z)
    have hsec (ω : X.K.faces) (ho : τ.val ⊆ ω.val) (w : PL.𝔼 X.m) :
        X.axPart τ ω w ∈ tangentSector ω.val x := by
      have h3 := sector_add_axis ho hrel (sub_mem_sector (simplex_mono ho hx) (simplex_mono ho hx))
        (axPart_mem (X := X) (τ := τ) (σ := ω) w)
      rwa [sub_self,zero_add] at h3
    have h3 := st.pair_bound hσ hθ hxσ hxθ haσ (hsec σ h1 (y-x)) (hsec θ h2 (z-x)) I r L' hL z' t
    have hcomp (ω : X.K.faces) (ho : τ.val ⊆ ω.val) (w : PL.𝔼 X.m) :
        X.comp ω L' (X.axPart τ ω w) = X.comp ω L' w := by
      have h4 := comp_axis ho hLm 1 w
      rwa [one_smul,sub_sub_cancel] at h4
    have haxd (ω : X.K.faces) (ho : τ.val ⊆ ω.val) (w : PL.𝔼 X.m) :
        st.dext ω x (X.axPart τ ω (w-x)) = A (X.foot τ ω (X.chart ω w)-X.chart τ x) := by
      have h4 : st.dext ω x (X.axPart τ ω (w-x)) = A (X.lin τ (X.axPart τ ω (w-x))) :=
        st.deriv_axis hτ ho hx hd (hxe ▸ b3 ω ho) (axPart_mem _)
      rw [h4,(lin_axPart ho _).2,X.lin_sub,← foot_sub,foot_axis ho hx]
    have hW₀ : st.dext σ x (X.axPart τ σ (y-x))-st.dext θ x (X.axPart τ θ (z-x)) = A Δ := by
      rw [haxd σ h1,haxd θ h2,← map_sub]
      congr 1; simp only [Δ]; abel
    rw [hcomp σ h1,hcomp θ h2,hW₀] at h3
    have e4 : A Δ+q-st.dext σ x (L' (X.comp σ L' (y-x)-X.comp θ L' (z-x))) =
        (A Δ-st.dext σ x (L' (X.comp σ L' (y-x)-X.comp θ L' (z-x))))+q := by abel
    have e5 : ⟪st.dext σ x (L' z'),q⟫ = 0 := by
      rw [e1,real_inner_comm]; exact hq _ (lin_mem_axSub (hLm z'))
    rw [e4,inner_add_right,e5,add_zero]
    refine h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ st.η₀_pos.le)
      (Real.sqrt_nonneg _))
    have e6 : A Δ+q-st.dext σ x (L' t) = A (Δ-X.lin τ (L' t))+q := by rw [e1,map_sub A Δ (X.lin τ (L' t))]; abel
    have e7 : A Δ-st.dext σ x (L' t) = A (Δ-X.lin τ (L' t)) := by
      rw [e1,map_sub A Δ (X.lin τ (L' t))]
    rw [e6,e7]
    exact le_orth_left (hq _ (Submodule.sub_mem _ hΔ (lin_mem_axSub (hLm t))))

/-- A family of conical profiles gives a tube perturbation. -/
theorem ConeFam.tubePert (F : st.ConeFam τ T C Ψ) (O : OrthCut κ χ L Λ) (R : st.AxisReady τ)
    (hτ : τ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) {r₀ : ℝ}
    (hL : ∀ m, L m ≤ r₀) (hκ : ContDiff ℝ ∞ₛ κ) (hκC : tsupport κ ⊆ C)
    (hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ) :
    st.TubePert τ C r₀ (some τ.val) (coneMap τ κ χ Ψ) (st.coneLim τ) st.η₀ := by
  classical
  have hsupp (m) {σ : X.K.faces} {y} (hy : (coneMap τ κ χ Ψ m σ y : PL.𝔼 N) ≠ 0) :
      ‖X.perp τ σ y‖ ≤ L m ∧ X.foot τ σ y ∈ C := by
    have h : τ.val ⊂ σ.val := by by_contra h; exact hy (coneMap_off h m y)
    rw [coneMap_coface h] at hy
    have hw : orthWeight X τ κ χ m σ y ≠ 0 := by
      intro h0
      apply hy
      unfold conePre conePar coneVal
      rw [h0,F.zero,smul_zero]
    constructor
    · by_contra hn
      apply hw
      unfold orthWeight
      rw [O.χ_one m _ (not_le.mp hn).le,sub_self,mul_zero]
    · refine hκC ?_
      by_contra hn
      apply hw
      unfold orthWeight
      rw [image_eq_zero_of_notMem_tsupport hn,zero_mul]
  have hax {s₀} (hs : s₀ ∈ C) (hp : s₀ ∈ X.axPlane τ) : st.AxPoint τ (X.axPt τ s₀) :=
    R.point (by rw [chart_axPt hp]; exact hCD s₀ hs hp)
  obtain ⟨M,hM⟩ := F.exists_const
  have hM0 := (hM τ).nonneg
  refine ⟨fun σ h m y => coneMap_off (fun h' => h h'.subset) m y,
    ⟨L,O.L_lim,hL,fun σ h m y hy => hsupp m hy⟩,
    ⟨fun m => M*L m,by simpa using O.L_lim.const_mul M,fun σ h m y => ?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · by_cases h0 : (coneMap τ κ χ Ψ m σ y : PL.𝔼 N) = 0
    · rw [h0,norm_zero]; have := O.L_pos m; positivity
    · have h1 := (hsupp m h0).1
      have h2 : τ.val ⊂ σ.val := by by_contra h; exact h0 (coneMap_off h m y)
      rw [coneMap_coface h2]
      exact (coneVal_norm_le (hM σ) _ _).trans (mul_le_mul_of_nonneg_left h1 hM0)
  · intro m σ θ h1 h2 x hx hx' _
    rw [coneMap_face h1 m hx,coneMap_face h2 m hx']
    have hf := foot_common h1 h2 hx hx'
    have hn := perp_norm_common h1 h2 hx hx'
    unfold conePre conePar orthWeight coneVal
    rw [hf,hn,F.coh σ θ h1 h2 _ _ hn (fun T hT => hT σ θ h1 h2 x hx hx')]
  · intro σ h m
    by_cases h' : τ.val ⊂ σ.val
    · intro y hy
      rw [coneMap_coface h']
      exact ((conePar_smooth O hκ F.smooth m σ (regularExterior_some h' hy).2).of_le
        (show ((2:ℕ∞):WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
    · exact (contDiffOn_const (c := (0:PL.𝔼 N))).congr fun y _ => coneMap_off h' m y
  · intro σ h
    exact F.loc O R hτ hCD h
  · intro σ h s₀ hs hp
    have hp' := hax hs hp
    have hd := hCD s₀ hs hp
    by_cases h' : τ.val ⊂ σ.val
    · exact F.lim O hκ hτ hs hp hp'.mem hd h'
    · intro k hk y hy hyl
      refine ⟨id,strictMono_id,0,⟨fun v _ => rfl,?_⟩,?_⟩
      · rw [add_zero]
        exact st.extMap_imm σ (st.coface_not_mem hτ h) _ (hp'.dom σ h)
      · have h1 (m : ℕ) : (coneMap τ κ χ Ψ m σ : PL.𝔼 n → PL.𝔼 N) = fun _ => 0 :=
          funext fun y => coneMap_off h' m y
        have h2 : (fun j => fderiv ℝ (coneMap τ κ χ Ψ (k (id j)) σ : PL.𝔼 n → PL.𝔼 N) (y (id j))) =
            fun _ => 0 := by
          ext1 j; rw [h1]; exact fderiv_const_apply _
        change Tendsto (fun j => fderiv ℝ (coneMap τ κ χ Ψ (k (id j)) σ : PL.𝔼 n → PL.𝔼 N) (y (id j)))
          atTop (𝓝 0)
        rw [h2]; exact tendsto_const_nhds
  · intro σ h s₀ hs hp D hD
    exact hD.2
  · intro σ h x hx ha hC D hD i hi hc
    exact hD.1 _ (lin_mem_axSub (sub_mem_faceSpan hi hx))
  · intro σ θ h1 h2 x hx ha hC
    exact F.pairs O R hτ hbdry hCD h1 h2 hx ha hC

end SkeletonState
end PL

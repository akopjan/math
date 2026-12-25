module

public import MultiCommit
public import ContactPersistence
public import TangentGeometry

@[expose] public section

/-! The differential conditions (27), (28) and the injectivity of the fans for
late members of a sequence of new exterior maps with a secant model. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Derivatives of the new maps along the old contact directions converge to
the old ones. -/
def SkeletonState.ContactLim (st : SkeletonState X N) (axis : Option (Finset (PL.𝔼 X.m)))
    (V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N) : Prop :=
  ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x ∈ simplex σ.val, X.chart σ x ∈ st.extAdm σ →
    ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
      contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ x) = 0 →
      ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop, ∀ p ∈ simplex σ.val, ‖p-x‖ < δ →
        X.chart σ p ∈ regularExterior X axis σ (st.extDom σ) →
          ‖fderiv ℝ (V m σ) (X.chart σ p) (X.lin σ ((st.marks i).p-x))-
            fderiv ℝ (st.extMap σ) (X.chart σ x) (X.lin σ ((st.marks i).p-x))‖ ≤ ε

theorem regularExterior_sub (axis : Option (Finset (PL.𝔼 X.m))) (σ : X.K.faces)
    (O : Set (PL.𝔼 n)) : regularExterior X axis σ O ⊆ O := by
  intro y hy
  cases axis with
  | none => exact hy
  | some τ =>
    unfold regularExterior at hy
    dsimp only at hy
    split_ifs at hy
    · exact hy.1
    · exact hy

theorem Polyhedron.comp_norm_le' (X : Polyhedron n) (σ : X.K.faces) {r : ℕ}
    (M : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (κ : ℝ) (hκ : 0 ≤ κ) (hM : ∀ z, ‖X.lin σ (M z)‖ ≤ κ*‖z‖)
    (u : PL.𝔼 X.m) : ‖X.comp σ M u‖ ≤ κ*‖X.lin σ u‖ := by
  set a := X.comp σ M u with ha
  have h1 : ‖a‖*‖a‖ = ⟪X.lin σ (M a),X.lin σ u⟫ := by
    rw [X.comp_inner,← ha,real_inner_self_eq_norm_mul_norm]
  have h2 := real_inner_le_norm (X.lin σ (M a)) (X.lin σ u)
  have h3 := mul_le_mul_of_nonneg_right (hM a) (norm_nonneg (X.lin σ u))
  by_cases h0 : ‖a‖ = 0
  · rw [h0]; positivity
  · have hpos := lt_of_le_of_ne (norm_nonneg a) (Ne.symm h0)
    rw [← h1] at h2
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ _ := h2
      _ ≤ κ*‖a‖*‖X.lin σ u‖ := h3
      _ = _ := by ring

/-- Displacements in the common face have equal components along common
directions. -/
theorem Polyhedron.comp_common' (X : Polyhedron n) (σ θ : X.K.faces) (Φ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 n)
    (hΦ : ∀ x y, x ∈ simplex σ.val → x ∈ simplex θ.val →
      y ∈ simplex σ.val → y ∈ simplex θ.val → Φ (X.lin σ (x-y)) = X.lin θ (x-y)) {r : ℕ}
    (M : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (hM : ∀ z, Φ (X.lin σ (M z)) = X.lin θ (M z))
    (p q : PL.𝔼 X.m) (hp : p ∈ simplex σ.val) (hp' : p ∈ simplex θ.val) (hq : q ∈ simplex σ.val)
    (hq' : q ∈ simplex θ.val) : X.comp σ M (p-q) = X.comp θ M (p-q) := by
  refine ext_of_inner_left fun z => ?_
  rw [← X.comp_inner,← X.comp_inner,← hM z,← hΦ p q hp hp' hq hq',Φ.inner_map_map]

/-- The components of two sector directions along small common directions
differ little when the directions are close. -/
theorem Polyhedron.comp_fan_bound (X : Polyhedron n) (σ θ : X.K.faces) (Φ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 n)
    (hΦ : ∀ x y, x ∈ simplex σ.val → x ∈ simplex θ.val →
      y ∈ simplex σ.val → y ∈ simplex θ.val → Φ (X.lin σ (x-y)) = X.lin θ (x-y)) :
    ∃ C > 0, ∀ p, p ∈ simplex σ.val → p ∈ simplex θ.val →
      ∀ u ∈ tangentSector σ.val p, ∀ v ∈ tangentSector θ.val p,
      ∀ (r : ℕ) (M : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (κ : ℝ), 0 ≤ κ →
        (∀ z, Φ (X.lin σ (M z)) = X.lin θ (M z)) → (∀ z, ‖X.lin σ (M z)‖ ≤ κ*‖z‖) →
        ‖X.comp σ M u-X.comp θ M v‖ ≤ C*κ*‖u-v‖ := by
  by_cases hne : ∃ x, x ∈ simplex σ.val ∧ x ∈ simplex θ.val
  swap
  · exact ⟨1,one_pos,fun p hp hp' => (hne ⟨p,hp,hp'⟩).elim⟩
  obtain ⟨C₀,hC₀,hpair⟩ := X.exists_pair_point σ θ hne
  let B := ‖X.lin σ‖+‖X.lin θ‖+1
  have hB : 0 < B := by positivity
  refine ⟨B*C₀,by positivity,fun p hp hp' u ⟨ε₁,hε₁,hu⟩ v ⟨ε₂,hε₂,hv⟩ r M κ hκ hM hMκ => ?_⟩
  let t := min ε₁ ε₂/2
  have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have ht : 0 < t := half_pos hm
  have hu' := hu t ⟨ht,(half_lt_self hm).trans_le (min_le_left _ _)⟩
  have hv' := hv t ⟨ht,(half_lt_self hm).trans_le (min_le_right _ _)⟩
  obtain ⟨q,hq,hq',hb⟩ := hpair _ hu' _ hv'
  have hMκ' (z) : ‖X.lin θ (M z)‖ ≤ κ*‖z‖ := by rw [← hM,Φ.norm_map]; exact hMκ z
  have e1 := X.comp_common' σ θ Φ hΦ M hM q p hq hq' hp hp'
  have e2 : t • X.comp σ M u = X.comp σ M (p+t • u-q)+X.comp σ M (q-p) := by
    rw [← X.comp_add,← X.comp_smul]; congr 1; abel
  have e3 : t • X.comp θ M v = -X.comp θ M (q-(p+t • v))+X.comp θ M (q-p) := by
    have : X.comp θ M (q-p) = X.comp θ M (q-(p+t • v))+t • X.comp θ M v := by
      rw [← X.comp_smul,← X.comp_add]; congr 1; abel
    rw [this]; abel
  have e4 : t • (X.comp σ M u-X.comp θ M v) = X.comp σ M (p+t • u-q)+X.comp θ M (q-(p+t • v)) := by
    rw [smul_sub,e2,e3,e1]; abel
  have h1 := X.comp_norm_le' σ M κ hκ hMκ (p+t • u-q)
  have h2 := X.comp_norm_le' θ M κ hκ hMκ' (q-(p+t • v))
  have h3 := (X.lin σ).le_opNorm (p+t • u-q)
  have h4 := (X.lin θ).le_opNorm (q-(p+t • v))
  have h5 : ‖X.lin σ (p+t • u-q)‖+‖X.lin θ (q-(p+t • v))‖ ≤ B*(C₀*(t*‖u-v‖)) := by
    have e5 : p+t • u-(p+t • v) = t • (u-v) := by rw [smul_sub]; abel
    rw [e5,norm_smul,Real.norm_of_nonneg ht.le] at hb
    have h6 := norm_nonneg (p+t • u-q)
    have h7 := norm_nonneg (q-(p+t • v))
    calc _ ≤ B*(‖p+t • u-q‖+‖q-(p+t • v)‖) := by
          have a1 : ‖X.lin σ‖*‖p+t • u-q‖ ≤ B*‖p+t • u-q‖ := mul_le_mul_of_nonneg_right
            (by simp only [B]; linarith [norm_nonneg (X.lin θ)]) h6
          have a2 : ‖X.lin θ‖*‖q-(p+t • v)‖ ≤ B*‖q-(p+t • v)‖ := mul_le_mul_of_nonneg_right
            (by simp only [B]; linarith [norm_nonneg (X.lin σ)]) h7
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hB.le
  have h6 : t*‖X.comp σ M u-X.comp θ M v‖ ≤ t*(B*C₀*κ*‖u-v‖) := by
    rw [← Real.norm_of_nonneg ht.le,← norm_smul,e4,Real.norm_of_nonneg ht.le]
    calc _ ≤ κ*(‖X.lin σ (p+t • u-q)‖+‖X.lin θ (q-(p+t • v))‖) :=
          (norm_add_le _ _).trans (by linarith)
      _ ≤ κ*(B*(C₀*(t*‖u-v‖))) := mul_le_mul_of_nonneg_left h5 hκ
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 ht

namespace SkeletonState
variable {st : SkeletonState X N}

/-- One-sided derivatives of the new maps at a common point satisfy the secant
model. -/
theorem deriv_pair (V : X.K.faces → PL.𝔼 n → PL.𝔼 N) {σ θ : X.K.faces} {x p : PL.𝔼 X.m}
    {η c ε δ : ℝ} (hη : 0 ≤ η) (hε : 0 < ε)
    (hdσ : DifferentiableAt ℝ (V σ) (X.chart σ p)) (hdθ : DifferentiableAt ℝ (V θ) (X.chart θ p))
    (hcompat : ∀ q, q ∈ simplex σ.val → q ∈ simplex θ.val → X.chart σ q ∈ st.extDom σ →
      X.chart θ q ∈ st.extDom θ → V σ (X.chart σ q) = V θ (X.chart θ q))
    (hOσ : IsOpen (st.extDom σ)) (hOθ : IsOpen (st.extDom θ))
    (hpDσ : X.chart σ p ∈ st.extDom σ) (hpDθ : X.chart θ p ∈ st.extDom θ)
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (hpσ : p ∈ simplex σ.val) (hpθ : p ∈ simplex θ.val) (hpx : ‖p-x‖ < δ)
    (hm : ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val, ‖y-x‖ < δ → ‖z-x‖ < δ →
      ∃ W, ‖V σ (X.chart σ y)-V θ (X.chart θ z)-W‖ ≤ ε*‖y-z‖ ∧ c*‖y-z‖ ≤ ‖W‖ ∧
        st.PairBound σ θ x η (y-x) (z-x) W)
    {u v : PL.𝔼 X.m} (hu : u ∈ tangentSector σ.val p) (hv : v ∈ tangentSector θ.val p) :
    ∃ W, ‖fderiv ℝ (V σ) (X.chart σ p) (X.lin σ u)-fderiv ℝ (V θ) (X.chart θ p) (X.lin θ v)-W‖ ≤
      2*ε*‖u-v‖ ∧ c*‖u-v‖ ≤ ‖W‖ ∧ st.PairBound σ θ x η u v W := by
  set w := fderiv ℝ (V σ) (X.chart σ p) (X.lin σ u)-fderiv ℝ (V θ) (X.chart θ p) (X.lin θ v) with hw
  let g : ℝ → PL.𝔼 N := fun t => V σ (X.chart σ (p+t • u))-V θ (X.chart θ (p+t • v))
  have hside (ω : X.K.faces) (hd : DifferentiableAt ℝ (V ω) (X.chart ω p)) (a : PL.𝔼 X.m) :
      HasDerivAt (fun t : ℝ => V ω (X.chart ω (p+t • a)))
        (fderiv ℝ (V ω) (X.chart ω p) (X.lin ω a)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => X.chart ω p+t • X.lin ω a) (X.lin ω a) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (X.lin ω a)).const_add (X.chart ω p)
    have h2 : (fun t : ℝ => V ω (X.chart ω (p+t • a))) =
        V ω ∘ fun t : ℝ => X.chart ω p+t • X.lin ω a := by
      funext t; simp only [Function.comp_apply,X.chart_add,map_smul]
    rw [h2]
    have h3 : HasFDerivAt (V ω) (fderiv ℝ (V ω) (X.chart ω p)) (X.chart ω p+(0:ℝ) • X.lin ω a) := by
      rw [zero_smul,add_zero]; exact hd.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h1
  have hg : HasDerivAt g w 0 := (hside σ hdσ u).sub (hside θ hdθ v)
  have hg0 : g 0 = 0 := by
    simp only [g,zero_smul,add_zero]
    rw [hcompat p hpσ hpθ hpDσ hpDθ,sub_self]
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • g t) (𝓝[>] 0) (𝓝 w) := by
    have h1 := hg.tendsto_slope_zero_right
    simpa only [zero_add,hg0,sub_zero] using h1
  have hsec {ω : X.K.faces} {a : PL.𝔼 X.m} (ha : a ∈ tangentSector ω.val p) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), p+t • a ∈ simplex ω.val := by
    obtain ⟨ε₁,hε₁,h⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht using h t ht
  have hdom (ω : X.K.faces) (hO : IsOpen (st.extDom ω)) (hp : X.chart ω p ∈ st.extDom ω) (a) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), X.chart ω (p+t • a) ∈ st.extDom ω := by
    have hc : Continuous fun t : ℝ => X.chart ω (p+t • a) :=
      (X.chart_continuous ω).comp (continuous_const.add (continuous_id.smul continuous_const))
    have h1 : ∀ᶠ t in 𝓝 (0:ℝ), X.chart ω (p+t • a) ∈ st.extDom ω :=
      (hO.preimage hc).mem_nhds (by simpa using hp)
    exact h1.filter_mono nhdsWithin_le_nhds
  have hnear (a : PL.𝔼 X.m) : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖p+t • a-x‖ < δ := by
    have hc : Continuous fun t : ℝ => ‖p+t • a-x‖ := by fun_prop
    have h1 : ∀ᶠ t in 𝓝 (0:ℝ), ‖p+t • a-x‖ < δ :=
      (isOpen_Iio.preimage hc).mem_nhds (by simpa using hpx)
    exact h1.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := eventually_mem_nhdsWithin
  by_cases huv : u = v
  · subst huv
    have hw0 : w = 0 := by
      refine tendsto_nhds_unique hslope (tendsto_const_nhds.congr' ?_)
      filter_upwards [hsec hu,hsec hv,hdom σ hOσ hpDσ u,hdom θ hOθ hpDθ u] with t h1 h2 h3 h4
      simp only [g]
      rw [hcompat _ h1 h2 h3 h4,sub_self,smul_zero]
    refine ⟨0,by rw [hw0]; simp,by simp,?_⟩
    intro I r L hL z t
    have hcomp : X.comp σ L u = X.comp θ L u := by
      obtain ⟨t,h1,h2,ht⟩ := ((hsec hu).and ((hsec hv).and hpos)).exists
      have h3 := hL.comp_common hx hx' (p+t • u) p h1 h2 hpσ hpθ
      rw [add_sub_cancel_left,X.comp_smul,X.comp_smul] at h3
      exact smul_right_injective _ ht.ne' h3
    rw [hcomp,sub_self,map_zero,map_zero,sub_zero,inner_zero_right,abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hη (norm_nonneg _))
  · have hd : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hcl := hslope.eventually (closedBall_mem_nhds w (mul_pos hε hd))
    obtain ⟨t,h1,h2,h3,h4,h5,ht⟩ := (hcl.and ((hsec hu).and ((hsec hv).and
      ((hnear u).and ((hnear v).and hpos))))).exists
    obtain ⟨W,hW1,hW2,hW3⟩ := hm _ h2 _ h3 h4 h5
    have e5 : p+t • u-(p+t • v) = t • (u-v) := by rw [smul_sub]; abel
    rw [e5,norm_smul,Real.norm_of_nonneg ht.le] at hW1 hW2
    refine ⟨t⁻¹ • W,?_,?_,?_⟩
    · have a1 : ‖w-t⁻¹ • g t‖ ≤ ε*‖u-v‖ := by
        rw [norm_sub_rev]; exact mem_closedBall_iff_norm.mp h1
      have a2 : ‖t⁻¹ • g t-t⁻¹ • W‖ ≤ ε*‖u-v‖ := by
        rw [← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg ht.le,inv_mul_le_iff₀ ht]
        exact hW1.trans (by ring_nf; exact le_rfl)
      calc _ = ‖(w-t⁻¹ • g t)+(t⁻¹ • g t-t⁻¹ • W)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    · rw [norm_smul,norm_inv,Real.norm_of_nonneg ht.le,le_inv_mul_iff₀ ht]
      calc _ = c*(t*‖u-v‖) := by ring
        _ ≤ _ := hW2
    · intro I r L hL z s
      have key := hW3 I r L hL z (t • s)
      have e6 : X.comp σ L (p+t • u-x)-X.comp θ L (p+t • v-x) = t • (X.comp σ L u-X.comp θ L v) := by
        have e7 : p+t • u-x = t • u+(p-x) := by abel
        have e8 : p+t • v-x = t • v+(p-x) := by abel
        rw [e7,e8,X.comp_add,X.comp_add,hL.comp_common hx hx' p x hpσ hpθ hx hx',X.comp_smul,
          X.comp_smul,smul_sub]
        abel
      let D : PL.𝔼 r →ₗ[ℝ] PL.𝔼 N := (st.dext σ x).toLinearMap ∘ₗ L
      have h6 : t⁻¹ • W-D (X.comp σ L u-X.comp θ L v) =
          t⁻¹ • (W-D (X.comp σ L (p+t • u-x)-X.comp θ L (p+t • v-x))) := by
        rw [e6,map_smul,smul_sub,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
      have h7 : t⁻¹ • W-D s = t⁻¹ • (W-D (t • s)) := by
        rw [map_smul,smul_sub,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
      change |⟪D z,t⁻¹ • W-D (X.comp σ L u-X.comp θ L v)⟫| ≤
        Real.sqrt (‖z‖^2-‖D z‖^2)*(η*‖t⁻¹ • W-D s‖)
      rw [h6,h7,inner_smul_right,abs_mul,norm_smul,norm_inv,Real.norm_of_nonneg ht.le,
        abs_of_pos (inv_pos.mpr ht)]
      calc _ ≤ t⁻¹*(Real.sqrt (‖z‖^2-‖D z‖^2)*(η*‖W-D (t • s)‖)) :=
            mul_le_mul_of_nonneg_left key (inv_pos.mpr ht).le
        _ = _ := by ring

/-- Defect bounds of the old state on any contact frame. -/
theorem Frame.defect {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S) {x : PL.𝔼 X.m}
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) (h : X.chart σ x ∈ st.extAdm σ)
    {I : Finset (Fin st.numMarks)} {r : ℕ} {L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m}
    (hL : st.Frame σ θ x I L) (z : PL.𝔼 r) :
    ‖z‖^2-‖st.dext σ x (L z)‖^2 ≤ st.η₀^2*‖z‖^2 ∧ (z ≠ 0 → ‖st.dext σ x (L z)‖ < ‖z‖) := by
  obtain ⟨I',r',L',_,_,_,hF,hI',_,_,h1,h2,_⟩ := st.exists_frame hσ hθ hx hx' h
  have hz : L z ∈ LinearMap.range L' := by
    have h3 : L z ∈ LinearMap.range L := ⟨z,rfl⟩
    rw [hL.range] at h3
    rw [hF.range]
    refine Submodule.span_mono ?_ h3
    rintro v ⟨i,hi,rfl⟩
    exact ⟨i,hI' i (hL.act i hi).1 (hL.act i hi).2.2.1,rfl⟩
  obtain ⟨z',hz'⟩ := hz
  have hn : ‖z'‖ = ‖z‖ := by rw [← hF.iso₁,← hL.iso₁,hz']
  constructor
  · have := h1 z'; rwa [hz',hn] at this
  · intro h0
    have := h2 z' (by rintro rfl; rw [norm_zero] at hn; exact h0 (norm_eq_zero.mp hn.symm))
    rwa [hz',hn] at this

variable {V : ℕ → PL.𝔼 n → PL.𝔼 N} {σ : X.K.faces} {G : Set (PL.𝔼 n)}

theorem FaceSeq.deriv_lt (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S) (m : ℕ)
    (y : PL.𝔼 n) (hy : y ∈ st.extDom σ) : ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ v, ‖fderiv ℝ (V m) y v‖ ≤ c*‖v‖ := by
  obtain ⟨c,hc,hc1,hs⟩ := A.short m
  have h1 : ‖fderiv ℝ (V m) y‖ ≤ (⟨c,hc⟩ : NNReal) :=
    norm_fderiv_le_of_lipschitzOn ℝ ((st.extDom_open σ hσ).mem_nhds hy)
      (LipschitzOnWith.of_dist_le_mul hs)
  exact ⟨c,hc,hc1,fun v => ((fderiv ℝ (V m) y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))⟩

/-- Contact frames at admissible points of the new maps converge to contact
frames at an old admissible point. -/
theorem FaceSeq.frame_limit (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (I : Finset (Fin st.numMarks))
    (y : ℕ → PL.𝔼 n) (hy : ∀ j, y j ∈ st.adm σ (V (k j)))
    (hact : ∀ j, ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (V (k j)) (st.marks i) (y j) = 0)
    (r : ℕ) (L : ℕ → PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n)
    (hL : ∀ j, LinearMap.range (L j).toLinearMap = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y j}) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y₀ ∈ st.extAdm σ, ∃ L₀ : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n,
      Tendsto (fun j => y (φ j)) atTop (𝓝 y₀) ∧
      Tendsto (fun j => V (k (φ j)) (y (φ j))) atTop (𝓝 (st.extMap σ y₀)) ∧
      Tendsto (fun j => (L (φ j)).toContinuousLinearMap) atTop (𝓝 L₀.toContinuousLinearMap) ∧
      (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
        contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0) ∧
      LinearMap.range L₀.toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y₀} := by
  classical
  obtain ⟨φ₁,hφ₁,y₀,hy₀,hlim⟩ := A.adm_limit hσ k hk y hy
  obtain ⟨_,hV,hact₀⟩ := A.limit_adm hσ (k ∘ φ₁) (hk.comp hφ₁.tendsto_atTop) (y ∘ φ₁)
    (fun j => hy _) y₀ hlim
  obtain ⟨φ₂,hφ₂,L₀,hL₀⟩ := isometry_subseq fun j => L (φ₁ j)
  have hφ₂' := hφ₂.tendsto_atTop
  have hI₀ : ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0 := by
    obtain ⟨j,hj⟩ := hact₀.exists
    exact fun i hi => ⟨(hact (φ₁ j) i hi).1,hj i (hact (φ₁ j) i hi).1 (hact (φ₁ j) i hi).2⟩
  have hset (z : PL.𝔼 n) : {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-z} =
      range fun i : I => X.chart σ (st.marks i.val).p-z := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
  obtain ⟨ell,hell⟩ := st.active_mass_functional σ hσ y₀ hy₀
  refine ⟨φ₁ ∘ φ₂,hφ₁.comp hφ₂,y₀,hy₀,L₀,hlim.comp hφ₂',hV.comp hφ₂',hL₀,hI₀,?_⟩
  rw [hset]
  exact frame_range_limit (fun i : I => X.chart σ (st.marks i.val).p) (fun j => y (φ₁ (φ₂ j))) y₀
    (hlim.comp hφ₂') ell (fun i => hell i.val (hI₀ i.val i.property).1 (hI₀ i.val i.property).2)
    (fun j => L (φ₁ (φ₂ j))) L₀ hL₀ (fun j => by rw [hL,hset])

/-- The derivatives converge on convergent contact directions. -/
theorem ContactLim.tendsto {axis : Option (Finset (PL.𝔼 X.m))}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N} (C : st.ContactLim axis V) {G : Set (PL.𝔼 n)}
    {σ : X.K.faces} (hσ : σ.val ∉ st.S) (A : st.FaceSeq σ (fun m => V m σ) G) {x : PL.𝔼 X.m}
    (hx : x ∈ simplex σ.val) (ha : X.chart σ x ∈ st.extAdm σ) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (p : ℕ → PL.𝔼 X.m) (hp : ∀ j, p j ∈ simplex σ.val)
    (hpl : Tendsto p atTop (𝓝 x))
    (hreg : ∀ j, X.chart σ (p j) ∈ regularExterior X axis σ (st.extDom σ))
    (I : Finset (Fin st.numMarks)) (hI : ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ x) = 0)
    (w : ℕ → PL.𝔼 n) (w₀ : PL.𝔼 n) (hw₀ : w₀ ∈ Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-X.chart σ x})
    (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun j => fderiv ℝ (V (k j) σ) (X.chart σ (p j)) (w j)) atTop
      (𝓝 (fderiv ℝ (st.extMap σ) (X.chart σ x) w₀)) := by
  have h1 : Tendsto (fun j => fderiv ℝ (V (k j) σ) (X.chart σ (p j)) w₀) atTop
      (𝓝 (fderiv ℝ (st.extMap σ) (X.chart σ x) w₀)) := by
    refine Submodule.span_induction (p := fun w₀ _ =>
      Tendsto (fun j => fderiv ℝ (V (k j) σ) (X.chart σ (p j)) w₀) atTop
        (𝓝 (fderiv ℝ (st.extMap σ) (X.chart σ x) w₀))) ?_ ?_ ?_ ?_ hw₀
    · rintro v ⟨i,hi,rfl⟩
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨δ,hδ,hm⟩ := C σ hσ x hx ha i (hI i hi).1 (hI i hi).2 (ε/2) (half_pos hε)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hpl).eventually_lt_const hδ
      obtain ⟨M,hM⟩ := eventually_atTop.mp ((hk.eventually hm).and h2)
      refine ⟨M,fun j hj => ?_⟩
      obtain ⟨h3,h4⟩ := hM j hj.le
      have h5 := h3 (p j) (hp j) h4 (hreg j)
      rw [X.lin_sub] at h5
      rw [dist_eq_norm]
      exact h5.trans_lt (half_lt_self hε)
    · simp
    · intro a b _ _ h2 h3
      simpa only [map_add] using h2.add h3
    · intro a b _ h2
      simpa only [map_smul] using h2.const_smul a
  have h2 : Tendsto (fun j => fderiv ℝ (V (k j) σ) (X.chart σ (p j)) (w j-w₀)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hw)
    obtain ⟨c,hc0,hc1,hc⟩ := A.deriv_lt hσ (k j) _ (regularExterior_sub axis σ _ (hreg j))
    exact (hc _).trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun j => ?_
  rw [map_sub,sub_add_cancel]

end SkeletonState
end PL

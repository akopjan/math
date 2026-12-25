module

public import TransverseFrames
public import VertexBlend

@[expose] public section

/-! Orthogonalization: near a compact part of `τ` the maps of all cofaces are
replaced by the map of `τ` plus a smooth transverse part orthogonal to its
longitudinal derivative. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

namespace SkeletonState
variable (st : SkeletonState X N)

/-- `y` and `z` are joined through a common point of the two faces. -/
def Link (τ : X.K.faces) (K d : ℝ) (σ θ : X.K.faces) (y z : PL.𝔼 n) : Prop :=
  ∃ p q : PL.𝔼 n, ‖y-p‖+‖q-z‖ ≤ K*d ∧ X.foot τ σ p = X.foot τ θ q ∧
    ‖X.perp τ σ p‖ = ‖X.perp τ θ q‖ ∧
    (∀ T ∈ X.coherent N τ, T σ (X.perp τ σ p) = T θ (X.perp τ θ q)) ∧
    (p ∈ st.extDom σ → q ∈ st.extDom θ → st.extMap σ p = st.extMap θ q)

variable {st}

theorem link_self (y z : PL.𝔼 n) : st.Link τ 1 ‖y-z‖ σ σ y z :=
  ⟨z,z,by rw [sub_self,norm_zero,add_zero,one_mul],rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Link.symm {K d : ℝ} {y z : PL.𝔼 n} (h : st.Link τ K d σ θ y z) : st.Link τ K d θ σ z y := by
  obtain ⟨p,q,h1,h2,h3,h4,h5⟩ := h
  refine ⟨q,p,?_,h2.symm,h3.symm,fun T hT => (h4 T hT).symm,fun a b => (h5 b a).symm⟩
  rw [norm_sub_rev z q,norm_sub_rev p y]; linarith

theorem link_faces (hτ : τ.val ∉ st.S) (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) :
    ∃ K > 0, ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val,
      st.Link τ K ‖y-z‖ σ θ (X.chart σ y) (X.chart θ z) := by
  obtain ⟨C,hC,h⟩ := exists_tube_lip (X := X) h1 h2
  refine ⟨C,hC,fun y hy z hz => ?_⟩
  obtain ⟨-,-,p,hp,hp',-,h3⟩ := h y hy z hz
  exact ⟨X.chart σ p,X.chart θ p,h3,foot_common h1 h2 hp hp',perp_norm_common h1 h2 hp hp',
    fun T hT => hT σ θ h1 h2 p hp hp',fun a b => st.extMap_compat σ θ (st.coface_not_mem hτ h1)
      (st.coface_not_mem hτ h2) p hp hp' a b⟩

theorem foot_lip (y z : PL.𝔼 n) : ‖X.foot τ σ y-X.foot τ σ z‖ ≤ ‖y-z‖ := by
  rw [foot_sub]; exact footLin_le _

theorem perp_lip (y z : PL.𝔼 n) : ‖X.perp τ σ y-X.perp τ σ z‖ ≤ ‖y-z‖ := by
  rw [perp_sub]; exact perpLin_le _

theorem Link.foot {K d : ℝ} {y z : PL.𝔼 n} (h : st.Link τ K d σ θ y z) :
    ‖X.foot τ σ y-X.foot τ θ z‖ ≤ K*d := by
  obtain ⟨p,q,h1,h2,-⟩ := h
  have e : X.foot τ σ y-X.foot τ θ z = (X.foot τ σ y-X.foot τ σ p)+(X.foot τ θ q-X.foot τ θ z) := by
    rw [h2]; abel
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add (foot_lip _ _) (foot_lip _ _)).trans h1)

theorem Link.radius {K d : ℝ} {y z : PL.𝔼 n} (h : st.Link τ K d σ θ y z) :
    ‖X.perp τ σ y‖-‖X.perp τ θ z‖ ≤ K*d := by
  obtain ⟨p,q,h1,-,h3,-⟩ := h
  have e1 := (norm_sub_norm_le (X.perp τ σ y) (X.perp τ σ p)).trans (perp_lip y p)
  have e2 := (norm_sub_norm_le (X.perp τ θ q) (X.perp τ θ z)).trans (perp_lip q z)
  linarith

theorem strict_near {σ : X.K.faces} (hσ : σ.val ∉ st.S) {y₀ : PL.𝔼 n} (hy₀ : y₀ ∈ st.extDom σ) {e : ℝ}
    (he : 0 < e) : ∃ δ > 0, ∀ y z, dist y y₀ < δ → dist z y₀ < δ → y ∈ st.extDom σ ∧
      ‖st.extMap σ y-st.extMap σ z-fderiv ℝ (st.extMap σ) y₀ (y-z)‖ ≤ e*‖y-z‖ := by
  have h1 : HasStrictFDerivAt (st.extMap σ) (fderiv ℝ (st.extMap σ) y₀) y₀ :=
    ((show ContDiffOn ℝ 2 (st.extMap σ) (st.extDom σ) from st.extMap_smooth σ hσ).contDiffAt
      ((st.extDom_open σ hσ).mem_nhds hy₀)).hasStrictFDerivAt (extMap_diff hσ hy₀).hasFDerivAt
        (by norm_num)
  have h0 := h1.isLittleO.def he
  obtain ⟨δ,hδ,h2⟩ := Metric.eventually_nhds_iff.mp h0
  obtain ⟨δ',hδ',h3⟩ := Metric.isOpen_iff.mp (st.extDom_open σ hσ) y₀ hy₀
  refine ⟨min δ δ',lt_min hδ hδ',fun y z hy hz => ⟨h3 (hy.trans_le (min_le_right _ _)),?_⟩⟩
  have h4 : dist (y,z) (y₀,y₀) < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hy.trans_le (min_le_left _ _),hz.trans_le (min_le_left _ _)⟩
  have h5 := h2 h4
  exact h5

/-- New minus old map in the tube. -/
def rest (st : SkeletonState X N) (τ : X.K.faces) (T : PL.𝔼 n → X.Fam N) (σ : X.K.faces)
    (y : PL.𝔼 n) : PL.𝔼 N :=
  st.extMap τ (X.foot τ σ y)+T (X.foot τ σ y) σ (X.perp τ σ y)-st.extMap σ y

theorem rest_le (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) (h : τ.val ⊆ σ.val) {T : PL.𝔼 n → X.Fam N}
    {M : ℝ} (hT : ∀ s σ, ‖T s σ‖ ≤ M) {y : PL.𝔼 n} (hy : y ∈ st.extDom σ)
    (hs : X.foot τ σ y ∈ st.extDom τ) : ‖st.rest τ T σ y‖ ≤ (1+M)*‖X.perp τ σ y‖ := by
  have hp := foot_mem_plane (X := X) h y
  obtain ⟨b1,-,b3⟩ := R _ hs hp
  have hσ := st.coface_not_mem hτ h
  have e1 : st.extMap τ (X.foot τ σ y) = st.extMap σ (X.chart σ (X.axPt τ (X.foot τ σ y))) := by
    have := st.extMap_compat τ σ hτ hσ _ b1 (simplex_mono h b1) (by rw [chart_axPt hp]; exact hs) (b3 σ h)
    rwa [chart_axPt hp] at this
  obtain ⟨c,c0,c1,hc⟩ := st.extMap_strict_short σ hσ
  have h1 := hc _ (b3 σ h) y hy
  rw [dist_eq_norm,dist_eq_norm] at h1
  have e2 : X.chart σ (X.axPt τ (X.foot τ σ y))-y = -X.perp τ σ y := by
    have := tube_point (X := X) h y
    apply eq_neg_of_add_eq_zero_left
    rw [sub_add_eq_add_sub,this,sub_self]
  rw [e2,norm_neg] at h1
  have e3 : st.rest τ T σ y = (st.extMap σ (X.chart σ (X.axPt τ (X.foot τ σ y)))-st.extMap σ y)+
      T (X.foot τ σ y) σ (X.perp τ σ y) := by unfold rest; rw [e1]; abel
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  have h2 := ((T (X.foot τ σ y) σ).le_opNorm (X.perp τ σ y)).trans
    (mul_le_mul_of_nonneg_right (hT _ _) (norm_nonneg _))
  have h3 : c*‖X.perp τ σ y‖ ≤ 1*‖X.perp τ σ y‖ := mul_le_mul_of_nonneg_right c1.le (norm_nonneg _)
  rw [add_mul]; linarith

theorem turn_trD (h : τ.val ⊆ σ.val) {s₀ : PL.𝔼 n} (hp : s₀ ∈ X.axPlane τ) (ν : ℝ) (y : PL.𝔼 n) :
    st.turn τ σ (X.axPt τ s₀) ν (X.perp τ σ y) =
      (ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ)) (X.perp τ σ y)-st.trD τ s₀ σ (X.perp τ σ y) := by
  rw [trD_apply h,turn_apply,chart_axPt hp]; rfl

/-- First-order comparison of the differences with the linear model. -/
theorem rest_pair (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val)
    {s₀ : PL.𝔼 n} (hs₀ : s₀ ∈ st.extDom τ) (hp : s₀ ∈ X.axPlane τ) {ν : ℝ} {T : ℕ → PL.𝔼 n → X.Fam N}
    (hTc : ∀ m s, T m s ∈ X.coherent N τ) {Λ L : ℕ → ℝ} (hΛ0 : ∀ m, 0 ≤ Λ m)
    (hΛ : ∀ m s s', ‖T m s-T m s'‖ ≤ Λ m*‖s-s'‖) (hL : Tendsto (fun m => Λ m*L m) atTop (𝓝 0))
    (hT : ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop, ∀ s, dist s s₀ < δ →
        ∀ σ : X.K.faces, ‖T m s σ-ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ)‖ ≤ ε)
    {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ y z d, dist y (X.chart σ (X.axPt τ s₀)) < δ →
      dist z (X.chart θ (X.axPt τ s₀)) < δ → 0 ≤ d → d < δ → st.Link τ K d σ θ y z →
      ‖X.perp τ σ y‖ ≤ L m →
      ‖(st.rest τ (T m) σ y-st.turn τ σ (X.axPt τ s₀) ν (X.perp τ σ y))-
        (st.rest τ (T m) θ z-st.turn τ θ (X.axPt τ s₀) ν (X.perp τ θ z))‖ ≤ ε*d := by
  have hσ := st.coface_not_mem hτ h1
  have hθ := st.coface_not_mem hτ h2
  obtain ⟨b1,-,b3⟩ := R s₀ hs₀ hp
  have hchart : X.chart τ (X.axPt τ s₀) = s₀ := chart_axPt hp
  let e := ε/(4*K)
  have he : 0 < e := by positivity
  obtain ⟨δ₀,hδ₀,k0⟩ := strict_near hτ hs₀ he
  obtain ⟨δ₁,hδ₁,k1⟩ := strict_near hσ (b3 σ h1) he
  obtain ⟨δ₂,hδ₂,k2⟩ := strict_near hθ (b3 θ h2) he
  obtain ⟨δ₃,hδ₃,k3⟩ := hT e he
  let δ' := min (min δ₀ δ₁) (min δ₂ δ₃)
  have hδ' : 0 < δ' := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ hδ₃)
  have d0 : δ' ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have d1 : δ' ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have d2 : δ' ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ' ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  let δ := δ'/(1+K)
  have hδe : δ*(1+K) = δ' := by simp only [δ]; field_simp
  have hδ : 0 < δ := by positivity
  have hδδ : δ ≤ δ' := by rw [← hδe]; nlinarith
  refine ⟨δ,hδ,?_⟩
  filter_upwards [k3,hL.eventually (gt_mem_nhds he)] with m hm hmL y z d hy hz hd0 hd hlink hr
  have hfoot := hlink.foot
  obtain ⟨p,q,c1,c2,c3,c4,c5⟩ := hlink
  have hKd : K*d < K*δ := mul_lt_mul_of_pos_left hd hK
  have hp' : dist p (X.chart σ (X.axPt τ s₀)) < δ' := by
    have := dist_triangle p y (X.chart σ (X.axPt τ s₀))
    rw [dist_comm p y,dist_eq_norm y p] at this
    rw [← hδe]; linarith [norm_nonneg (q-z)]
  have hq' : dist q (X.chart θ (X.axPt τ s₀)) < δ' := by
    have := dist_triangle q z (X.chart θ (X.axPt τ s₀))
    rw [dist_eq_norm q z] at this
    rw [← hδe]; linarith [norm_nonneg (y-p)]
  have hy' := hy.trans_le hδδ
  have hz' := hz.trans_le hδδ
  have hfd (α : X.K.faces) (ho : τ.val ⊆ α.val) (w) (hw : dist w (X.chart α (X.axPt τ s₀)) < δ') :
      dist (X.foot τ α w) s₀ < δ' := by
    have h3 : X.foot τ α (X.chart α (X.axPt τ s₀)) = s₀ := by rw [foot_axis ho b1,hchart]
    rw [← h3,dist_eq_norm]
    refine (foot_lip _ _).trans_lt ?_
    rwa [← dist_eq_norm]
  have hs := hfd σ h1 y hy'
  have hs' := hfd θ h2 z hz'
  obtain ⟨-,t0⟩ := k0 _ _ (hs.trans_le d0) (hs'.trans_le d0)
  obtain ⟨-,t1⟩ := k1 y p (hy'.trans_le d1) (hp'.trans_le d1)
  obtain ⟨hpd,-⟩ := k1 p p (hp'.trans_le d1) (hp'.trans_le d1)
  obtain ⟨hqd,t2⟩ := k2 q z (hq'.trans_le d2) (hz'.trans_le d2)
  have c5' := c5 hpd hqd
  have hcoh := trD_coherent R hτ (s := s₀) (by rw [hchart]; exact hs₀)
  let E : X.Fam N := fun α => T m (X.foot τ θ z) α-ν • (st.axQ τ s₀).comp (st.trD τ s₀ α)
  have hE : E ∈ X.coherent N τ := by
    refine Submodule.sub_mem _ (hTc m _) (Submodule.smul_mem _ ν (coherent_comp hcoh (st.axQ τ s₀)))
  have hEn (α) : ‖E α‖ ≤ e := hm _ (hs'.trans_le d3) α
  have hspl (α : X.K.faces) (ho : τ.val ⊆ α.val) (w w' : PL.𝔼 n) :
      fderiv ℝ (st.extMap α) (X.chart α (X.axPt τ s₀)) (w-w') =
        fderiv ℝ (st.extMap τ) s₀ (X.foot τ α w-X.foot τ α w')+
          (st.trD τ s₀ α (X.perp τ α w)-st.trD τ s₀ α (X.perp τ α w')) := by
    have h3 := st.deriv_split hτ ho b1 (by rw [hchart]; exact hs₀) (b3 α ho) (w-w')
    rw [hchart] at h3
    rw [h3,foot_sub,← map_sub,perp_sub,trD_apply ho]
    change _ = _+fderiv ℝ _ _ (X.perpLin τ α (X.perpLin τ α _))
    rw [perpLin_perpLin]
  rw [hspl σ h1] at t1
  rw [hspl θ h2] at t2
  have g1 := c4 _ hcoh
  have g2 := c4 _ hE
  have key : (st.rest τ (T m) σ y-st.turn τ σ (X.axPt τ s₀) ν (X.perp τ σ y))-
        (st.rest τ (T m) θ z-st.turn τ θ (X.axPt τ s₀) ν (X.perp τ θ z)) =
      (st.extMap τ (X.foot τ σ y)-st.extMap τ (X.foot τ θ z)-
        fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ θ z))-
      (st.extMap σ y-st.extMap σ p-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ σ p)+
          (st.trD τ s₀ σ (X.perp τ σ y)-st.trD τ s₀ σ (X.perp τ σ p))))-
      (st.extMap θ q-st.extMap θ z-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ θ q-X.foot τ θ z)+
          (st.trD τ s₀ θ (X.perp τ θ q)-st.trD τ s₀ θ (X.perp τ θ z))))+
      (T m (X.foot τ σ y)-T m (X.foot τ θ z)) σ (X.perp τ σ y)+
      E σ (X.perp τ σ y-X.perp τ σ p)+E θ (X.perp τ θ q-X.perp τ θ z) := by
    rw [turn_trD h1 hp,turn_trD h2 hp]
    have f1 : E σ (X.perp τ σ y-X.perp τ σ p) = E σ (X.perp τ σ y)-E σ (X.perp τ σ p) := map_sub _ _ _
    have f2 : E θ (X.perp τ θ q-X.perp τ θ z) = E θ (X.perp τ θ q)-E θ (X.perp τ θ z) := map_sub _ _ _
    have f3 : E σ (X.perp τ σ y) = T m (X.foot τ θ z) σ (X.perp τ σ y)-
      (ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ)) (X.perp τ σ y) := rfl
    have f4 : E θ (X.perp τ θ z) = T m (X.foot τ θ z) θ (X.perp τ θ z)-
      (ν • (st.axQ τ s₀).comp (st.trD τ s₀ θ)) (X.perp τ θ z) := rfl
    have f5 : (T m (X.foot τ σ y)-T m (X.foot τ θ z)) σ (X.perp τ σ y) =
      T m (X.foot τ σ y) σ (X.perp τ σ y)-T m (X.foot τ θ z) σ (X.perp τ σ y) := rfl
    rw [f1,f2,f5,f3,f4,g2,g1,c2,c5',map_sub (fderiv ℝ (st.extMap τ) s₀),
      map_sub (fderiv ℝ (st.extMap τ) s₀),map_sub (fderiv ℝ (st.extMap τ) s₀)]
    unfold rest
    abel
  rw [key]
  have u1 : ‖(T m (X.foot τ σ y)-T m (X.foot τ θ z)) σ (X.perp τ σ y)‖ ≤ e*(K*d) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h3 := (norm_le_pi_norm (T m (X.foot τ σ y)-T m (X.foot τ θ z)) σ).trans (hΛ m _ _)
    have hLm : 0 ≤ L m := (norm_nonneg _).trans hr
    calc _ ≤ (Λ m*‖X.foot τ σ y-X.foot τ θ z‖)*L m := mul_le_mul h3 hr (norm_nonneg _)
          (mul_nonneg (hΛ0 m) (norm_nonneg _))
      _ = Λ m*L m*‖X.foot τ σ y-X.foot τ θ z‖ := by ring
      _ ≤ e*(K*d) := mul_le_mul hmL.le hfoot (norm_nonneg _) he.le
  have u2 : ‖E σ (X.perp τ σ y-X.perp τ σ p)‖ ≤ e*‖y-p‖ := ((E σ).le_opNorm _).trans
    (mul_le_mul (hEn σ) (perp_lip _ _) (norm_nonneg _) he.le)
  have u3 : ‖E θ (X.perp τ θ q-X.perp τ θ z)‖ ≤ e*‖q-z‖ := ((E θ).le_opNorm _).trans
    (mul_le_mul (hEn θ) (perp_lip _ _) (norm_nonneg _) he.le)
  have u0 := t0.trans (mul_le_mul_of_nonneg_left hfoot he.le)
  have v1 := mul_le_mul_of_nonneg_left c1 he.le
  have v2 : ε*d = 4*(e*(K*d)) := by simp only [e]; field_simp
  rw [v2]
  refine (norm_add_le _ _).trans ?_
  have w1 := norm_add_le ((st.extMap τ (X.foot τ σ y)-st.extMap τ (X.foot τ θ z)-
        fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ θ z))-
      (st.extMap σ y-st.extMap σ p-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ σ p)+
          (st.trD τ s₀ σ (X.perp τ σ y)-st.trD τ s₀ σ (X.perp τ σ p))))-
      (st.extMap θ q-st.extMap θ z-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ θ q-X.foot τ θ z)+
          (st.trD τ s₀ θ (X.perp τ θ q)-st.trD τ s₀ θ (X.perp τ θ z))))+
      (T m (X.foot τ σ y)-T m (X.foot τ θ z)) σ (X.perp τ σ y)) (E σ (X.perp τ σ y-X.perp τ σ p))
  have w2 := norm_add_le ((st.extMap τ (X.foot τ σ y)-st.extMap τ (X.foot τ θ z)-
        fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ θ z))-
      (st.extMap σ y-st.extMap σ p-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ σ p)+
          (st.trD τ s₀ σ (X.perp τ σ y)-st.trD τ s₀ σ (X.perp τ σ p))))-
      (st.extMap θ q-st.extMap θ z-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ θ q-X.foot τ θ z)+
          (st.trD τ s₀ θ (X.perp τ θ q)-st.trD τ s₀ θ (X.perp τ θ z)))))
      ((T m (X.foot τ σ y)-T m (X.foot τ θ z)) σ (X.perp τ σ y))
  have w3 := norm_sub_le ((st.extMap τ (X.foot τ σ y)-st.extMap τ (X.foot τ θ z)-
        fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ θ z))-
      (st.extMap σ y-st.extMap σ p-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ σ p)+
          (st.trD τ s₀ σ (X.perp τ σ y)-st.trD τ s₀ σ (X.perp τ σ p)))))
      (st.extMap θ q-st.extMap θ z-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ θ q-X.foot τ θ z)+
          (st.trD τ s₀ θ (X.perp τ θ q)-st.trD τ s₀ θ (X.perp τ θ z))))
  have w4 := norm_sub_le (st.extMap τ (X.foot τ σ y)-st.extMap τ (X.foot τ θ z)-
        fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ θ z))
      (st.extMap σ y-st.extMap σ p-(fderiv ℝ (st.extMap τ) s₀ (X.foot τ σ y-X.foot τ σ p)+
          (st.trD τ s₀ σ (X.perp τ σ y)-st.trD τ s₀ σ (X.perp τ σ p))))
  rw [mul_add] at v1
  nlinarith

end SkeletonState
end PL

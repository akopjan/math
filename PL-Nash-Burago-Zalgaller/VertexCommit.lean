module

public import VertexMove

@[expose] public section

/-! The skeleton state after the modification near an unprocessed vertex. The
vertex is the temporary axis of the new state. -/

noncomputable section
open Set Metric Topology Geometry Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- A one-sided lower bound passes to the derivatives. -/
theorem deriv_lower {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ → F} {a' b' : F}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (h0 : a 0 = b 0) {m : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), m*t ≤ ‖a t-b t‖) : m ≤ ‖a'-b'‖ := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp (ha.sub hb)).mono_left
    (nhdsWithin_mono 0 (fun t ht => mem_compl_singleton_iff.mpr (mem_Ioi.mp ht).ne'))
  refine ge_of_tendsto h1.norm ?_
  filter_upwards [h,self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0:ℝ) < t := ht0
  rw [slope_def_module,sub_zero,Pi.sub_apply,Pi.sub_apply,h0,sub_self,sub_zero,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht0'),← div_eq_inv_mul,le_div_iff₀ ht0']
  exact ht

theorem fderiv_injective_of_lower {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x : E} {m : ℝ} (hm : 0 < m)
    (hg : DifferentiableAt ℝ g x) (h : ∀ᶠ y in 𝓝 x, m*‖y-x‖ ≤ ‖g y-g x‖) :
    Function.Injective (fderiv ℝ g x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hline : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  have h1 : HasDerivAt (fun t : ℝ => g (x+t • u)) (fderiv ℝ g x u) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 := deriv_lower (m := m*‖u‖) h1 (hasDerivAt_const (0:ℝ) (g x)) (by simp) (by
    have hc : Tendsto (fun t : ℝ => x+t • u) (𝓝[>] 0) (𝓝 x) := by
      have := hline.continuousAt.tendsto
      simp only [zero_smul,add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually h,self_mem_nhdsWithin] with t ht ht0
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (show (0:ℝ) < t from ht0)] at ht
    linarith)
  rw [hu,sub_zero,norm_zero] at h2
  have h3 : ‖u‖ ≤ 0 := by
    by_contra hn
    push_neg at hn
    linarith [mul_pos hm hn]
  exact norm_eq_zero.mp (le_antisymm h3 (norm_nonneg _))

theorem regularExterior_off {v : PL.𝔼 X.m} (σ : X.K.faces) (h : ¬({v} : Finset (PL.𝔼 X.m)) ⊂ σ.val)
    (O : Set (PL.𝔼 n)) : regularExterior X (some {v}) σ O = O := by
  classical
  unfold regularExterior
  simp only [if_neg h]

theorem regularExterior_star {v : PL.𝔼 X.m} (σ : X.K.faces)
    (h : ({v} : Finset (PL.𝔼 X.m)) ⊂ σ.val) (O : Set (PL.𝔼 n)) (y : PL.𝔼 n) :
    y ∈ regularExterior X (some {v}) σ O ↔ y ∈ O ∧ y ≠ X.chart σ v := by
  classical
  unfold regularExterior
  simp only [if_pos h,mem_diff,SetLike.mem_coe,Finset.coe_singleton,image_singleton,
    AffineSubspace.mem_affineSpan_singleton,ne_eq]

theorem singleton_ssubset {m : ℕ} {σ : Finset (PL.𝔼 m)} {v : PL.𝔼 m} (h : v ∈ σ) (h' : σ ≠ {v}) :
    ({v} : Finset (PL.𝔼 m)) ⊂ σ :=
  Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr h,h'.symm⟩

theorem not_singleton_ssubset {m : ℕ} {σ : Finset (PL.𝔼 m)} {v : PL.𝔼 m} (h : v ∉ σ) :
    ¬({v} : Finset (PL.𝔼 m)) ⊂ σ := fun hh => h (Finset.singleton_subset_iff.mp hh.subset)

namespace VertexMove
variable {st : SkeletonState X N} {v : PL.𝔼 X.m} {lam a tol : ℝ} (D : VertexMove st v lam a tol)

/-- The three kinds of unprocessed faces. -/
theorem face_cases (σ : X.K.faces) : v ∉ σ.val ∨ (∃ i : X.Star v, i.val = σ ∧ i.val.val = {v}) ∨
    ∃ i : X.Star v, i.val = σ ∧ i.val.val ≠ {v} := by
  by_cases h : v ∈ σ.val
  · by_cases h' : σ.val = {v}
    · exact Or.inr (Or.inl ⟨⟨σ,h⟩,rfl,h'⟩)
    · exact Or.inr (Or.inr ⟨⟨σ,h⟩,rfl,h'⟩)
  · exact Or.inl h

theorem adm_vertex (i : X.Star v) (h : i.val.val = {v}) {y : PL.𝔼 n}
    (hy : y ∈ X.chart i.val '' simplex i.val.val) : y = X.chart i.val v := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [h,simplex_singleton_iff] at hx
  rw [hx]

/-- Smoothness of the new maps away from the vertex. -/
theorem ext_contDiffAt (i : X.Star v) (h : i.val.val ≠ {v}) (y : PL.𝔼 n)
    (hy : y ∈ st.extDom i.val) (hne : y ≠ X.chart i.val v) :
    ContDiffAt ℝ 2 (D.ext i.val) y := by
  have h1 : ContDiffAt ℝ 2 (st.extMap i.val) y :=
    (st.extMap_smooth _ (D.not_mem_S i)).contDiffAt
      ((st.extDom_open _ (D.not_mem_S i)).mem_nhds hy)
  have h2 : ContDiffAt ℝ 2 (D.G i) (y-X.chart i.val v) := by
    apply D.germ.smooth i _ (sub_ne_zero.mpr hne)
    unfold SkeletonState.starMap
    refine ContDiffAt.sub ?_ contDiffAt_const
    refine ContDiffAt.comp (y-X.chart i.val v) ?_ (contDiffAt_const.add contDiffAt_id)
    simp only [id_eq,add_sub_cancel]
    exact h1
  have h3 : D.ext i.val = fun y => D.A+D.G i (y-X.chart i.val v) := funext (D.ext_star i h)
  rw [h3]
  exact contDiffAt_const.add (h2.comp y (contDiffAt_id.sub contDiffAt_const))

theorem ext_vertex_fderiv (i : X.Star v) (h : i.val.val = {v}) (y : PL.𝔼 n) :
    HasFDerivAt (D.ext i.val) (D.V.h i) y := by
  have h3 : D.ext i.val = fun y => D.A+D.V.h i (y-X.chart i.val v) := funext (D.ext_vertex i h)
  rw [h3]
  have h4 : HasFDerivAt (fun y : PL.𝔼 n => y-X.chart i.val v) (ContinuousLinearMap.id ℝ _) y :=
    (hasFDerivAt_id y).sub_const _
  simpa using ((D.V.h i).hasFDerivAt.comp y h4).const_add D.A

theorem V_h_injective (i : X.Star v) : Function.Injective (D.V.h i) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hne
  exact D.V.h_ne i hne hz

theorem ext_fderiv_injective (i : X.Star v) (h : i.val.val ≠ {v}) (y : PL.𝔼 n)
    (hy : y ∈ st.extDom i.val) (hne : y ≠ X.chart i.val v) :
    Function.Injective (fderiv ℝ (D.ext i.val) y) := by
  rcases lt_or_ge ‖y-X.chart i.val v‖ D.ρ with hr | hr
  · refine fderiv_injective_of_lower D.cl_pos
      ((D.ext_contDiffAt i h y hy hne).differentiableAt (by norm_num)) ?_
    have hU : {z : PL.𝔼 n | ‖z-X.chart i.val v‖ < D.ρ} ∈ 𝓝 y :=
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hr
    filter_upwards [hU] with z hz
    have := D.germ.single i (z-X.chart i.val v) (y-X.chart i.val v) (le_of_lt hz) hr.le
    rw [D.ext_star i h,D.ext_star i h,add_sub_add_left_eq_sub]
    rwa [sub_sub_sub_cancel_right] at this
  · rw [(D.ext_eventually_far i h y hr).fderiv_eq]
    exact st.extMap_imm _ (D.not_mem_S i) y hy

/-- The derivatives at a common point of the ball, away from the vertex, are
separated in all pairs of cofaces. -/
theorem fan_near (i j : X.Star v) (hi : i.val.val ≠ {v}) (hj : j.val.val ≠ {v}) (x : PL.𝔼 X.m)
    (hx : x ∈ simplex i.val.val) (hx' : x ∈ simplex j.val.val) (hxv : x ≠ v)
    (hr : ‖X.starCoord i x‖ < D.ρ) (hd : X.chart i.val x ∈ st.extDom i.val)
    (hd' : X.chart j.val x ∈ st.extDom j.val) (u w : PL.𝔼 X.m)
    (hu : u ∈ tangentSector i.val.val x) (hw : w ∈ tangentSector j.val.val x) :
    D.cl*‖u-w‖ ≤ ‖fderiv ℝ (D.ext i.val) (X.chart i.val x) ((X.chart i.val).linear u)-
      fderiv ℝ (D.ext j.val) (X.chart j.val x) ((X.chart j.val).linear w)‖ := by
  have hr' : ‖X.starCoord j x‖ < D.ρ := by rwa [← X.starCoord_norm i j hx hx']
  have hne (k : X.Star v) (hk : x ∈ simplex k.val.val) : X.chart k.val x ≠ X.chart k.val v :=
    fun h => X.starCoord_ne k hk hxv (sub_eq_zero.mpr h)
  have hray (k : X.Star v) (hk : k.val.val ≠ {v}) (hkx : x ∈ simplex k.val.val)
      (hkd : X.chart k.val x ∈ st.extDom k.val) (z : PL.𝔼 X.m) :
      HasDerivAt (fun t : ℝ => D.ext k.val (X.chart k.val (x+t • z)))
        (fderiv ℝ (D.ext k.val) (X.chart k.val x) ((X.chart k.val).linear z)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => X.chart k.val (x+t • z)) ((X.chart k.val).linear z) 0 := by
      have e : (fun t : ℝ => X.chart k.val (x+t • z)) =
          fun t : ℝ => X.chart k.val x+t • (X.chart k.val).linear z := by
        funext t
        rw [← sub_eq_iff_eq_add',chart_sub,add_sub_cancel_left,map_smul]
      rw [e]
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((X.chart k.val).linear z)).const_add
        (X.chart k.val x)
    exact ((D.ext_contDiffAt k hk _ hkd (hne k hkx)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hsmall (k : X.Star v) (hkr : ‖X.starCoord k x‖ < D.ρ) (z : PL.𝔼 X.m) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), ‖X.starCoord k (x+t • z)‖ < D.ρ := by
    have hc : Continuous fun t : ℝ => ‖X.starCoord k (x+t • z)‖ :=
      ((X.starCoord_continuous k).comp (continuous_const.add
        (continuous_id.smul continuous_const))).norm
    have h1 : {t : ℝ | ‖X.starCoord k (x+t • z)‖ < D.ρ} ∈ 𝓝 (0:ℝ) :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa using hkr)
    exact mem_nhdsWithin_of_mem_nhds h1
  have hsec (k : X.Star v) (z : PL.𝔼 X.m) (hz : z ∈ tangentSector k.val.val x) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), x+t • z ∈ simplex k.val.val := by
    obtain ⟨ε,hε,h⟩ := hz
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht using h t ht
  refine deriv_lower (hray i hi hx hd u) (hray j hj hx' hd' w) ?_ ?_
  · simp only [zero_smul,add_zero]
    rw [D.ext_star i hi,D.ext_star j hj]
    change D.A+D.G i (X.starCoord i x) = D.A+D.G j (X.starCoord j x)
    rw [D.coord_eq,D.coord_eq,D.germ.agree i j (x-v) (D.sector i hx) (D.sector j hx')
      (by rw [← D.coord_eq]; exact hr.le)]
  · filter_upwards [hsmall i hr u,hsmall j hr' w,hsec i u hu,hsec j w hw,self_mem_nhdsWithin]
      with t h1 h2 h3 h4 h5
    have h5' : (0:ℝ) < t := h5
    have h6 := D.germ.cross i j _ (D.sector i h3) _ (D.sector j h4)
      (by rw [← D.coord_eq]; exact h1.le) (by rw [← D.coord_eq]; exact h2.le)
    rw [← D.coord_eq,← D.coord_eq] at h6
    have e1 : x+t • u-v-(x+t • w-v) = t • (u-w) := by module
    rw [e1,norm_smul,Real.norm_eq_abs,abs_of_pos h5'] at h6
    rw [D.ext_star i hi,D.ext_star j hj,add_sub_add_left_eq_sub]
    change _ ≤ ‖D.G i (X.starCoord i (x+t • u))-D.G j (X.starCoord j (x+t • w))‖
    calc D.cl*‖u-w‖*t = D.cl*(t*‖u-w‖) := by ring
      _ ≤ _ := h6

/-- Shortness of a new exterior map. -/
theorem ext_short (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ D.extDom σ, ∀ y ∈ D.extDom σ,
      dist (D.ext σ x) (D.ext σ y) ≤ c*dist x y := by
  rcases face_cases (v := v) σ with h | ⟨i,rfl,h⟩ | ⟨i,rfl,h⟩
  · rw [D.extDom_off σ h,D.ext_off σ h]; exact st.extMap_strict_short σ hσ
  · refine ⟨D.V.c₀,D.V.c₀_nonneg,D.V.c₀_lt,fun x _ y _ => ?_⟩
    rw [D.ext_vertex i h,D.ext_vertex i h,dist_add_left,dist_eq_norm,dist_eq_norm,← map_sub,
      sub_sub_sub_cancel_right]
    exact D.V.short i _
  · obtain ⟨c,hc0,hc1,hc⟩ := st.extMap_strict_short _ hσ
    refine ⟨max c D.c,hc0.trans (le_max_left _ _),max_lt hc1 D.c_lt,?_⟩
    rw [D.extDom_ne i.val h]
    refine short_glue (st.extDom i.val) (closedBall (X.chart i.val v) D.ρ) isClosed_closedBall
      (st.extMap i.val) (D.ext i.val) _ ?_ ?_ (D.dom i) ?_
    · intro x hx y hy
      exact (hc x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · intro x hx y hy
      rw [D.ext_star i h,D.ext_star i h,dist_add_left,dist_eq_norm,dist_eq_norm]
      rw [mem_closedBall,dist_eq_norm] at hx hy
      have := D.germ.short i _ _ hx hy
      rw [sub_sub_sub_cancel_right] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · intro x hx
      apply D.ext_far i h
      by_contra hlt
      push_neg at hlt
      apply hx
      apply ball_subset_interior_closedBall
      rw [mem_ball,dist_eq_norm]
      exact hlt.trans D.ρ₁_lt

/-- The admissible sets do not change. -/
theorem adm_eq (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    st.extAdm σ = {y ∈ D.extDom σ | y ∈ (X.chart σ) '' (simplex σ.val) ∧
      ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (D.ext σ) (st.marks i) y ≤ 0} := by
  rw [st.extAdm_eq σ hσ]
  ext y
  simp only [mem_setOf_eq]
  have h1 : (∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
      contactDefect X σ (D.ext σ) (st.marks i) y ≤ 0) ↔
      ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (st.extMap σ) (st.marks i) y ≤ 0 :=
    forall_congr' fun k => forall_congr' fun hk => D.defect_nonpos σ y k hk
  rw [h1]
  rcases face_cases (v := v) σ with h | ⟨i,rfl,h⟩ | ⟨i,rfl,h⟩
  · rw [D.extDom_off σ h]
  · rw [D.extDom_vertex i.val h]
    constructor
    · rintro ⟨_,h2,h3⟩
      refine ⟨?_,h2,h3⟩
      rw [adm_vertex i h h2]; exact mem_ball_self D.ρ_pos
    · rintro ⟨h2,h3,h4⟩
      exact ⟨D.dom i (ball_subset_closedBall h2),h3,h4⟩
  · rw [D.extDom_ne i.val h]

theorem adm_sub (σ : X.K.faces) (hσ : σ.val ∉ st.S) : st.extAdm σ ⊆ D.extDom σ := by
  intro y hy
  rw [D.adm_eq σ hσ] at hy
  exact hy.1

/-- Every point of an unprocessed simplex keeps a join representation. -/
theorem join_repr (σ : X.K.faces) (hσ : σ.val ∉ st.S) (x : X) (hx : x.val ∈ simplex σ.val)
    (hn : ∀ φ ∈ st.S, x.val ∉ simplex φ) :
    ∃ (y : PL.𝔼 n) (ρ : ℝ) (w : Fin st.numMarks → ℝ),
      y ∈ st.extAdm σ ∧ 0 < ρ ∧ (∀ i, 0 ≤ w i) ∧
      (∀ i, 0 < w i → (st.marks i).p ∈ simplex σ.val ∧
        contactDefect X σ (D.ext σ) (st.marks i) y = 0) ∧
      ρ+∑ i, w i = 1 ∧
      X.chart σ x.val = ρ • y+∑ i, w i • X.chart σ (st.marks i).p ∧
      D.map x = ρ • D.ext σ y+∑ i, w i • (st.marks i).q := by
  -- an admissible point represents itself
  have hself (ha : X.chart σ x.val ∈ st.extAdm σ) : ∃ (y : PL.𝔼 n) (ρ : ℝ)
      (w : Fin st.numMarks → ℝ), y ∈ st.extAdm σ ∧ 0 < ρ ∧ (∀ i, 0 ≤ w i) ∧
      (∀ i, 0 < w i → (st.marks i).p ∈ simplex σ.val ∧
        contactDefect X σ (D.ext σ) (st.marks i) y = 0) ∧
      ρ+∑ i, w i = 1 ∧
      X.chart σ x.val = ρ • y+∑ i, w i • X.chart σ (st.marks i).p ∧
      D.map x = ρ • D.ext σ y+∑ i, w i • (st.marks i).q :=
    ⟨X.chart σ x.val,1,fun _ => 0,ha,one_pos,fun _ => le_rfl,fun i hi => absurd hi (lt_irrefl _),
      by simp,by simp,by simpa using D.map_eq_ext σ hσ x hx ha⟩
  obtain ⟨y,ρ,w,hy,hρ,hw,hact,hsum,hxy,hP⟩ := st.P_join_repr σ hσ x hx hn
  have hact' : ∀ i, 0 < w i → (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (D.ext σ) (st.marks i) y = 0 := fun i hi =>
    ⟨(hact i hi).1,(D.defect_zero σ y i (hact i hi).1).mpr (hact i hi).2⟩
  rcases face_cases (v := v) σ with h | ⟨i,rfl,h⟩ | ⟨i,rfl,h⟩
  · refine ⟨y,ρ,w,hy,hρ,hw,hact',hsum,hxy,?_⟩
    rw [D.map_off σ h x hx,D.ext_off σ h]; exact hP
  · apply hself
    have hxv : x.val = v := by rwa [h,simplex_singleton_iff] at hx
    rw [hxv]; exact st.vertex_admissible D.face D.fresh i
  · rcases le_or_gt ‖X.starCoord i x.val‖ D.ρ with hr | hr
    · exact hself (D.adm_ball i x.val hx hr)
    · refine ⟨y,ρ,w,hy,hρ,hw,hact',hsum,hxy,?_⟩
      rw [D.map_star_far i x hx (D.ρ₁_lt.trans hr).le,hP]
      have hyr : D.ρ ≤ ‖y-X.chart i.val v‖ := by
        by_cases hz : ∀ k, w k = 0
        · have h1 : ρ = 1 := by simpa [hz] using hsum
          have h2 : X.chart i.val x.val = y := by simpa [hz,h1] using hxy
          rw [← h2]; exact hr.le
        · push_neg at hz
          obtain ⟨k,hk⟩ := hz
          have h3 := hact' k (lt_of_le_of_ne (hw k) hk.symm)
          exact (D.active_far i y k h3.1 h3.2).le
      rw [D.ext_far i h y (D.ρ₁_lt.le.trans hyr)]

/-- At a regular point with an active mark, the new exterior map is the old one
near the point, and the point is regular for the old state. -/
theorem active_germ (σ : X.K.faces) (hσ : σ.val ∉ st.S) (y : PL.𝔼 n) (hy : y ∈ st.extAdm σ)
    (k : Fin st.numMarks) (hk : (st.marks k).p ∈ simplex σ.val)
    (h0 : contactDefect X σ (D.ext σ) (st.marks k) y = 0) :
    D.ext σ =ᶠ[𝓝 y] st.extMap σ ∧ D.ext σ y = st.extMap σ y ∧
      y ∈ regularExterior X none σ (st.extDom σ) := by
  have hreg : y ∈ regularExterior X none σ (st.extDom σ) := st.extAdm_sub σ hσ hy
  rcases face_cases (v := v) σ with h | ⟨i,rfl,h⟩ | ⟨i,rfl,h⟩
  · rw [D.ext_off σ h]; exact ⟨EventuallyEq.rfl,rfl,hreg⟩
  · rw [h,simplex_singleton_iff] at hk
    exact absurd hk (st.mark_ne_vertex D.face D.fresh k)
  · have hr := D.active_far i y k hk h0
    exact ⟨D.ext_eventually_far i h y hr.le,D.ext_far i h y (D.ρ₁_lt.trans hr).le,hreg⟩

theorem fan_injective (σ θ : X.K.faces) (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S) (x : PL.𝔼 X.m)
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) (ha : X.chart σ x ∈ st.extAdm σ)
    (ha' : X.chart θ x ∈ st.extAdm θ)
    (hr : X.chart σ x ∈ regularExterior X (some {v}) σ (D.extDom σ))
    (hr' : X.chart θ x ∈ regularExterior X (some {v}) θ (D.extDom θ)) (u w : PL.𝔼 X.m)
    (hu : u ∈ tangentSector σ.val x) (hw : w ∈ tangentSector θ.val x)
    (he : fderiv ℝ (D.ext σ) (X.chart σ x) ((X.chart σ).linear u) =
      fderiv ℝ (D.ext θ) (X.chart θ x) ((X.chart θ).linear w)) : u = w := by
  -- outside the ball the maps have not changed
  have hfar (φ : X.K.faces) (hφ : x ∈ simplex φ.val)
      (hf : ∀ i : X.Star v, x ∈ simplex i.val.val → D.ρ ≤ ‖X.starCoord i x‖) :
      D.ext φ =ᶠ[𝓝 (X.chart φ x)] st.extMap φ := by
    rcases face_cases (v := v) φ with h | ⟨i,rfl,h⟩ | ⟨i,rfl,h⟩
    · rw [D.ext_off φ h]
    · exfalso
      have hxv : x = v := by rwa [h,simplex_singleton_iff] at hφ
      have h1 := hf i hφ
      rw [hxv,X.starCoord_vertex,norm_zero] at h1
      exact absurd h1 (not_le.mpr D.ρ_pos)
    · exact D.ext_eventually_far i h _ (hf i hφ)
  by_cases hf : ∀ i : X.Star v, x ∈ simplex i.val.val → D.ρ ≤ ‖X.starCoord i x‖
  · rw [(hfar σ hx hf).fderiv_eq,(hfar θ hx' hf).fderiv_eq] at he
    exact st.diff_fan_injective σ θ hσ hθ x hx hx' ha ha' (st.extAdm_sub σ hσ ha)
      (st.extAdm_sub θ hθ ha') u hu w hw he
  push_neg at hf
  obtain ⟨i₀,hi₀,hir₀⟩ := hf
  have hv (φ : X.K.faces) (hφ : x ∈ simplex φ.val) : v ∈ φ.val := by
    by_contra h
    exact absurd (D.link i₀ φ h x hi₀ hφ) (not_lt.mpr hir₀.le)
  by_cases hxv : x = v
  · -- only the vertex itself is regular
    have hone (φ : X.K.faces) (hφ : x ∈ simplex φ.val)
        (hrφ : X.chart φ x ∈ regularExterior X (some {v}) φ (D.extDom φ)) : φ.val = {v} := by
      by_contra h
      rw [regularExterior_star φ (singleton_ssubset (hv φ hφ) h)] at hrφ
      exact hrφ.2 (by rw [hxv])
    have hzero (φ : X.K.faces) (hφ : φ.val = {v}) (z : PL.𝔼 X.m) (hz : z ∈ tangentSector φ.val x) :
        z = 0 := by
      obtain ⟨ε,hε,h⟩ := hz
      have h1 := h (ε/2) ⟨half_pos hε,half_lt_self hε⟩
      rw [hφ,simplex_singleton_iff,hxv] at h1
      have h2 : (ε/2) • z = 0 := by simpa using h1
      exact (smul_eq_zero.mp h2).resolve_left (half_pos hε).ne'
    rw [hzero σ (hone σ hx hr) u hu,hzero θ (hone θ hx' hr') w hw]
  · have hne (φ : X.K.faces) (hφ : x ∈ simplex φ.val) : φ.val ≠ {v} := by
      intro h
      rw [h,simplex_singleton_iff] at hφ
      exact hxv hφ
    have h1 := D.fan_near ⟨σ,hv σ hx⟩ ⟨θ,hv θ hx'⟩ (hne σ hx) (hne θ hx') x hx hx' hxv
      (by rw [X.starCoord_norm _ i₀ hx hi₀]; exact hir₀) (st.extAdm_sub σ hσ ha)
      (st.extAdm_sub θ hθ ha') u w hu hw
    simp only at h1
    rw [he,sub_self,norm_zero] at h1
    have h2 : ‖u-w‖ ≤ 0 := by
      by_contra hn
      push_neg at hn
      linarith [mul_pos D.cl_pos hn]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _)))

open scoped Classical in
/-- The state after the modification. -/
def state : SkeletonState X N (some {v}) where
  S := st.S
  S_sub := st.S_sub
  S_down := st.S_down
  P := D.map
  P_short := D.map_short
  S_hyperplanes := st.S_hyperplanes
  S_isom := by
    intro σ hσ s C hne
    obtain ⟨A,hA,hAx⟩ := st.S_isom σ hσ s hne
    refine ⟨A,hA,fun x hx => ?_⟩
    rw [D.map_off σ (fun h => st.vertex_not_processed D.face D.fresh σ.val hσ
      (vertex_mem_simplex h)) x hx.1]
    exact hAx x hx
  numMarks := st.numMarks
  marks := st.marks
  marks_in_S := st.marks_in_S
  marks_eq_P := by
    intro k
    obtain ⟨φ,hφ,hp⟩ := st.marks_in_S k
    rw [D.map_off ⟨φ,st.S_sub φ hφ⟩ (fun h => st.vertex_not_processed D.face D.fresh φ hφ
      (vertex_mem_simplex h)) _ hp]
    exact st.marks_eq_P k
  maxActiveMarks := st.maxActiveMarks
  extDom := D.extDom
  extMap := D.ext
  extAdm := st.extAdm
  extDom_open := by
    intro σ hσ
    by_cases h : σ.val = {v}
    · rw [D.extDom_vertex σ h]; exact isOpen_ball
    · rw [D.extDom_ne σ h]; exact st.extDom_open σ hσ
  extAdm_compact := st.extAdm_compact
  extAdm_sub := D.adm_sub
  extMap_smooth := by
    intro σ hσ
    rcases face_cases (v := v) σ with h | ⟨i,rfl,h⟩ | ⟨i,rfl,h⟩
    · rw [regularExterior_off σ (not_singleton_ssubset h),D.extDom_off σ h,D.ext_off σ h]
      exact st.extMap_smooth σ hσ
    · have h3 : D.ext i.val = fun y => D.A+D.V.h i (y-X.chart i.val v) := funext (D.ext_vertex i h)
      rw [h3]
      exact (contDiff_const.add ((D.V.h i).contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn
    · intro y hy
      rw [regularExterior_star i.val (singleton_ssubset i.property h),D.extDom_ne i.val h] at hy
      exact (D.ext_contDiffAt i h y hy.1 hy.2).contDiffWithinAt
  extMap_strict_short := D.ext_short
  extMap_imm := by
    intro σ hσ y hy
    rcases face_cases (v := v) σ with h | ⟨i,rfl,h⟩ | ⟨i,rfl,h⟩
    · rw [immExterior_off (not_singleton_ssubset h),D.extDom_off σ h] at hy
      rw [D.ext_off σ h]
      exact st.extMap_imm σ hσ y hy
    · rw [(D.ext_vertex_fderiv i h y).fderiv]; exact D.V_h_injective i
    · replace hy := immExterior_sub X _ i.val _ hy
      rw [regularExterior_star i.val (singleton_ssubset i.property h),D.extDom_ne i.val h] at hy
      exact D.ext_fderiv_injective i h y hy.1 hy.2
  extMap_compat := D.ext_compat
  P_eq_extMap := D.map_eq_ext
  extAdm_eq := D.adm_eq
  extAdm_disjoint_S := st.extAdm_disjoint_S
  activeMarks_card_le := by
    intro σ hσ y hy
    refine le_trans (le_of_eq ?_) (st.activeMarks_card_le σ hσ y hy)
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_congr_right fun hk => D.defect_zero σ y k hk
  adm_face_trace := st.adm_face_trace
  active_in_min_face := by
    intro σ η hσ hsub x hx ha k hk hk'
    rw [D.defect_neg σ _ k hk]
    exact st.active_in_min_face σ η hσ hsub x hx ha k hk hk'
  active_in_processed_face := by
    intro σ hσ y hy act hact
    have h1 : act = Finset.univ.filter fun i : Fin st.numMarks =>
        (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) y = 0 := by
      ext k
      simp only [act,Finset.mem_filter,Finset.mem_univ,true_and]
      exact and_congr_right fun hk => D.defect_zero σ y k hk
    rw [h1] at hact ⊢
    exact st.active_in_processed_face σ hσ y hy hact
  barycenter_strict_adm := by
    intro σ hσ b
    obtain ⟨_,h2,h3⟩ := st.barycenter_strict_adm σ hσ
    refine ⟨D.adm_sub σ hσ (st.barycenter_admissible σ hσ).2,
      fun k hk => (D.defect_neg σ _ k hk).mpr (h2 k hk),fun y hy ρ w hρ hw hact => ?_⟩
    exact h3 y hy ρ w hρ hw fun k hk =>
      ⟨(hact k hk).1,(D.defect_zero σ y k (hact k hk).1).mp (hact k hk).2⟩
  P_join_repr := D.join_repr
  η₀ := st.η₀
  η₀_pos := st.η₀_pos
  diff_contact_cond := by
    intro σ hσ y hy _ I hI hact r L W hL hW
    obtain ⟨k,hk⟩ := hI
    obtain ⟨h1,h2,h3⟩ := D.active_germ σ hσ y hy k (hact k hk).1 (hact k hk).2
    rw [h1.fderiv_eq]
    refine st.diff_contact_cond σ hσ y hy h3 I ⟨k,hk⟩ (fun j hj =>
      ⟨(hact j hj).1,(D.defect_zero σ y j (hact j hj).1).mp (hact j hj).2⟩) r L W hL ?_
    intro j hj u hu
    rw [hW j hj u hu,h2]
  diff_fan_injective := fun σ θ hσ hθ x hx hx' ha ha' hr hr' u hu w hw he =>
    D.fan_injective σ θ hσ hθ x hx hx' ha ha' hr hr' u w hu hw he
  diff_fan_bound := by
    intro σ θ hσ hθ x hx hx' ha ha' _ _ I hI hact r L hL h1 h2 u hu w hw h3 h4
    obtain ⟨k,hk⟩ := hI
    obtain ⟨g1,_,g3⟩ := D.active_germ σ hσ _ ha k (hact k hk).1 (hact k hk).2.2.1
    obtain ⟨g1',_,g3'⟩ := D.active_germ θ hθ _ ha' k (hact k hk).2.1 (hact k hk).2.2.2
    rw [g1.fderiv_eq,g1'.fderiv_eq]
    exact st.diff_fan_bound σ θ hσ hθ x hx hx' ha ha' g3 g3' I ⟨k,hk⟩ (fun j hj =>
      ⟨(hact j hj).1,(hact j hj).2.1,
        (D.defect_zero σ _ j (hact j hj).1).mp (hact j hj).2.2.1,
        (D.defect_zero θ _ j (hact j hj).2.1).mp (hact j hj).2.2.2⟩) r L hL h1 h2 u hu w hw h3 h4
  P_locInj := D.map_locInj

end VertexMove
end PL

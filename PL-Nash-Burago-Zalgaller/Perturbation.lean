module

public import LateFan
public import FaceTube

@[expose] public section

/-! Small perturbations of all exterior maps near compact sets. Local
Lipschitz bounds and limits of the derivatives give the global hypotheses of
the replacement theorem. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

section Analysis
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem late_local {G : Set E} (hG : IsCompact G) {P : ℕ → E → E → Prop}
    (h : ∀ y₀ ∈ G, ∃ δ > 0, ∀ᶠ m in atTop, ∀ y z, dist y y₀ < δ → dist z y₀ < δ → P m y z) :
    ∃ ρ > 0, ∀ᶠ m in atTop, ∀ y ∈ G, ∀ z, dist z y < ρ → P m y z := by
  by_contra hn
  have h1 (j : ℕ) : ∃ m ≥ j, ∃ y ∈ G, ∃ z, dist z y < 1/((j:ℝ)+1) ∧ ¬P m y z := by
    by_contra h2
    push_neg at h2
    exact hn ⟨1/((j:ℝ)+1),by positivity,eventually_atTop.mpr ⟨j,fun m hm y hy z hz =>
      h2 m hm y hy z hz⟩⟩
  choose m hm y hy z hz hbad using h1
  obtain ⟨y₀,hy₀,φ,hφ,hlim⟩ := hG.tendsto_subseq hy
  obtain ⟨δ,hδ,hev⟩ := h y₀ hy₀
  have hφ' := hφ.tendsto_atTop
  have a1 : Tendsto (fun j => dist (y (φ j)) y₀) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hlim
  have a2 : Tendsto (fun j => 1/(((φ j : ℕ):ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ'
  have a3 := (tendsto_atTop_mono hm tendsto_id).comp hφ'
  obtain ⟨j,b1,b2,b3⟩ := ((a1.eventually (gt_mem_nhds (half_pos hδ))).and
    ((a2.eventually (gt_mem_nhds (half_pos hδ))).and (a3.eventually hev))).exists
  refine hbad (φ j) (b3 _ _ (by linarith) ?_)
  linarith [dist_triangle (z (φ j)) (y (φ j)) y₀,hz (φ j)]

theorem late_short {D G : Set E} (hG : IsCompact G) {F₀ : E → F}
    {V : ℕ → E → F} {c₁ c : ℝ} (h0 : 0 ≤ c₁) (hc₁ : c₁ < 1) (hc : c < 1)
    (hF : ∀ x ∈ D, ∀ y ∈ D, dist (F₀ x) (F₀ y) ≤ c₁*dist x y) (hV : ∀ m y, y ∉ G → V m y = F₀ y)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hVε : ∀ m y, ‖V m y-F₀ y‖ ≤ ε m)
    (hloc : ∀ y₀ ∈ G, ∃ δ > 0, ∀ᶠ m in atTop, ∀ y z, dist y y₀ < δ → dist z y₀ < δ →
      dist (V m y) (V m z) ≤ c*dist y z) :
    ∃ c' : ℝ, 0 ≤ c' ∧ c' < 1 ∧ ∀ᶠ m in atTop, ∀ x ∈ D, ∀ y ∈ D,
      dist (V m x) (V m y) ≤ c'*dist x y := by
  obtain ⟨ρ,hρ,hev⟩ := late_local hG hloc
  let c' := (max c₁ c+1)/2
  have hm1 := max_lt hc₁ hc
  have e1 : c₁ ≤ max c₁ c := le_max_left _ _
  have e2 : c ≤ max c₁ c := le_max_right _ _
  have hc' : max c₁ c < c' := by simp only [c']; linarith
  have hgap : 0 < (c'-c₁)*ρ/2 := by have : 0 < c'-c₁ := by linarith
                                    positivity
  refine ⟨c',by linarith,by simp only [c']; linarith,?_⟩
  filter_upwards [hev,hε.eventually (gt_mem_nhds hgap)] with m h1 h2
  have key : ∀ x ∈ D, ∀ y ∈ D, x ∈ G → dist (V m x) (V m y) ≤ c'*dist x y := by
    intro x hx y hy hxG
    rcases lt_or_ge (dist y x) ρ with h | h
    · exact (h1 x hxG y h).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    · have h3 := hF x hx y hy
      have h4 := hVε m x
      have h5 := hVε m y
      rw [← dist_eq_norm] at h4 h5
      have h6 := dist_triangle4 (V m x) (F₀ x) (F₀ y) (V m y)
      rw [dist_comm (F₀ y) (V m y)] at h6
      rw [dist_comm] at h
      have h7 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ c'-c₁)
      nlinarith
  intro x hx y hy
  by_cases hxG : x ∈ G
  · exact key x hx y hy hxG
  by_cases hyG : y ∈ G
  · rw [dist_comm (V m x),dist_comm x]; exact key y hy x hx hyG
  · rw [hV m x hxG,hV m y hyG]
    exact (hF x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

/-- Every sequence of derivatives of late maps at points of `R` converging to
`y₀` accumulates in `S`. -/
def DerivLim (U : ℕ → E → F) (R : Set E) (y₀ : E) (S : Set (E →L[ℝ] F)) : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ y : ℕ → E, (∀ j, y j ∈ R) → Tendsto y atTop (𝓝 y₀) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C ∈ S,
      Tendsto (fun j => fderiv ℝ (U (k (φ j))) (y (φ j))) atTop (𝓝 C)

theorem DerivLim.near {U : ℕ → E → F} {R : Set E} {y₀ : E} {S : Set (E →L[ℝ] F)}
    (h : DerivLim U R y₀ S) {B : E → E →L[ℝ] F} (hB : ContinuousAt B y₀)
    {O : Set (E →L[ℝ] F)} (hO : IsOpen O) (hS : ∀ C ∈ S, B y₀+C ∈ O) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ y ∈ R, dist y y₀ < δ → B y+fderiv ℝ (U m) y ∈ O := by
  by_contra hn
  have h1 (j : ℕ) : ∃ m ≥ j, ∃ y ∈ R, dist y y₀ < 1/((j:ℝ)+1) ∧ B y+fderiv ℝ (U m) y ∉ O := by
    by_contra h2
    push_neg at h2
    exact hn ⟨1/((j:ℝ)+1),by positivity,eventually_atTop.mpr ⟨j,fun m hm y hy hz =>
      h2 m hm y hy hz⟩⟩
  choose k hk y hy hd hbad using h1
  have hyl : Tendsto y atTop (𝓝 y₀) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => (hd j).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  obtain ⟨φ,hφ,C,hC,hl⟩ := h k (tendsto_atTop_mono hk tendsto_id) y hy hyl
  have h3 := ((hB.tendsto.comp (hyl.comp hφ.tendsto_atTop)).add hl).eventually (hO.mem_nhds (hS C hC))
  obtain ⟨j,hj⟩ := h3.exists
  exact hbad (φ j) hj

theorem DerivLim.zero {U : ℕ → E → F} {R G : Set E} (hG : IsClosed G)
    (h : ∀ m y, y ∉ G → U m y = 0) {y₀ : E} (hy₀ : y₀ ∉ G) : DerivLim U R y₀ {0} := by
  intro k _ y _ hy
  refine ⟨id,strictMono_id,0,rfl,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hy.eventually (hG.isOpen_compl.mem_nhds hy₀)] with j hj
  symm
  apply Filter.EventuallyEq.fderiv_eq (f₁ := U (k j)) (f := fun _ => (0:F)) _ |>.trans
  · exact fderiv_const_apply _
  · filter_upwards [hG.isOpen_compl.mem_nhds hj] with z hz
    exact h _ z hz

/-- Derivative bounds give local Lipschitz bounds. -/
theorem DerivLim.loc {U : ℕ → E → F} {D : Set E} (hD : IsOpen D) {F₀ : E → F}
    (hF : ContDiffOn ℝ 2 F₀ D) (hU : ∀ m, ∀ y ∈ D, DifferentiableAt ℝ (U m) y) {y₀ : E}
    (hy₀ : y₀ ∈ D) {S : Set (E →L[ℝ] F)} (h : DerivLim U D y₀ S) {c c' : ℝ} (hc : c < c')
    (hc' : 0 ≤ c') (hS : ∀ C ∈ S, ‖fderiv ℝ F₀ y₀+C‖ ≤ c) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ y z, dist y y₀ < δ → dist z y₀ < δ →
      dist (F₀ y+U m y) (F₀ z+U m z) ≤ c'*dist y z := by
  have hB : ContinuousAt (fun y => fderiv ℝ F₀ y) y₀ :=
    (hF.continuousOn_fderiv_of_isOpen hD (by norm_num)).continuousAt (hD.mem_nhds hy₀)
  obtain ⟨δ,hδ,hev⟩ := h.near hB (O := {A | ‖A‖ < c'}) (isOpen_lt continuous_norm continuous_const)
    (fun C hC => (hS C hC).trans_lt hc)
  obtain ⟨δ',hδ',hsub⟩ := Metric.isOpen_iff.mp hD y₀ hy₀
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  filter_upwards [hev] with m hm y z hy hz
  have hdF (w) (hw : w ∈ D) : DifferentiableAt ℝ F₀ w :=
    (hF.differentiableOn (by norm_num)).differentiableAt (hD.mem_nhds hw)
  have h1 := (convex_ball y₀ (min δ δ')).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun w => F₀ w+U m w) (f' := fun w => fderiv ℝ F₀ w+fderiv ℝ (U m) w) (C := c')
    (fun w hw => ((hdF w (hsub (ball_subset_ball (min_le_right _ _) hw))).hasFDerivAt.add
      (hU m w (hsub (ball_subset_ball (min_le_right _ _) hw))).hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => (hm w (hsub (ball_subset_ball (min_le_right _ _) hw))
      (lt_of_lt_of_le hw (min_le_left _ _))).le) hz hy
  rw [dist_eq_norm,dist_eq_norm]; exact h1

end Analysis

variable {n N : ℕ} {X : Polyhedron n}

namespace SkeletonState
variable (st : SkeletonState X N)

/-- The perturbed maps. -/
def newMap (U : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N) (m : ℕ) (σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 N :=
  st.extMap σ y+U m σ y

structure Pert (U : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N) (G : X.K.faces → Set (PL.𝔼 n)) : Prop where
  compact : ∀ σ : X.K.faces, σ.val ∉ st.S → IsCompact (G σ)
  sub : ∀ σ : X.K.faces, σ.val ∉ st.S → G σ ⊆ st.extDom σ
  avoid : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x ∈ simplex σ.val, X.chart σ x ∈ G σ →
    ∀ ω ∈ st.S, x ∉ simplex ω
  supp : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ m, ∀ y, y ∉ G σ → U m σ y = 0
  small : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ σ : X.K.faces, σ.val ∉ st.S →
    ∀ m y, ‖U m σ y‖ ≤ ε m
  compat : ∀ m, ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S → ∀ x, x ∈ simplex σ.val →
    x ∈ simplex θ.val → U m σ (X.chart σ x) = U m θ (X.chart θ x)
  loc : ∀ σ : X.K.faces, σ.val ∉ st.S → ∃ c : ℝ, c < 1 ∧ ∀ y₀ ∈ G σ, ∃ δ > 0, ∀ᶠ m in atTop,
    ∀ y z, dist y y₀ < δ → dist z y₀ < δ →
      dist (st.newMap U m σ y) (st.newMap U m σ z) ≤ c*dist y z

variable {st} {U : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N} {G : X.K.faces → Set (PL.𝔼 n)}

theorem Pert.seq (P : st.Pert U G) : ∃ M : ℕ, ∀ M' ≥ M, st.MultiSeq (fun m => st.newMap U (m+M')) G := by
  haveI : Finite X.K.faces := X.finite.to_subtype
  obtain ⟨ε,hε,hεU⟩ := P.small
  have h1 (σ : X.K.faces) : ∃ c' : ℝ, ∀ᶠ m in atTop, σ.val ∉ st.S → 0 ≤ c' ∧ c' < 1 ∧
      ∀ x ∈ st.extDom σ, ∀ y ∈ st.extDom σ,
        dist (st.newMap U m σ x) (st.newMap U m σ y) ≤ c'*dist x y := by
    by_cases hσ : σ.val ∉ st.S
    · obtain ⟨c₁,a1,a2,a3⟩ := st.extMap_strict_short σ hσ
      obtain ⟨c,b1,b2⟩ := P.loc σ hσ
      obtain ⟨c',d1,d2,d3⟩ := late_short (P.compact σ hσ) (V := fun m => st.newMap U m σ) a1 a2 b1 a3
        (fun m y hy => by simp only [newMap,P.supp σ hσ m y hy,add_zero]) hε
        (fun m y => by simp only [newMap,add_sub_cancel_left]; exact hεU σ hσ m y) b2
      exact ⟨c',d3.mono fun m hm _ => ⟨d1,d2,hm⟩⟩
    · exact ⟨0,Eventually.of_forall fun _ h => (hσ h).elim⟩
  choose c hc using h1
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_all.mpr hc)
  refine ⟨M,fun M' hM' => ⟨fun σ hσ => ⟨P.compact σ hσ,P.sub σ hσ,P.avoid σ hσ,?_,?_,?_⟩,?_⟩⟩
  · intro m y hy
    simp only [newMap,P.supp σ hσ _ y hy,add_zero]
  · intro m
    exact ⟨c σ,hM (m+M') (by omega) σ hσ⟩
  · refine ⟨fun m => ε (m+M'),hε.comp (tendsto_add_atTop_nat M'),fun m y => ?_⟩
    simp only [newMap,add_sub_cancel_left]; exact hεU σ hσ _ y
  · intro m σ θ hσ hθ x hx hx' hd hd'
    simp only [newMap]
    rw [st.extMap_compat σ θ hσ hθ x hx hx' hd hd',P.compat _ σ θ hσ hθ x hx hx']

theorem SecantModel.shift {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N} {η : ℝ}
    (h : st.SecantModel V η) (M : ℕ) : st.SecantModel (fun m => V (m+M)) η := by
  intro σ θ hσ hθ x hx hx' ha
  obtain ⟨c,hc,h1⟩ := h σ θ hσ hθ x hx hx' ha
  refine ⟨c,hc,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h2⟩ := h1 ε hε
  exact ⟨δ,hδ,(tendsto_add_atTop_nat M).eventually h2⟩

theorem ContactLim.shift {axis : Option (Finset (PL.𝔼 X.m))}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N} (h : st.ContactLim axis V) (M : ℕ) :
    st.ContactLim axis (fun m => V (m+M)) := by
  intro σ hσ x hx ha i hi hc ε hε
  obtain ⟨δ,hδ,h2⟩ := h σ hσ x hx ha i hi hc ε hε
  exact ⟨δ,hδ,(tendsto_add_atTop_nat M).eventually h2⟩

/-- Limits of the derivatives of the perturbations. -/
structure PertLim (st : SkeletonState X N) (U : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N)
    (G : X.K.faces → Set (PL.𝔼 n)) (axis : Option (Finset (PL.𝔼 X.m)))
    (S : X.K.faces → PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)) : Prop where
  lim : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ y₀ ∈ G σ,
    DerivLim (fun m => U m σ) (immExterior X axis σ (st.extDom σ)) y₀ (S σ y₀)
  inj : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ y₀ ∈ G σ, ∀ C ∈ S σ y₀,
    Function.Injective (fderiv ℝ (st.extMap σ) y₀+C)
  contact : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x ∈ simplex σ.val, X.chart σ x ∈ st.extAdm σ →
    X.chart σ x ∈ G σ → ∀ C ∈ S σ (X.chart σ x), ∀ i : Fin st.numMarks,
      (st.marks i).p ∈ simplex σ.val →
      contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ x) = 0 →
        C (X.lin σ ((st.marks i).p-x)) = 0
  smooth : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ m,
    ContDiffOn ℝ 2 (U m σ) (regularExterior X axis σ (st.extDom σ))

theorem extMap_diff {σ : X.K.faces} (hσ : σ.val ∉ st.S) {y : PL.𝔼 n} (hy : y ∈ st.extDom σ) :
    DifferentiableAt ℝ (st.extMap σ) y :=
  ((st.extMap_smooth σ hσ).differentiableOn (by norm_num)).differentiableAt
    ((st.extDom_open σ hσ).mem_nhds hy)

theorem fderiv_cont {σ : X.K.faces} (hσ : σ.val ∉ st.S) {y : PL.𝔼 n} (hy : y ∈ st.extDom σ) :
    ContinuousAt (fun y => fderiv ℝ (st.extMap σ) y) y :=
  ((show ContDiffOn ℝ 2 (st.extMap σ) (st.extDom σ) from st.extMap_smooth σ hσ).continuousOn_fderiv_of_isOpen
    (st.extDom_open σ hσ) (by norm_num)).continuousAt ((st.extDom_open σ hσ).mem_nhds hy)

section Lim
variable {axis : Option (Finset (PL.𝔼 X.m))}
  {S : X.K.faces → PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)}

theorem PertLim.diff (L : st.PertLim U G axis S) {σ : X.K.faces} (hσ : σ.val ∉ st.S) (m : ℕ)
    {y : PL.𝔼 n} (hy : y ∈ regularExterior X axis σ (st.extDom σ)) :
    DifferentiableAt ℝ (U m σ) y :=
  ((L.smooth σ hσ m).differentiableOn (by norm_num)).differentiableAt
    ((regularExterior_isOpen X axis σ _ (st.extDom_open σ hσ)).mem_nhds hy)

theorem PertLim.deriv (L : st.PertLim U G axis S) {σ : X.K.faces} (hσ : σ.val ∉ st.S) (m : ℕ)
    {y : PL.𝔼 n} (hy : y ∈ regularExterior X axis σ (st.extDom σ)) :
    fderiv ℝ (st.newMap U m σ) y = fderiv ℝ (st.extMap σ) y+fderiv ℝ (U m σ) y :=
  fderiv_fun_add (extMap_diff hσ (regularExterior_sub axis σ _ hy)) (L.diff hσ m hy)

theorem PertLim.contactLim (P : st.Pert U G) (L : st.PertLim U G axis S) :
    st.ContactLim axis (st.newMap U) := by
  intro σ hσ x hx ha i hi hc ε hε
  have hd := st.extAdm_sub σ hσ ha
  let v := X.lin σ ((st.marks i).p-x)
  have hO : IsOpen {A : PL.𝔼 n →L[ℝ] PL.𝔼 N | ‖A v-fderiv ℝ (st.extMap σ) (X.chart σ x) v‖ < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have key : ∃ δ > 0, ∀ᶠ m in atTop, ∀ y ∈ immExterior X axis σ (st.extDom σ),
      dist y (X.chart σ x) < δ → fderiv ℝ (st.extMap σ) y+fderiv ℝ (U m σ) y ∈
        {A : PL.𝔼 n →L[ℝ] PL.𝔼 N | ‖A v-fderiv ℝ (st.extMap σ) (X.chart σ x) v‖ < ε} := by
    by_cases hG : X.chart σ x ∈ G σ
    · refine (L.lim σ hσ _ hG).near (fderiv_cont hσ hd) hO fun C hC => ?_
      have := L.contact σ hσ x hx ha hG C hC i hi hc
      have h9 : (fderiv ℝ (st.extMap σ) (X.chart σ x)+C) v-fderiv ℝ (st.extMap σ) (X.chart σ x) v = C v := by
        change fderiv ℝ (st.extMap σ) (X.chart σ x) v+C v-_ = _; abel
      change ‖(fderiv ℝ (st.extMap σ) (X.chart σ x)+C) v-_‖ < ε
      rw [h9,show C v = 0 from this,norm_zero]; exact hε
    · refine (DerivLim.zero (P.compact σ hσ).isClosed (fun m y => P.supp σ hσ m y) hG).near
        (fderiv_cont hσ hd) hO ?_
      rintro _ rfl
      simp only [mem_setOf_eq,add_zero,sub_self,norm_zero]; exact hε
  obtain ⟨δ,hδ,hev⟩ := key
  obtain ⟨δ',hδ',hc⟩ := Metric.continuous_iff.mp (X.chart_continuous σ) x δ hδ
  refine ⟨δ',hδ',?_⟩
  filter_upwards [hev] with m hm p hps hpx hreg
  rw [L.deriv hσ m hreg]
  exact (hm _ (mem_immExterior hreg ⟨p,hps,rfl⟩) (hc p (by rw [dist_eq_norm]; exact hpx))).le

theorem PertLim.immersed (P : st.Pert U G) (L : st.PertLim U G axis S) :
    ∀ᶠ m in atTop, ∀ σ : X.K.faces, σ.val ∉ st.S →
      ∀ y ∈ immExterior X axis σ (st.extDom σ),
        Function.Injective (fderiv ℝ (st.newMap U m σ) y) := by
  haveI : Finite X.K.faces := X.finite.to_subtype
  refine eventually_all.mpr fun σ => ?_
  by_cases hσ : σ.val ∉ st.S
  swap
  · exact Eventually.of_forall fun _ h => (hσ h).elim
  obtain ⟨ρ,hρ,hev⟩ := late_local (P.compact σ hσ)
    (P := fun m _ z => z ∈ immExterior X axis σ (st.extDom σ) →
      Function.Injective (fderiv ℝ (st.extMap σ) z+fderiv ℝ (U m σ) z)) (by
    intro y₀ hy₀
    obtain ⟨δ,hδ,h⟩ := (L.lim σ hσ y₀ hy₀).near (fderiv_cont hσ (P.sub σ hσ hy₀))
      ContinuousLinearMap.isOpen_injective (L.inj σ hσ y₀ hy₀)
    exact ⟨δ,hδ,h.mono fun m hm y z _ hz hr => hm z hr hz⟩)
  filter_upwards [hev] with m hm _ y hy
  rw [L.deriv hσ m (immExterior_sub X axis σ _ hy)]
  by_cases hG : y ∈ G σ
  · exact hm y hG y (by rw [dist_self]; exact hρ) hy
  · have : fderiv ℝ (U m σ) y = 0 := by
      have h1 : U m σ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(P.compact σ hσ).isClosed.isOpen_compl.mem_nhds hG] with z hz
        exact P.supp σ hσ m z hz
      rw [h1.fderiv_eq]; exact fderiv_const_apply _
    rw [this,add_zero]
    exact st.extMap_imm σ hσ y (regularExterior_sub axis σ _ (immExterior_sub X axis σ _ hy))

/-- Late perturbed maps form a new state. -/
theorem Pert.replace (P : st.Pert U G) (L : st.PertLim U G axis S) (hn : 0 < n) (hle : n ≤ N)
    {η' : ℝ} (hη' : 0 ≤ η') (hM : st.SecantModel (st.newMap U) η') (hη'₁ : η' ≤ 1/4)
    (hη₀ : st.η₀ ≤ 1/4) {η : ℝ} (hη : η' < η) (hη₁ : st.η₀ < η) (tol : ℝ) (htol : 0 < tol)
    (hsm : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ m,
      ContDiffOn ℝ 2 (st.newMap U m σ) (regularExterior X axis σ (st.extDom σ))) :
    ∀ᶠ m in atTop, ∃ st' : SkeletonState X N axis, st.MultiReplaced st' (st.newMap U m) η tol := by
  obtain ⟨M₁,h1⟩ := P.seq
  obtain ⟨M₂,h2⟩ := eventually_atTop.mp (L.immersed P)
  let M := max M₁ M₂
  have h3 := (h1 M (le_max_left _ _)).replace hn hle hη' (hM.shift M) hη'₁ hη₀ axis
    ((L.contactLim P).shift M) (fun σ hσ m => hsm σ hσ (m+M))
    (fun σ hσ m => h2 (m+M) (by have := le_max_right M₁ M₂; simp only [M]; omega) σ hσ)
    hη hη₁ tol htol
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp h3
  refine eventually_atTop.mpr ⟨m₀+M,fun m hm => ?_⟩
  have := hm₀ (m-M) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

end Lim
end SkeletonState
end PL

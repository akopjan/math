module

public import ConeFreeze
public import OrthogonalPair

@[expose] public section

/-! Conical perturbations around an unprocessed face `τ`. The transverse part
`T(s) ζ` of the exterior maps is moved to `T(s) ζ + ‖ζ‖ Ψ((u,s,‖ζ‖),ζ/‖ζ‖)`, where
`u` is a cutoff with small logarithmic derivative. All conditions are stated
for frozen parameters `(u,s₀,0)`; here they are shown to give a tube
perturbation, so that the replacement theorem applies. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-- Parameters of a profile: weight, foot, radius. -/
abbrev ConePar (n : ℕ) := ℝ × PL.𝔼 n × ℝ

theorem norm_sq_orth {a b : PL.𝔼 N} (h : ⟪b,a⟫ = 0) : ‖a+b‖^2 = ‖a‖^2+‖b‖^2 := by
  rw [norm_add_sq_real,real_inner_comm,h]; ring

theorem le_orth_left {a b : PL.𝔼 N} (h : ⟪b,a⟫ = 0) : ‖a‖ ≤ ‖a+b‖ :=
  le_of_sq_le_sq (by rw [norm_sq_orth h]; linarith [sq_nonneg ‖b‖]) (norm_nonneg _)

theorem le_orth_right {a b : PL.𝔼 N} (h : ⟪b,a⟫ = 0) : ‖b‖ ≤ ‖a+b‖ :=
  le_of_sq_le_sq (by rw [norm_sq_orth h]; linarith [sq_nonneg ‖a‖]) (norm_nonneg _)

theorem perp_zero_plane {y : PL.𝔼 n} (h0 : X.perp τ σ y = 0) :
    y ∈ affineSpan ℝ (X.chart σ '' (τ.val : Set (PL.𝔼 X.m))) := by
  have h1 : y-X.chart σ (X.ctr τ) ∈ X.axSub τ σ := by
    have h2 := ax_add_perp (X := X) (τ := τ) (σ := σ) (y-X.chart σ (X.ctr τ))
    have h3 : X.perpLin τ σ (y-X.chart σ (X.ctr τ)) = 0 := h0
    rw [h3,add_zero] at h2
    rw [← h2]; exact axProj_mem _
  rw [← X.axisDir_eq] at h1
  have h2 : X.chart σ (X.ctr τ) ∈ affineSpan ℝ (X.chart σ '' (τ.val : Set (PL.𝔼 X.m))) := by
    have h3 : X.chart σ (X.ctr τ) ∈ X.chart σ '' convexHull ℝ (τ.val : Set (PL.𝔼 X.m)) :=
      mem_image_of_mem _ (X.ctr_mem τ)
    rw [AffineMap.image_convexHull] at h3
    exact convexHull_subset_affineSpan _ h3
  have h3 := AffineSubspace.vadd_mem_of_mem_direction h1 h2
  rwa [vadd_eq_add,sub_add_cancel] at h3

theorem regularExterior_some (h : τ.val ⊂ σ.val) {O : Set (PL.𝔼 n)} {y : PL.𝔼 n}
    (hy : y ∈ regularExterior X (some τ.val) σ O) : y ∈ O ∧ X.perp τ σ y ≠ 0 := by
  classical
  unfold regularExterior at hy
  simp only [if_pos h] at hy
  exact ⟨hy.1,fun h0 => hy.2 (perp_zero_plane h0)⟩

/-- Weights at two points, compared with the radius of the inner one. -/
theorem weight_pair {κ : PL.𝔼 n → ℝ} {χ : ℕ → ℝ → ℝ} {L Λ : ℕ → ℝ} (O : OrthCut κ χ L Λ) {K : ℝ}
    (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ m in atTop, ∀ (σ θ : X.K.faces) y z d,
      ‖X.perp τ θ z‖ < δ → ‖X.foot τ σ y-X.foot τ θ z‖ ≤ K*d →
      ‖X.perp τ σ y‖-‖X.perp τ θ z‖ ≤ K*d → ‖X.perp τ θ z‖ ≤ ‖X.perp τ σ y‖ →
        ‖X.perp τ θ z‖*|orthWeight X τ κ χ m σ y-orthWeight X τ κ χ m θ z| ≤ ε*d := by
  obtain ⟨Kκ,hKκ,hκL⟩ := O.κ_lip
  let δ := ε/(2*(Kκ*K+1))
  have hδ : 0 < δ := by positivity
  have hδe : δ*(Kκ*K) ≤ ε/2 := by
    have : δ*(Kκ*K+1) = ε/2 := by simp only [δ]; field_simp
    nlinarith
  have hlim : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)*K) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const K
    rwa [zero_mul] at this
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with m hm σ θ y z d hz hs hr hle
  set r := ‖X.perp τ σ y‖
  set r' := ‖X.perp τ θ z‖
  have hr' : 0 ≤ r' := norm_nonneg _
  have hKd : 0 ≤ K*d := (norm_nonneg _).trans hs
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right hKd hK
  have e : orthWeight X τ κ χ m σ y-orthWeight X τ κ χ m θ z =
      (κ (X.foot τ σ y)-κ (X.foot τ θ z))*(1-χ m r)-κ (X.foot τ θ z)*(χ m r-χ m r') := by
    unfold orthWeight; ring
  have h1 : |orthWeight X τ κ χ m σ y-orthWeight X τ κ χ m θ z| ≤ Kκ*(K*d)+|χ m r-χ m r'| := by
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      have h2 := O.χ_mem m r
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans
        ((hκL _ _).trans (mul_le_mul_of_nonneg_left hs hKκ))
      rw [abs_le]; constructor <;> linarith [h2.1,h2.2]
    · rw [abs_mul]
      have h2 := O.κ_mem (X.foot τ θ z)
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith [h2.1,h2.2]
  have h2 := O.χ_log m r r' hr' hle
  have h3 : 0 ≤ 1/((m:ℝ)+1) := by positivity
  have h4 : r'*(Kκ*(K*d)) ≤ ε/2*d := by
    calc r'*(Kκ*(K*d)) ≤ δ*(Kκ*(K*d)) := mul_le_mul_of_nonneg_right hz.le (by positivity)
      _ = δ*(Kκ*K)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδe hd
  have h5 : 1/((m:ℝ)+1)*(r-r') ≤ ε/2*d := by
    calc _ ≤ 1/((m:ℝ)+1)*(K*d) := mul_le_mul_of_nonneg_left hr h3
      _ = 1/((m:ℝ)+1)*K*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm.le hd
  calc r'*|_| ≤ r'*(Kκ*(K*d)+|χ m r-χ m r'|) := mul_le_mul_of_nonneg_left h1 hr'
    _ = r'*(Kκ*(K*d))+r'*|χ m r-χ m r'| := by ring
    _ ≤ ε*d := by linarith

/-- Difference quotients of a map which is close to a differentiable one. -/
theorem exists_quotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G φ : E → F} {D : E →L[ℝ] F} {y : E}
    (hG : HasFDerivAt G D y) {ε : ℝ}
    (h : ∀ᶠ z in 𝓝 y, ‖(G z-G y)-(φ z-φ y)‖ ≤ ε*‖z-y‖) (v : E) {Q : E → Prop}
    (hQ : ∀ᶠ z in 𝓝 y, Q z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ Q (y+t • v) ∧ ‖t⁻¹ • (φ (y+t • v)-φ y)-D v‖ ≤ ε*‖v‖+δ := by
  have hc : Tendsto (fun j : ℕ => ‖(j:ℝ)‖) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := hG.lim v hc
  have h2 : Tendsto (fun j : ℕ => y+(j:ℝ)⁻¹ • v) atTop (𝓝 y) := by
    have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v).const_add y
    rwa [zero_smul,add_zero] at this
  obtain ⟨j,⟨⟨hj1,hj2⟩,hj3⟩,hj4⟩ := (((h2.eventually (h.and hQ)).and
    (h1.eventually (ball_mem_nhds _ hδ))).and (eventually_gt_atTop 0)).exists
  have hj : (0:ℝ) < j := Nat.cast_pos.mpr hj4
  refine ⟨(j:ℝ)⁻¹,inv_pos.mpr hj,hj2,?_⟩
  rw [inv_inv]
  set z := y+(j:ℝ)⁻¹ • v with hz
  have e : (j:ℝ) • (φ z-φ y)-D v =
      ((j:ℝ) • (G z-G y)-D v)-(j:ℝ) • ((G z-G y)-(φ z-φ y)) := by module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have a1 : ‖(j:ℝ) • (G z-G y)-D v‖ < δ := by rw [← dist_eq_norm]; exact hj3
  have a2 : ‖(j:ℝ) • ((G z-G y)-(φ z-φ y))‖ ≤ ε*‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hj]
    have e1 : ‖z-y‖ = (j:ℝ)⁻¹*‖v‖ := by
      rw [hz,add_sub_cancel_left,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hj]
    rw [e1] at hj1
    calc _ ≤ (j:ℝ)*(ε*((j:ℝ)⁻¹*‖v‖)) := mul_le_mul_of_nonneg_left hj1 hj.le
      _ = ε*‖v‖ := by field_simp
  linarith

namespace SkeletonState
variable (st : SkeletonState X N)

/-- Transverse part of the maps with frozen parameters. -/
def coneFull (T : PL.𝔼 n → X.Fam N) (Ψ : X.K.faces → ConePar n × PL.𝔼 n → PL.𝔼 N) (s₀ : PL.𝔼 n)
    (u : ℝ) (σ : X.K.faces) (ζ : PL.𝔼 n) : PL.𝔼 N := T s₀ σ ζ+coneVal (Ψ σ) (u,s₀,0) ζ

/-- Profiles of a conical perturbation. -/
structure ConeFam (τ : X.K.faces) (T : PL.𝔼 n → X.Fam N) (C : Set (PL.𝔼 n))
    (Ψ : X.K.faces → ConePar n × PL.𝔼 n → PL.𝔼 N) : Prop where
  smooth : ∀ σ, ContDiff ℝ ∞ₛ (Ψ σ)
  supp : ∀ σ, HasCompactSupport (Ψ σ)
  zero : ∀ σ s r ω, Ψ σ ((0,s,r),ω) = 0
  coh : ∀ σ θ : X.K.faces, τ.val ⊆ σ.val → τ.val ⊆ θ.val → ∀ ζ ζ', ‖ζ‖ = ‖ζ'‖ →
    (∀ T ∈ X.coherent N τ, T σ ζ = T θ ζ') → ∀ p, Ψ σ (p,dirOf ζ) = Ψ θ (p,dirOf ζ')
  deriv : ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ z,
    fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀)) z =
      fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ z)+T s₀ σ (X.perpLin τ σ z)
  normal : ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ u ∈ Icc (0:ℝ) 1, ∀ z,
    ∀ w ∈ X.axSub τ τ, ⟪coneFull T Ψ s₀ u σ (X.perpLin τ σ z),fderiv ℝ (st.extMap τ) s₀ w⟫ = 0
  short : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ σ : X.K.faces, τ.val ⊆ σ.val →
    ∀ u ∈ Icc (0:ℝ) 1, ∀ z z', ‖coneFull T Ψ s₀ u σ (X.perpLin τ σ z)-
      coneFull T Ψ s₀ u σ (X.perpLin τ σ z')‖ ≤ c*‖X.perpLin τ σ z-X.perpLin τ σ z'‖
  near : ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ σ : X.K.faces, τ.val ⊂ σ.val → ∃ c > 0,
    ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ X.chart σ '' simplex σ.val, X.perp τ σ y ≠ 0 → ∀ᶠ z in 𝓝 y,
      c*‖X.perp τ σ z-X.perp τ σ y‖ ≤
        ‖coneFull T Ψ s₀ u σ (X.perp τ σ z)-coneFull T Ψ s₀ u σ (X.perp τ σ y)‖
  lower : ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ σ θ : X.K.faces, τ.val ⊆ σ.val → τ.val ⊆ θ.val →
    ∃ c > 0, ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val,
      c*‖((y-X.ctr τ)-X.axPart τ σ (y-X.ctr τ))-((z-X.ctr τ)-X.axPart τ θ (z-X.ctr τ))‖ ≤
        ‖coneFull T Ψ s₀ u σ (X.perp τ σ (X.chart σ y))-
          coneFull T Ψ s₀ u θ (X.perp τ θ (X.chart θ z))‖

/-- Actual parameters at a point. -/
def conePar (τ : X.K.faces) (κ : PL.𝔼 n → ℝ) (χ : ℕ → ℝ → ℝ) (m : ℕ) (σ : X.K.faces) (y : PL.𝔼 n) :
    ConePar n := (orthWeight X τ κ χ m σ y,X.foot τ σ y,‖X.perp τ σ y‖)

/-- The conical perturbation, before restriction to proper cofaces. -/
def conePre (τ : X.K.faces) (κ : PL.𝔼 n → ℝ) (χ : ℕ → ℝ → ℝ)
    (Ψ : X.K.faces → ConePar n × PL.𝔼 n → PL.𝔼 N) (m : ℕ) (σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 N :=
  coneVal (Ψ σ) (conePar τ κ χ m σ y) (X.perp τ σ y)

open Classical in
/-- The conical perturbation. -/
def coneMap (τ : X.K.faces) (κ : PL.𝔼 n → ℝ) (χ : ℕ → ℝ → ℝ)
    (Ψ : X.K.faces → ConePar n × PL.𝔼 n → PL.𝔼 N) (m : ℕ) (σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 N :=
  if τ.val ⊂ σ.val then conePre τ κ χ Ψ m σ y else 0

variable {st}
variable {T : PL.𝔼 n → X.Fam N} {C : Set (PL.𝔼 n)} {Ψ : X.K.faces → ConePar n × PL.𝔼 n → PL.𝔼 N}
  {κ : PL.𝔼 n → ℝ} {χ : ℕ → ℝ → ℝ} {L Λ : ℕ → ℝ}

theorem coneMap_coface (h : τ.val ⊂ σ.val) (m : ℕ) :
    (coneMap τ κ χ Ψ m σ : PL.𝔼 n → PL.𝔼 N) = conePre τ κ χ Ψ m σ := by
  ext1 y; exact if_pos h

theorem coneMap_off (h : ¬τ.val ⊂ σ.val) (m : ℕ) (y : PL.𝔼 n) :
    (coneMap τ κ χ Ψ m σ y : PL.𝔼 N) = 0 := if_neg h

theorem coneMap_face (h : τ.val ⊆ σ.val) (m : ℕ) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) :
    (coneMap τ κ χ Ψ m σ (X.chart σ x) : PL.𝔼 N) = conePre τ κ χ Ψ m σ (X.chart σ x) := by
  by_cases h1 : τ.val ⊂ σ.val
  · rw [coneMap_coface h1]
  · rw [coneMap_off h1]
    have h2 : σ.val ⊆ τ.val := by by_contra h3; exact h1 ⟨h,h3⟩
    have h3 : X.perp τ σ (X.chart σ x) = 0 := perp_axis (simplex_mono h2 hx)
    unfold conePre; rw [h3,coneVal_zero]

/-- A common constant for all the profiles. -/
theorem ConeFam.exists_const (F : st.ConeFam τ T C Ψ) : ∃ M, ∀ σ, Profile (Ψ σ) M := by
  have h (σ : X.K.faces) := exists_profile (F.smooth σ) (F.supp σ)
  choose M hM using h
  exact ⟨∑ σ,M σ,fun σ => (hM σ).mono
    (Finset.single_le_sum (f := M) (fun i _ => (hM i).nonneg) (Finset.mem_univ σ))⟩

theorem conePar_dist_foot (u : ℝ) (s s₀ : PL.𝔼 n) {r δ : ℝ} (h1 : ‖s-s₀‖ ≤ δ) (h2 : |r| ≤ δ) :
    ‖((u,s,r) : ConePar n)-(u,s₀,0)‖ ≤ δ := by
  have hδ := (norm_nonneg _).trans h1
  rw [Prod.mk_sub_mk,Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_mk,Prod.norm_mk,norm_zero,
    Real.norm_eq_abs]
  exact max_le hδ (max_le h1 h2)

theorem conePar_dist (u : ℝ) (y p : PL.𝔼 n) :
    ‖((u,X.foot τ σ y,‖X.perp τ σ y‖) : ConePar n)-(u,X.foot τ σ p,‖X.perp τ σ p‖)‖ ≤ ‖y-p‖ := by
  rw [Prod.mk_sub_mk,Prod.mk_sub_mk,sub_self,Prod.norm_mk,Prod.norm_mk,norm_zero,Real.norm_eq_abs]
  exact max_le (norm_nonneg _) (max_le (foot_lip y p)
    ((abs_norm_sub_norm_le _ _).trans (perp_lip y p)))

theorem conePar_dist_weight (u u' : ℝ) (s : PL.𝔼 n) (r : ℝ) :
    ‖((u,s,r) : ConePar n)-(u',s,r)‖ = |u-u'| := by
  rw [Prod.mk_sub_mk,Prod.mk_sub_mk,sub_self,sub_self,Prod.norm_mk,Prod.norm_mk,norm_zero,norm_zero,
    max_self,Real.norm_eq_abs,max_eq_left (abs_nonneg _)]

/-- One face: comparison with the frozen map. -/
theorem cone_local {M : ℝ} (hM : Profile (Ψ σ) M) (u : ℝ) {s₀ : PL.𝔼 n} {δ δ' : ℝ} {y p : PL.𝔼 n}
    (h1 : ‖X.foot τ σ y-s₀‖ ≤ δ) (h2 : ‖X.perp τ σ y‖ ≤ δ) (h3 : ‖X.perp τ σ p‖ ≤ δ') :
    ‖(coneVal (Ψ σ) (u,X.foot τ σ y,‖X.perp τ σ y‖) (X.perp τ σ y)-
        coneVal (Ψ σ) (u,X.foot τ σ p,‖X.perp τ σ p‖) (X.perp τ σ p))-
      (coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ y)-coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ p))‖ ≤
        M*(3*δ+δ')*‖y-p‖ := by
  refine (coneVal_freeze hM _ _ _ _ _).trans ?_
  have hδ := (norm_nonneg _).trans h1
  have hδ' := (norm_nonneg _).trans h3
  have a1 := conePar_dist_foot u (X.foot τ σ y) s₀ (r := ‖X.perp τ σ y‖) h1
    (by rwa [abs_of_nonneg (norm_nonneg _)])
  have a2 := conePar_dist (X := X) (τ := τ) (σ := σ) u y p
  have a3 := perp_lip (X := X) (τ := τ) (σ := σ) y p
  have b1 : 3*‖((u,X.foot τ σ y,‖X.perp τ σ y‖) : ConePar n)-(u,s₀,0)‖*‖X.perp τ σ y-X.perp τ σ p‖ ≤
      3*δ*‖y-p‖ := mul_le_mul (by linarith) a3 (norm_nonneg _) (by linarith)
  have b2 := mul_le_mul h3 a2 (norm_nonneg _) hδ'
  refine (mul_le_mul_of_nonneg_left (add_le_add b1 b2) hM.nonneg).trans (le_of_eq (by ring))

theorem foot_near (h : τ.val ⊆ σ.val) {s₀ : PL.𝔼 n} (hp : s₀ ∈ X.axPlane τ)
    (hb : X.axPt τ s₀ ∈ simplex τ.val) {y : PL.𝔼 n} {δ : ℝ}
    (hy : dist y (X.chart σ (X.axPt τ s₀)) < δ) :
    ‖X.foot τ σ y-s₀‖ ≤ δ ∧ ‖X.perp τ σ y‖ ≤ δ := by
  rw [dist_eq_norm] at hy
  have h1 := foot_lip (X := X) (τ := τ) (σ := σ) y (X.chart σ (X.axPt τ s₀))
  have h2 := perp_lip (X := X) (τ := τ) (σ := σ) y (X.chart σ (X.axPt τ s₀))
  rw [foot_axis h hb,chart_axPt hp] at h1
  rw [perp_axis hb,sub_zero] at h2
  exact ⟨h1.trans hy.le,h2.trans hy.le⟩

/-- Two faces: comparison with the frozen maps. -/
theorem ConeFam.pair (F : st.ConeFam τ T C Ψ) {s₀ : PL.𝔼 n} (hp : s₀ ∈ X.axPlane τ)
    (hb : X.axPt τ s₀ ∈ simplex τ.val) {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε)
    (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) :
    ∃ δ > 0, ∃ ε' > 0, ∀ y z d u u', dist y (X.chart σ (X.axPt τ s₀)) < δ →
      dist z (X.chart θ (X.axPt τ s₀)) < δ → 0 ≤ d → d < δ → st.Link τ K d σ θ y z →
      ‖X.perp τ θ z‖*|u-u'| ≤ ε'*d →
      ‖(coneVal (Ψ σ) (u,X.foot τ σ y,‖X.perp τ σ y‖) (X.perp τ σ y)-
          coneVal (Ψ θ) (u',X.foot τ θ z,‖X.perp τ θ z‖) (X.perp τ θ z))-
        (coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ y)-coneVal (Ψ θ) (u,s₀,0) (X.perp τ θ z))‖ ≤ ε*d := by
  obtain ⟨M,hM⟩ := F.exists_const
  have hM0 := (hM σ).nonneg
  let B := M*(4+K)*K+1
  have hB : 0 < B := by positivity
  let δ := ε/(2*B)
  have hδ : 0 < δ := by positivity
  have hδe : M*(3*δ+(1+K)*δ)*K ≤ ε/2 := by
    have : δ*B = ε/2 := by simp only [δ]; field_simp
    have e : M*(3*δ+(1+K)*δ)*K = δ*(M*(4+K)*K) := by ring
    rw [e,← this]
    exact mul_le_mul_of_nonneg_left (by simp only [B]; linarith) hδ.le
  refine ⟨δ,hδ,ε/(2*(M+1)),by positivity,fun y z d u u' hy hz hd0 hd hl hu => ?_⟩
  obtain ⟨p,q,l1,l2,l3,l4,-⟩ := hl
  obtain ⟨a1,a2⟩ := foot_near h1 hp hb hy
  obtain ⟨a3,a4⟩ := foot_near h2 hp hb hz
  have hyp : ‖y-p‖ ≤ K*d := by linarith [norm_nonneg (q-z)]
  have hzq : ‖z-q‖ ≤ K*d := by rw [norm_sub_rev]; linarith [norm_nonneg (y-p)]
  have hpr : ‖X.perp τ σ p‖ ≤ (1+K)*δ := by
    have := perp_lip (X := X) (τ := τ) (σ := σ) y p
    have h3 := norm_sub_norm_le (X.perp τ σ p) (X.perp τ σ y)
    rw [norm_sub_rev] at h3
    have h4 : K*d ≤ K*δ := mul_le_mul_of_nonneg_left hd.le hK.le
    linarith
  have hcoh (p₁ : ConePar n) :
      coneVal (Ψ σ) p₁ (X.perp τ σ p) = coneVal (Ψ θ) p₁ (X.perp τ θ q) := by
    unfold coneVal
    rw [l3,F.coh σ θ h1 h2 _ _ l3 l4 p₁]
  have b1 := cone_local (hM σ) u a1 a2 hpr
  have b2 := cone_local (hM θ) u a3 a4 (l3 ▸ hpr)
  have b3 : ‖coneVal (Ψ θ) (u,X.foot τ θ z,‖X.perp τ θ z‖) (X.perp τ θ z)-
      coneVal (Ψ θ) (u',X.foot τ θ z,‖X.perp τ θ z‖) (X.perp τ θ z)‖ ≤ ε/2*d := by
    refine (coneVal_param (hM θ) _ _ _).trans ?_
    rw [conePar_dist_weight]
    refine (mul_le_mul_of_nonneg_left hu hM0).trans ?_
    have : M*(ε/(2*(M+1))*d) = M/(M+1)*(ε/2*d) := by field_simp
    rw [this]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by linarith)]; linarith
  have e1 : coneVal (Ψ σ) (u,X.foot τ σ p,‖X.perp τ σ p‖) (X.perp τ σ p) =
      coneVal (Ψ θ) (u,X.foot τ θ q,‖X.perp τ θ q‖) (X.perp τ θ q) := by rw [hcoh,l2,l3]
  rw [e1,hcoh] at b1
  have hsum : M*(3*δ+(1+K)*δ)*‖y-p‖+M*(3*δ+(1+K)*δ)*‖z-q‖ ≤ ε/2*d := by
    have h5 : ‖y-p‖+‖z-q‖ ≤ K*d := by rw [norm_sub_rev z q]; exact l1
    calc _ = M*(3*δ+(1+K)*δ)*(‖y-p‖+‖z-q‖) := by ring
      _ ≤ M*(3*δ+(1+K)*δ)*(K*d) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = M*(3*δ+(1+K)*δ)*K*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδe hd0
  set A := coneVal (Ψ σ) (u,X.foot τ σ y,‖X.perp τ σ y‖) (X.perp τ σ y)
  set A₀ := coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ y)
  set B' := coneVal (Ψ θ) (u',X.foot τ θ z,‖X.perp τ θ z‖) (X.perp τ θ z)
  set B₁ := coneVal (Ψ θ) (u,X.foot τ θ z,‖X.perp τ θ z‖) (X.perp τ θ z)
  set B₀ := coneVal (Ψ θ) (u,s₀,0) (X.perp τ θ z)
  set Q := coneVal (Ψ θ) (u,X.foot τ θ q,‖X.perp τ θ q‖) (X.perp τ θ q)
  set Q₀ := coneVal (Ψ θ) (u,s₀,0) (X.perp τ θ q)
  have e : (A-B')-(A₀-B₀) = ((A-Q)-(A₀-Q₀))-((B₁-Q)-(B₀-Q₀))+(B₁-B') := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le ((A-Q)-(A₀-Q₀)) ((B₁-Q)-(B₀-Q₀))
  linarith

theorem conePar_smooth (O : OrthCut κ χ L Λ) (hκ : ContDiff ℝ ∞ₛ κ)
    (hΨ : ∀ σ, ContDiff ℝ ∞ₛ (Ψ σ)) (m : ℕ) (σ : X.K.faces) {y : PL.𝔼 n}
    (hy : X.perp τ σ y ≠ 0) :
    ContDiffAt ℝ ∞ₛ (conePre τ κ χ Ψ m σ : PL.𝔼 n → PL.𝔼 N) y := by
  have h1 : ContDiffAt ℝ ∞ₛ (fun z => ‖X.perp τ σ z‖) y :=
    (contDiffAt_norm ℝ hy).comp y perp_contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ₛ (fun z => dirOf (X.perp τ σ z)) y :=
    (h1.inv (norm_ne_zero_iff.mpr hy)).smul perp_contDiff.contDiffAt
  have h3 : ContDiffAt ℝ ∞ₛ (fun z => conePar τ κ χ m σ z) y :=
    (weight_smooth O hκ m σ).contDiffAt.prodMk (foot_contDiff.contDiffAt.prodMk h1)
  exact h1.smul ((hΨ σ).contDiffAt.comp y (h3.prodMk h2))

/-- Near a point off the axis the perturbation is close to the frozen one, with
the weight of this point. -/
theorem ConeFam.germ (F : st.ConeFam τ T C Ψ) (O : OrthCut κ χ L Λ) (hκ : ContDiff ℝ ∞ₛ κ)
    {s₀ : PL.𝔼 n} (hp : s₀ ∈ X.axPlane τ) (hb : X.axPt τ s₀ ∈ simplex τ.val) {ε : ℝ} (hε : 0 < ε)
    (h : τ.val ⊆ σ.val) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ y, dist y (X.chart σ (X.axPt τ s₀)) < δ →
      ∃ u ∈ Icc (0:ℝ) 1, ∀ᶠ z in 𝓝 y,
        ‖(conePre τ κ χ Ψ m σ z-conePre τ κ χ Ψ m σ y)-
          (coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ z)-coneVal (Ψ σ) (u,s₀,0) (X.perp τ σ y))‖ ≤
            ε*‖z-y‖ := by
  obtain ⟨δ,hδ,ε',hε',k1⟩ := F.pair hp hb one_pos hε h h
  obtain ⟨δ',hδ',k2⟩ := weight_pair (X := X) (τ := τ) O one_pos (half_pos hε')
  refine ⟨min (δ/2) δ',lt_min (half_pos hδ) hδ',k2.mono fun m hm y hy => ?_⟩
  have hy1 := hy.trans_le (min_le_left _ _)
  have hyr := (foot_near h hp hb hy).2
  refine ⟨orthWeight X τ κ χ m σ y,weight_mem O m σ y,?_⟩
  have hc : ContinuousAt (fun z => orthWeight X τ κ χ m σ z) y :=
    (weight_smooth O hκ m σ).continuous.continuousAt
  have h1 : ∀ᶠ z in 𝓝 y, |orthWeight X τ κ χ m σ y-orthWeight X τ κ χ m σ z| < ε'/2 := by
    filter_upwards [Metric.tendsto_nhds.mp hc.tendsto (ε'/2) (half_pos hε')] with z hz
    rwa [dist_comm,Real.dist_eq] at hz
  have h2 : ∀ᶠ z in 𝓝 y, dist z (X.chart σ (X.axPt τ s₀)) < min (δ/2) δ' :=
    (continuous_id.dist continuous_const).continuousAt.eventually_lt_const hy
  filter_upwards [h1,h2] with z z1 z2
  have hzr := (foot_near h hp hb z2).2
  have hzy : ‖y-z‖ < δ := by
    have e1 : y-z = (y-X.chart σ (X.axPt τ s₀))-(z-X.chart σ (X.axPt τ s₀)) := by abel
    rw [e1]
    have h3 := norm_sub_le (y-X.chart σ (X.axPt τ s₀)) (z-X.chart σ (X.axPt τ s₀))
    rw [dist_eq_norm] at hy1
    have z3 := z2.trans_le (min_le_left _ _)
    rw [dist_eq_norm] at z3
    linarith
  have hw : ‖X.perp τ σ z‖*|orthWeight X τ κ χ m σ y-orthWeight X τ κ χ m σ z| ≤ ε'*‖y-z‖ := by
    have hlip := perp_lip (X := X) (τ := τ) (σ := σ) y z
    have hflip := foot_lip (X := X) (τ := τ) (σ := σ) y z
    have hrr := (abs_norm_sub_norm_le (X.perp τ σ y) (X.perp τ σ z)).trans hlip
    rw [abs_le] at hrr
    have hδr : ∀ w, dist w (X.chart σ (X.axPt τ s₀)) < min (δ/2) δ' → ‖X.perp τ σ w‖ < δ' := by
      intro w hw
      have h4 := perp_lip (X := X) (τ := τ) (σ := σ) w (X.chart σ (X.axPt τ s₀))
      rw [perp_axis hb,sub_zero,← dist_eq_norm] at h4
      exact h4.trans_lt (hw.trans_le (min_le_right _ _))
    rcases le_total ‖X.perp τ σ z‖ ‖X.perp τ σ y‖ with h5 | h5
    · have h6 := hm σ σ y z ‖y-z‖ (hδr z z2) (by linarith) (by linarith [hrr.2]) h5
      have : 0 ≤ ε'*‖y-z‖ := by positivity
      linarith
    · have h6 := hm σ σ z y ‖y-z‖ (hδr y hy) (by rw [norm_sub_rev]; linarith) (by linarith [hrr.1]) h5
      rw [abs_sub_comm] at h6
      have h7 : (‖X.perp τ σ z‖-‖X.perp τ σ y‖)*
          |orthWeight X τ κ χ m σ y-orthWeight X τ κ χ m σ z| ≤ ‖y-z‖*(ε'/2) :=
        mul_le_mul (by linarith [hrr.1]) z1.le (abs_nonneg _) (norm_nonneg _)
      calc _ = ‖X.perp τ σ y‖*|orthWeight X τ κ χ m σ y-orthWeight X τ κ χ m σ z|+
          (‖X.perp τ σ z‖-‖X.perp τ σ y‖)*
            |orthWeight X τ κ χ m σ y-orthWeight X τ κ χ m σ z| := by ring
        _ ≤ _ := by linarith
  have h8 := k1 y z ‖y-z‖ _ (orthWeight X τ κ χ m σ z) (hy1.trans (half_lt_self hδ))
    ((z2.trans_le (min_le_left _ _)).trans (half_lt_self hδ)) (norm_nonneg _) hzy (link_self y z) hw
  rw [← norm_neg,norm_sub_rev z y]
  convert h8 using 2
  unfold conePre conePar
  abel

end SkeletonState
end PL

module

public import OpenFaceCoverage
public import MixedGeometry
public import ShortExtension

@[expose] public section

/-! Joins of a short map with the old marks near one admissible point `t₀`
(§§8–9): the exterior mass, localization of the exterior point, coverage of a
fixed ball and the position of the join relative to the map. All constants
depend on `t₀` only. -/

noncomputable section
open Set Metric Topology MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
namespace PL

/-- The old marks seen from one admissible point `t₀` with value `z₀`. -/
structure ContactCenter (n N : ℕ) (ι : Type) [Fintype ι] where
  p : ι → PL.𝔼 n
  q : ι → PL.𝔼 N
  t₀ : PL.𝔼 n
  z₀ : PL.𝔼 N
  short : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖
  adm : ∀ i, ‖z₀-q i‖ ≤ ‖t₀-p i‖
  V : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N
  V_eq : ∀ i, ‖z₀-q i‖ = ‖t₀-p i‖ → V (p i-t₀) = q i-z₀
  ell : PL.𝔼 n →L[ℝ] ℝ
  ell_eq : ∀ i, ‖z₀-q i‖ = ‖t₀-p i‖ → ell (p i-t₀) = 1

section General
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] {p : ι → E} {q : ι → F} {f : E → F}

theorem MarkedJoin.sum_some (J : MarkedJoin p q f) :
    ∑ i, J.weight (some i) = 1-J.weight none := by
  have h := J.total
  rw [Fintype.sum_option] at h
  linarith

theorem MarkedJoin.point_sub (J : MarkedJoin p q f) (a : E) :
    J.point-a = J.weight none • (J.y-a)+∑ i, J.weight (some i) • (p i-a) := by
  have h := J.sum_some
  simp only [MarkedJoin.point,barycenter,Fintype.sum_option,MarkedJoin.source,smul_sub,
    Finset.sum_sub_distrib,← Finset.sum_smul,h,sub_smul,one_smul]
  abel

theorem MarkedJoin.image_sub (J : MarkedJoin p q f) (a : F) :
    J.image-a = J.weight none • (f J.y-a)+∑ i, J.weight (some i) • (q i-a) := by
  have h := J.sum_some
  simp only [MarkedJoin.image,barycenter,Fintype.sum_option,MarkedJoin.target,smul_sub,
    Finset.sum_sub_distrib,← Finset.sum_smul,h,sub_smul,one_smul]
  abel

/-- A join is short relative to every rigid combination of marks. -/
theorem MarkedJoin.short_marks (J : MarkedJoin p q f) (hm : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1)
    (hr : ∀ i j, 0 < b i → 0 < b j → ‖p i-p j‖ = ‖q i-q j‖) :
    ‖J.image-∑ i, b i • q i‖ ≤ ‖J.point-∑ i, b i • p i‖ := by
  have h := supported_join_identity J.weight b J.source p J.target q J.total hs J.nonneg hb
    J.internal_exact hr
  have h0 : 0 ≤ ∑ i, ∑ j, J.weight i*b j*(‖J.source i-p j‖^2-‖J.target i-q j‖^2) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    refine mul_nonneg (mul_nonneg (J.nonneg i) (hb j)) (sub_nonneg.mpr ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    cases i with
    | none => exact J.admissible j
    | some i => exact hm i j
  rw [← h] at h0
  change 0 ≤ ‖J.point-∑ i, b i • p i‖^2-‖J.image-∑ i, b i • q i‖^2 at h0
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem MarkedJoin.short_mark (J : MarkedJoin p q f) (hm : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖) (i : ι) :
    ‖J.image-q i‖ ≤ ‖J.point-p i‖ := by
  classical
  have h := J.short_marks hm (fun j => if j = i then 1 else 0) (fun j => by split_ifs <;> norm_num)
    (by simp) (fun j k hj hk => by
      have h1 : j = i := by by_contra h; simp [h] at hj
      have h2 : k = i := by by_contra h; simp [h] at hk
      rw [h1,h2]; simp)
  simpa using h

/-- Comparison of a join with an admissible point of another map. -/
theorem MarkedJoin.exterior_bound (J : MarkedJoin p q f) (t : E) (z : F)
    (ha : ∀ i, ‖z-q i‖ ≤ ‖t-p i‖) :
    J.weight none*(‖J.y-t‖^2-‖f J.y-z‖^2) ≤ ‖J.point-t‖^2-‖J.image-z‖^2 := by
  have h := supported_join_identity J.weight (fun _ : Unit => (1:ℝ)) J.source (fun _ => t) J.target
    (fun _ => z) J.total (by simp) J.nonneg (by simp) J.internal_exact (by simp)
  have h1 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => t) = t := by simp [barycenter]
  have h2 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => z) = z := by simp [barycenter]
  rw [h1,h2] at h
  change ‖J.point-t‖^2-‖J.image-z‖^2 = _ at h
  rw [h,Fintype.sum_option]
  simp only [Finset.univ_unique,Finset.sum_singleton,mul_one]
  have h3 : 0 ≤ ∑ i, J.weight (some i)*(‖J.source (some i)-t‖^2-‖J.target (some i)-z‖^2) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (J.nonneg _) (sub_nonneg.mpr ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖q i-z‖ ≤ ‖p i-t‖
    rw [norm_sub_rev,norm_sub_rev (p i)]
    exact ha i
  change J.weight none*(‖J.y-t‖^2-‖f J.y-z‖^2) ≤ J.weight none*(‖J.y-t‖^2-‖f J.y-z‖^2)+_
  linarith

end General

namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι] (Z : ContactCenter n N ι)

/-- Active old marks. -/
def Act (i : ι) : Prop := ‖Z.z₀-Z.q i‖ = ‖Z.t₀-Z.p i‖

theorem rigid {i j : ι} (hi : Z.Act i) (hj : Z.Act j) : ‖Z.p i-Z.p j‖ = ‖Z.q i-Z.q j‖ := by
  have h1 : Z.p i-Z.p j = (Z.p i-Z.t₀)-(Z.p j-Z.t₀) := by abel
  have h2 : Z.q i-Z.q j = (Z.q i-Z.z₀)-(Z.q j-Z.z₀) := by abel
  rw [h1,h2,← Z.V_eq i hi,← Z.V_eq j hj,← map_sub,Z.V.norm_map]

/-- Radius and accuracy at which only the marks active at `t₀` matter. -/
structure Radius (ρ e : ℝ) : Prop where
  pos : 0 < ρ
  epos : 0 < e
  ell_small : ∀ y ∈ ball Z.t₀ ρ, |Z.ell (y-Z.t₀)| ≤ 1/4
  inactive : ∀ i, ¬ Z.Act i → ∀ y ∈ ball Z.t₀ ρ, ∀ Y, ‖Y-Z.z₀‖ ≤ ‖y-Z.t₀‖+e →
    ‖Y-Z.q i‖ < ‖y-Z.p i‖

theorem Radius.mono {Z : ContactCenter n N ι} {ρ e ρ' e' : ℝ} (h : Z.Radius ρ e) (h0 : 0 < ρ')
    (h1 : ρ' ≤ ρ) (h2 : 0 < e') (h3 : e' ≤ e) : Z.Radius ρ' e' :=
  ⟨h0,h2,fun y hy => h.ell_small y (ball_subset_ball h1 hy),fun i hi y hy Y hY =>
    h.inactive i hi y (ball_subset_ball h1 hy) Y (hY.trans (by linarith))⟩

theorem exists_radius : ∃ ρ e : ℝ, Z.Radius ρ e := by
  classical
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ y ∈ ball Z.t₀ ρ, |Z.ell (y-Z.t₀)| ≤ 1/4 := by
    have h : 0 < 1/(4*(‖Z.ell‖+1)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT h] with ρ hρ y hy
    have h2 := Z.ell.le_opNorm (y-Z.t₀)
    rw [mem_ball,dist_eq_norm] at hy
    have h3 : ‖Z.ell‖*‖y-Z.t₀‖ ≤ (‖Z.ell‖+1)*(1/(4*(‖Z.ell‖+1))) :=
      mul_le_mul (by linarith) (hy.trans hρ.2).le (norm_nonneg _) (by positivity)
    have h4 : (‖Z.ell‖+1)*(1/(4*(‖Z.ell‖+1))) = 1/4 := by
      have : ‖Z.ell‖+1 ≠ 0 := by positivity
      field_simp
    rw [← Real.norm_eq_abs]
    linarith
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, ¬ Z.Act i → ∀ y ∈ ball Z.t₀ ρ, ∀ Y,
      ‖Y-Z.z₀‖ ≤ ‖y-Z.t₀‖+ρ → ‖Y-Z.q i‖ < ‖y-Z.p i‖ := by
    apply eventually_all.mpr
    intro i
    by_cases hi : Z.Act i
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have hlt : ‖Z.z₀-Z.q i‖ < ‖Z.t₀-Z.p i‖ := lt_of_le_of_ne (Z.adm i) hi
    have h : 0 < (‖Z.t₀-Z.p i‖-‖Z.z₀-Z.q i‖)/3 := by linarith
    filter_upwards [Ioo_mem_nhdsGT h] with ρ hρ _ y hy Y hY
    rw [mem_ball,dist_eq_norm] at hy
    have h3 : ‖Y-Z.q i‖ ≤ ‖Y-Z.z₀‖+‖Z.z₀-Z.q i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 : ‖Z.t₀-Z.p i‖ ≤ ‖Z.t₀-y‖+‖y-Z.p i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev Z.t₀ y] at h4
    linarith [hρ.2]
  obtain ⟨ρ,⟨h3,h4⟩,h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨ρ,ρ,h5,h5,h3,h4⟩

/-- A map which is short on a ball and close to a strictly short one. -/
structure Near (ρ c e : ℝ) (f : PL.𝔼 n → PL.𝔼 N) : Prop where
  lip : ∀ y ∈ ball Z.t₀ ρ, ∀ y' ∈ ball Z.t₀ ρ, ‖f y-f y'‖ ≤ ‖y-y'‖
  value : ∀ y ∈ ball Z.t₀ ρ, ‖f y-Z.z₀‖ ≤ c*‖y-Z.t₀‖+e

variable {Z} {ρ c e : ℝ} {f : PL.𝔼 n → PL.𝔼 N}

theorem Near.mono (h : Z.Near ρ c e f) {ρ' e' : ℝ} (h1 : ρ' ≤ ρ) (h2 : e ≤ e') :
    Z.Near ρ' c e' f :=
  ⟨fun y hy y' hy' => h.lip y (ball_subset_ball h1 hy) y' (ball_subset_ball h1 hy'),
    fun y hy => (h.value y (ball_subset_ball h1 hy)).trans (by linarith)⟩

/-- A value close to that of a strictly short map. -/
theorem value_le (hc : c ≤ 1) {y : PL.𝔼 n} {Y : PL.𝔼 N} (h : ‖Y-Z.z₀‖ ≤ c*‖y-Z.t₀‖+e) :
    ‖Y-Z.z₀‖ ≤ ‖y-Z.t₀‖+e :=
  h.trans (by nlinarith [norm_nonneg (y-Z.t₀)])

/-- Marks active at nearby points are active at `t₀`. -/
theorem act_of (hR : Z.Radius ρ e) (hc : c ≤ 1) {y : PL.𝔼 n}
    (hy : y ∈ ball Z.t₀ ρ) (h : ‖f y-Z.z₀‖ ≤ c*‖y-Z.t₀‖+e) {i : ι} (hi : ‖f y-Z.q i‖ = ‖y-Z.p i‖) : Z.Act i := by
  by_contra hn
  exact (hR.inactive i hn y hy _ (value_le hc h)).ne hi

theorem act_weight (hR : Z.Radius ρ e) (hc : c ≤ 1)
    (J : MarkedJoin Z.p Z.q f) (hy : J.y ∈ ball Z.t₀ ρ) (h : ‖f J.y-Z.z₀‖ ≤ c*‖J.y-Z.t₀‖+e)
    {i : ι} (hi : 0 < J.weight (some i)) :
    Z.Act i := act_of hR hc hy h (J.contact i hi)

/-- The exterior mass is determined by the functional. -/
theorem mass (hR : Z.Radius ρ e) (hc : c ≤ 1)
    (J : MarkedJoin Z.p Z.q f) (hy : J.y ∈ ball Z.t₀ ρ) (h : ‖f J.y-Z.z₀‖ ≤ c*‖J.y-Z.t₀‖+e) :
    J.weight none*(1-Z.ell (J.y-Z.t₀)) = 1-Z.ell (J.point-Z.t₀) := by
  have h1 := congrArg Z.ell (J.point_sub Z.t₀)
  rw [map_add,map_smul,map_sum] at h1
  have h2 : ∑ i, Z.ell (J.weight (some i) • (Z.p i-Z.t₀)) = 1-J.weight none := by
    rw [← J.sum_some]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    rcases (J.nonneg (some i)).eq_or_lt with h0 | h0
    · rw [← h0,zero_mul]
    · rw [Z.ell_eq i (act_weight hR hc J hy h h0),mul_one]
  rw [h2,smul_eq_mul] at h1
  rw [h1]; ring

theorem mass_half (hR : Z.Radius ρ e) (hc : c ≤ 1)
    (J : MarkedJoin Z.p Z.q f) (hy : J.y ∈ ball Z.t₀ ρ) (h : ‖f J.y-Z.z₀‖ ≤ c*‖J.y-Z.t₀‖+e)
    (hx : J.point ∈ ball Z.t₀ ρ) :
    1/2 ≤ J.weight none := by
  have h1 := mass hR hc J hy h
  have h2 := abs_le.mp (hR.ell_small _ hy)
  have h3 := abs_le.mp (hR.ell_small _ hx)
  by_contra hlt
  push_neg at hlt
  nlinarith [J.nonneg none]

/-- The exterior point is close to `t₀` when the joined point is. -/
theorem localize (hR : Z.Radius ρ e) (hc0 : 0 ≤ c) (hc : c < 1)
    (J : MarkedJoin Z.p Z.q f) (hy : J.y ∈ ball Z.t₀ ρ) (h : ‖f J.y-Z.z₀‖ ≤ c*‖J.y-Z.t₀‖+e) {ρ' : ℝ} (hρ' : 0 < ρ') (hle : ρ' ≤ ρ)
    (he : e ≤ (1-c)*ρ'/2) (hx : ‖J.point-Z.t₀‖ ≤ ρ'*(1-c)/2) : ‖J.y-Z.t₀‖ < ρ' := by
  have hxb : J.point ∈ ball Z.t₀ ρ := by
    rw [mem_ball,dist_eq_norm]; nlinarith
  have h1 := J.exterior_bound Z.t₀ Z.z₀ Z.adm
  have h2 := mass_half hR hc.le J hy h hxb
  have h3 := h
  by_contra hn
  push_neg at hn
  set d := ‖J.y-Z.t₀‖
  have h4 : ‖f J.y-Z.z₀‖ ≤ (1+c)/2*d := by nlinarith
  have h5 : ‖f J.y-Z.z₀‖^2 ≤ ((1+c)/2*d)^2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  have h6 : ‖J.point-Z.t₀‖^2 ≤ (ρ'*(1-c)/2)^2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hd : ρ'^2 ≤ d^2 := pow_le_pow_left₀ hρ'.le hn 2
  have h7 : (1-((1+c)/2)^2)*d^2 ≤ d^2-‖f J.y-Z.z₀‖^2 := by nlinarith
  have h8 : (1-c)/2 ≤ 1-((1+c)/2)^2 := by nlinarith
  have h9 : (1-c)/2*d^2 ≤ d^2-‖f J.y-Z.z₀‖^2 := (mul_le_mul_of_nonneg_right h8 (sq_nonneg d)).trans h7
  have h10 : 1/2*((1-c)/2*d^2) ≤ (ρ'*(1-c)/2)^2 := by
    have h11 : 1/2*((1-c)/2*d^2) ≤ J.weight none*(d^2-‖f J.y-Z.z₀‖^2) :=
      mul_le_mul h2 h9 (by nlinarith [sq_nonneg d]) (J.nonneg none)
    nlinarith [sq_nonneg ‖J.image-Z.z₀‖]
  have hpos : 0 < (1-c)*ρ'^2 := by nlinarith [sq_pos_of_pos hρ']
  have h12 : (1-c)*ρ'^2 ≤ (1-c)*d^2 := mul_le_mul_of_nonneg_left hd (by linarith)
  have h13 : (ρ'*(1-c)/2)^2 = (1-c)*((1-c)*ρ'^2)/4 := by ring
  rw [h13] at h10
  -- strict at `c = 0` as well
  have h14 : (1-c)*((1-c)*ρ'^2)/4 ≤ (1-c)*ρ'^2/4 := by nlinarith
  have h15 : 1/2*((1-c)/2*d^2) = (1-c)*d^2/4 := by ring
  rw [h15] at h10
  have h16 : (1-c)*d^2 ≤ (1-c)*((1-c)*ρ'^2) := by linarith
  rcases hc0.eq_or_lt with h0 | h0
  · -- `c = 0`: the exterior term is strictly positive
    subst h0
    have h17 : 1/2*(3/4*d^2) ≤ (ρ'*(1-0)/2)^2 := by
      have h18 : 3/4*d^2 ≤ d^2-‖f J.y-Z.z₀‖^2 := by nlinarith
      have h19 : 1/2*(3/4*d^2) ≤ J.weight none*(d^2-‖f J.y-Z.z₀‖^2) :=
        mul_le_mul h2 h18 (by positivity) (J.nonneg none)
      nlinarith [sq_nonneg ‖J.image-Z.z₀‖]
    nlinarith
  · nlinarith

/-- A direction in which all active marks become strictly inactive. -/
theorem exists_descent (A : PL.𝔼 n →L[ℝ] PL.𝔼 N) (hA : ‖A‖ < 1) :
    ∃ v : PL.𝔼 n, ∀ i, Z.Act i → ⟪v,Z.p i-Z.t₀⟫-⟪A v,Z.q i-Z.z₀⟫ = -1 := by
  let T : PL.𝔼 n →L[ℝ] PL.𝔼 n := ContinuousLinearMap.adjoint Z.V.toContinuousLinearMap ∘L A
  let D : PL.𝔼 n →ₗ[ℝ] PL.𝔼 n := LinearMap.id-T.toLinearMap
  have hT (x : PL.𝔼 n) : ⟪T x,x⟫ ≤ ‖A‖*‖x‖^2 := by
    change ⟪ContinuousLinearMap.adjoint Z.V.toContinuousLinearMap (A x),x⟫ ≤ _
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 := real_inner_le_norm (A x) (Z.V.toContinuousLinearMap x)
    have h2 : ‖Z.V.toContinuousLinearMap x‖ = ‖x‖ := Z.V.norm_map x
    rw [h2] at h1
    nlinarith [A.le_opNorm x,norm_nonneg x]
  have hD : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have h1 : x = T x := sub_eq_zero.mp hx
    have h2 := hT x
    rw [← h1,real_inner_self_eq_norm_sq] at h2
    by_contra hne
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]
  have hDs := LinearMap.injective_iff_surjective.mp hD
  obtain ⟨v,hv⟩ := hDs (-(InnerProductSpace.toDual ℝ (PL.𝔼 n)).symm Z.ell)
  refine ⟨v,fun i hi => ?_⟩
  have h1 : ⟪A v,Z.q i-Z.z₀⟫ = ⟪T v,Z.p i-Z.t₀⟫ := by
    rw [← Z.V_eq i hi]
    change _ = ⟪ContinuousLinearMap.adjoint Z.V.toContinuousLinearMap (A v),_⟫
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  rw [h1,← inner_sub_left]
  have h2 : v-T v = D v := rfl
  rw [h2,hv,inner_neg_left,InnerProductSpace.toDual_symm_apply,Z.ell_eq i hi]

/-- Strictly admissible points accumulate at `t₀`. -/
theorem exists_base (G : PL.𝔼 n → PL.𝔼 N) (hG0 : G Z.t₀ = Z.z₀) (A : PL.𝔼 n →L[ℝ] PL.𝔼 N)
    (hA : ‖A‖ < 1) (hG : HasFDerivAt G A Z.t₀) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b ∈ ball Z.t₀ ρ, ∀ i, ‖G b-Z.q i‖ < ‖b-Z.p i‖ := by
  obtain ⟨v,hv⟩ := Z.exists_descent A hA
  have hline : HasDerivAt (fun τ : ℝ => Z.t₀+τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add Z.t₀
  have hGl : HasDerivAt (fun τ : ℝ => G (Z.t₀+τ • v)) (A v) 0 := by
    have h : HasFDerivAt G A (Z.t₀+(0:ℝ) • v) := by simpa using hG
    exact h.comp_hasDerivAt (0:ℝ) hline
  have h0 : Tendsto (fun τ : ℝ => Z.t₀+τ • v) (𝓝 0) (𝓝 Z.t₀) := by
    have := hline.continuousAt.tendsto
    simpa using this
  have h1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ‖G (Z.t₀+τ • v)-Z.q i‖ < ‖Z.t₀+τ • v-Z.p i‖ := by
    apply eventually_all.mpr
    intro i
    by_cases hi : Z.Act i
    · let g (τ : ℝ) := ‖Z.t₀+τ • v-Z.p i‖^2-‖G (Z.t₀+τ • v)-Z.q i‖^2
      have hg : HasDerivAt g 2 0 := by
        have h2 := (hline.sub_const (Z.p i)).norm_sq
        have h3 := (hGl.sub_const (Z.q i)).norm_sq
        have h4 := h2.sub h3
        refine h4.congr_deriv ?_
        simp only [zero_smul,add_zero,hG0]
        have h5 := hv i hi
        have h6 : Z.t₀-Z.p i = -(Z.p i-Z.t₀) := by abel
        have h7 : Z.z₀-Z.q i = -(Z.q i-Z.z₀) := by abel
        rw [h6,h7,inner_neg_left,inner_neg_left,real_inner_comm,real_inner_comm (A v)]
        linarith
      have hg0 : g 0 = 0 := by
        simp only [g,zero_smul,add_zero,hG0]
        rw [show ‖Z.z₀-Z.q i‖ = ‖Z.t₀-Z.p i‖ from hi,sub_self]
      have h2 := hasDerivAt_iff_tendsto_slope.mp hg
      have h3 : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < slope g 0 τ :=
        (h2.eventually_const_lt (by norm_num)).filter_mono
          (nhdsWithin_mono (0:ℝ) (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
      filter_upwards [h3,self_mem_nhdsWithin] with τ hτ hτ0
      have h4 : ‖G (Z.t₀+τ • v)-Z.q i‖^2 < ‖Z.t₀+τ • v-Z.p i‖^2 := by
        rw [slope_def_field,hg0,sub_zero,sub_zero] at hτ
        replace hτ : 0 < g τ := by
          have h5 := mul_pos hτ (show (0:ℝ) < τ from hτ0)
          rwa [div_mul_cancel₀ _ (ne_of_gt (show (0:ℝ) < τ from hτ0))] at h5
        dsimp only [g] at hτ; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h4
    · have hlt : ‖Z.z₀-Z.q i‖ < ‖Z.t₀-Z.p i‖ := lt_of_le_of_ne (Z.adm i) hi
      have h2 : Tendsto (fun τ : ℝ => ‖G (Z.t₀+τ • v)-Z.q i‖) (𝓝 0) (𝓝 ‖Z.z₀-Z.q i‖) := by
        have := (hGl.continuousAt.tendsto.sub_const (Z.q i)).norm
        simpa [hG0] using this
      have h3 : Tendsto (fun τ : ℝ => ‖Z.t₀+τ • v-Z.p i‖) (𝓝 0) (𝓝 ‖Z.t₀-Z.p i‖) :=
        (h0.sub_const (Z.p i)).norm
      exact (h2.eventually_lt h3 hlt).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ τ : ℝ in 𝓝[>] 0, Z.t₀+τ • v ∈ ball Z.t₀ ρ :=
    (h0.eventually_mem (ball_mem_nhds _ hρ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ,h3,h4⟩ := (h1.and h2).exists
  exact ⟨_,h4,h3⟩

end ContactCenter
end PL

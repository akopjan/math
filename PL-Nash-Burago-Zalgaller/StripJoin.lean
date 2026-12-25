module

public import StripFinal
public import ExteriorSequence
public import JoinCoverage
public import SmoothGlobal

@[expose] public section

/-! Coverage of the strip by joins of the new strip map. The angular term is a
function `v` of the point; the points `x` which are covered lie in a wedge over the
face, described by the barycentric coordinates `β`. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

/-- The value of an affine functional at the point of a join. -/
theorem MarkedJoin.affine_point {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] {p : ι → E} {q : ι → F} {U : E → F}
    (J : MarkedJoin p q U) (β : E →ᵃ[ℝ] ℝ) :
    β J.point = J.weight none*β J.y+∑ i,J.weight (some i)*β (p i) := by
  have h := Finset.map_affineCombination (s := Finset.univ) J.source J.weight J.total β
  rw [Finset.affineCombination_eq_linear_combination _ _ _ J.total,
    Finset.affineCombination_eq_linear_combination _ _ _ J.total,
    Fintype.sum_option (fun i => J.weight i • (⇑β ∘ J.source) i)] at h
  exact h

/-- The height of the point of a join of marks in the plane. -/
theorem MarkedJoin.height_point {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] {p : ι → E} {q : ι → F} {U : E → F}
    (J : MarkedJoin p q U) {ν : E} (hp : ∀ i, ⟪ν,p i⟫ = 0) :
    ⟪ν,J.point⟫ = J.weight none*⟪ν,J.y⟫ := by
  have h : ⟪ν,J.point⟫ = ∑ i,J.weight i*⟪ν,J.source i⟫ := by
    change ⟪ν,∑ i,J.weight i • J.source i⟫ = _
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
  rw [h,Fintype.sum_option]
  have h1 : ∑ i,J.weight (some i)*⟪ν,J.source (some i)⟫ = 0 :=
    Finset.sum_eq_zero fun i _ => by
      change J.weight (some i)*⟪ν,p i⟫ = 0
      rw [hp,mul_zero]
  rw [h1,add_zero]; rfl

namespace StripSetup
variable {d N : ℕ} {ι : Type} [Fintype ι] {X : StripSetup d N ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam T : ℝ} {s : ℕ} {k : Kernel d} {f : X.Family lam T s}

/-- An angular term along the strip. -/
structure Ang (f : X.Family lam T s) (O : Set (PL.𝔼 d)) (am r₀ : ℝ) (v : PL.𝔼 d → H) : Prop where
  smooth : ∀ W ∈ closure O, ContDiffAt ℝ 1 v W
  norm_le : ∀ W ∈ closure O, ‖v W‖ ≤ am
  deriv_le : ∀ W ∈ closure O, ‖fderiv ℝ v W‖ ≤ 1
  lip : ∀ W ∈ f.core ∩ closure O, 0 < ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ r₀ → ∀ W' ∈ f.core ∩ closure O, 0 < ⟪X.ν,W'⟫ →
    ⟪X.ν,W'⟫ ≤ r₀ → ‖⟪X.ν,W⟫ • v W-⟪X.ν,W'⟫ • v W'‖ ≤ X.gap/8*‖W-W'‖

namespace Final
variable {fr : X.Frame H} {O : Set (PL.𝔼 d)} {am Λ r₀ r₁ δ : ℝ} (Z : Final k f fr O am Λ r₀ r₁ δ)

/-- The strip map with the angular term `v`. -/
def Ψ (v : PL.𝔼 d → H) (W : PL.𝔼 d) : PL.𝔼 N := Z.Φ W (⟪X.ν,W⟫ • v W)

/-- The admissible points of the slab. -/
def adm (v : PL.𝔼 d → H) : Set (PL.𝔼 d) :=
  {W | (W ∈ f.core ∩ closure O ∧ 17/20*Z.R ≤ ⟪X.ν,W⟫ ∧ ⟪X.ν,W⟫ ≤ r₀) ∧
    ∀ s, ‖Z.Ψ v W-Z.S.vals s‖ ≤ ‖W-Z.S.pts s‖}

variable {v : PL.𝔼 d → H}

theorem adm_good (hv : Ang f O am r₀ v) {W : PL.𝔼 d} (hW : W ∈ Z.adm v) : W ∈ Z.good :=
  Z.ok_good hW.1.1.1 hW.1.2.1 hW.1.2.2 (hv.norm_le W hW.1.1.2) hW.2

theorem Ψ_deriv (hr₁ : 0 < r₁) (hlam : 32*lam ≤ 1) (hv : Ang f O am r₀ v) {W : PL.𝔼 d} (hW : W ∈ Z.good)
    (hWO : W ∈ closure O) :
    HasStrictFDerivAt (Z.Ψ v)
      (angD (Z.S.fmap Z.R Z.hR Z.hR1) (Z.S.frame fr Z.R Z.hR Z.hR1) X.ν (⟪X.ν,W⟫*Z.a ⟪X.ν,W⟫)
        (Z.a ⟪X.ν,W⟫+⟪X.ν,W⟫*deriv Z.a ⟪X.ν,W⟫) (v W) (fderiv ℝ v W) W) W := by
  obtain ⟨h1,h2,_⟩ := Z.good_core hW
  exact Z.S.Phi_deriv fr (f.sub (Family.core_D h1)) (Z.fmap_smooth h1 h2) (Z.good_inj hlam hW)
    (ampl_smooth hr₁ (Z.core_height h2)) (hv.smooth W hWO)

theorem adm_compact (hr₁ : 0 < r₁) (hlam : 32*lam ≤ 1) (hv : Ang f O am r₀ v) : IsCompact (Z.adm v) := by
  have hB : IsCompact (Z.good ∩ closure O) := Z.good_compact.inter_right isClosed_closure
  have hc : ContinuousOn (Z.Ψ v) (Z.good ∩ closure O) := fun W hW =>
    (Z.Ψ_deriv hr₁ hlam hv hW.1 hW.2).hasFDerivAt.continuousAt.continuousWithinAt
  have h1 : Z.adm v = (Z.good ∩ closure O) ∩
      ⋂ s, {W ∈ Z.good ∩ closure O | ‖Z.Ψ v W-Z.S.vals s‖ ≤ ‖W-Z.S.pts s‖} := by
    ext W; constructor
    · intro h
      have h2 : W ∈ Z.good ∩ closure O := ⟨Z.adm_good hv h,h.1.1.2⟩
      exact ⟨h2,mem_iInter.mpr fun s => ⟨h2,h.2 s⟩⟩
    · intro h
      obtain ⟨h2,h3⟩ := Z.good_core h.1.1
      exact ⟨⟨⟨h2,h.1.2⟩,h3⟩,fun s => (mem_iInter.mp h.2 s).2⟩
  rw [h1]
  exact hB.inter_right (isClosed_iInter fun s => hB.isClosed.isClosed_le
    (hc.sub continuousOn_const).norm (continuousOn_id.sub continuousOn_const).norm)

theorem adm_short (hv : Ang f O am r₀ v) {W W' : PL.𝔼 d} (hW : W ∈ Z.adm v) (hW' : W' ∈ Z.adm v) :
    ‖Z.Ψ v W-Z.Ψ v W'‖ ≤ Z.c₁*‖W-W'‖ := by
  have hg {W} (hW : W ∈ Z.adm v) : ‖⟪X.ν,W⟫ • v W‖ ≤ am*⟪X.ν,W⟫ := by
    have h0 := Z.core_height hW.1.2.1
    rw [norm_smul,Real.norm_of_nonneg h0.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (hv.norm_le W hW.1.1.2) h0.le
  exact Z.pair W hW.1.1.1 hW.1.2.1 hW.1.2.2 W' hW'.1.1.1 hW'.1.2.1 hW'.1.2.2 _ _ (hg hW) (hg hW')
    hW.2 hW'.2 _ le_rfl (hv.lip W hW.1.1 (Z.core_height hW.1.2.1) hW.1.2.2 W' hW'.1.1
      (Z.core_height hW'.1.2.1) hW'.1.2.2)

end Final

set_option maxHeartbeats 1000000 in
/-- Coverage of the wedge over the face by joins with exterior points in the slab. -/
theorem Family.exists_cover (f : X.Family lam T s) (k : Kernel d) (fr : X.Frame H) (hlam : 0 < lam)
    (hlam2 : 32*lam ≤ 1) {am Λ r₀ r₁ : ℝ} (ham0 : 0 ≤ am) (ham1 : am ≤ 1) (hamg : am ≤ X.gap/8)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    {O : Set (PL.𝔼 d)} (hO : IsOpen O) (hAO : X.A ⊆ O) (hOb : O ⊆ ⋃ t ∈ f.cen, ball t.1 (f.ρs t/2))
    {κ : Type*} [Finite κ] (β : κ → PL.𝔼 d →ᵃ[ℝ] ℝ) (hβp : ∀ i j, β i (X.p j) ≥ 0)
    (hβν : ∀ (i) (W : PL.𝔼 d) (r : ℝ), β i (W+r • X.ν) = β i W)
    (hface : ∀ t ∈ X.A, ∃ i, ∀ j, ‖X.F t-X.q j‖ = ‖t-X.p j‖ → β i (X.p j) = 0)
    {Cβ κb : ℝ} (hCβ : ∀ i, ∀ W ∈ f.core, β i W ≤ Cβ) (hκb : 0 ≤ κb) (hκ : Cβ ≤ κb*r₀)
    {b : PL.𝔼 d} (hb : b ∈ X.A) (hbs : ∀ i, ‖X.F b-X.q i‖ < ‖b-X.p i‖) (hbβ : ∀ i, 0 < β i b) :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ Z : Final k f fr O am Λ r₀ r₁ δ, ∀ v : PL.𝔼 d → H, Ang f O am r₀ v →
      ∀ x, 0 < ⟪X.ν,x⟫ → (∀ i, κb*⟪X.ν,x⟫ ≤ β i x) →
        ∃ J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ v), J.y ∈ Z.adm v ∧ 0 < J.weight none ∧ J.point = x := by
  classical
  have := Fintype.ofFinite κ
  have hg := X.gap_pos
  obtain ⟨rf,hrf,hfar⟩ := f.new_far
  have hbν : ⟪X.ν,b⟫ = 0 := X.axis b hb
  have hνν : ⟪X.ν,X.ν⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,X.unit]; norm_num
  have hhb (r : ℝ) : ⟪X.ν,b+r • X.ν⟫ = r := by
    rw [inner_add_right,hbν,inner_smul_right,hνν]; ring
  -- the height of the base point
  obtain ⟨ρb,hρb,⟨⟨q1,q2⟩,q3,q4⟩,q5⟩ : ∃ ρb > 0, (((ρb < r₀ ∧ ρb < rf) ∧ (∀ i, κb*ρb < β i b) ∧
      ∀ i, 3*ρb < ‖b-X.p i‖-‖X.F b-X.q i‖) ∧ b+ρb • X.ν ∈ O) := by
    have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), b+r • X.ν ∈ O := by
      have hc : Continuous fun r : ℝ => b+r • X.ν := by fun_prop
      exact (hc.continuousAt.eventually (hO.mem_nhds (by simpa using hAO hb))).filter_mono nhdsWithin_le_nhds
    have q (a : ℝ) (ha : 0 < a) := small_eventually (fun x => x) continuous_id rfl ha
    have h2 := ((((q _ hr₀).and (q _ hrf)).and
      ((eventually_all.mpr fun i => small_eventually (fun x => κb*x) (by fun_prop) (by simp) (hbβ i)).and
        (eventually_all.mpr fun i => small_eventually (fun x => 3*x) (by fun_prop) (by simp)
          (sub_pos.mpr (hbs i))))).and h1).and self_mem_nhdsWithin
    obtain ⟨r,h3,h4⟩ := h2.exists
    exact ⟨r,h4,h3⟩
  obtain ⟨δ₀,hδ₀,hsmall⟩ := exists_small
    (p := fun x => (4*x^8 < ρb ∧ x^20 < X.gap/8*ρb) ∧ (x < ρb ∧ 23/20*x < r₀)) (by
      exact ((small_eventually (fun x => 4*x^8) (by fun_prop) (by simp) hρb).and
        (small_eventually (fun x => x^20) (by fun_prop) (by simp) (by positivity))).and
        ((small_eventually (fun x => x) continuous_id rfl hρb).and
          (small_eventually (fun x => 23/20*x) (by fun_prop) (by simp) hr₀)))
  refine ⟨δ₀,hδ₀,fun δ hδ Z v hv x hx hxβ => ?_⟩
  obtain ⟨⟨e1,e2⟩,-,-⟩ := hsmall Z.ε Z.S.hε (Z.ε_lt.le.trans hδ)
  obtain ⟨-,e3,e4⟩ := hsmall Z.R Z.hR (Z.R_lt.le.trans hδ)
  have hR := Z.hR
  set K := Z.adm v with hKdef
  let S : Set (PL.𝔼 d) := {x | 0 < ⟪X.ν,x⟫ ∧ ∀ i, κb*⟪X.ν,x⟫ < β i x}
  have hβcomb (i) (x y : PL.𝔼 d) (a b : ℝ) (hab : a+b = 1) : β i (a • x+b • y) = a*β i x+b*β i y := by
    have h := Convex.combo_affine_apply (f := β i) (x := x) (y := y) hab
    simpa [smul_eq_mul] using h
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have h1 : ⟪X.ν,a • x+b • y⟫ = a*⟪X.ν,x⟫+b*⟪X.ν,y⟫ := by
      rw [inner_add_right,inner_smul_right,inner_smul_right]
    rcases ha.eq_or_lt with h0 | h0
    · have hb1 : b = 1 := by linarith
      rw [← h0,hb1,zero_smul,zero_add,one_smul]; exact hy
    · refine ⟨?_,fun i => ?_⟩
      · rw [h1]; have := mul_pos h0 hx.1; have := mul_nonneg hb hy.1.le; linarith
      · rw [h1,hβcomb i x y a b hab]
        have := mul_lt_mul_of_pos_left (hx.2 i) h0
        have := mul_le_mul_of_nonneg_left (hy.2 i).le hb
        linarith
  have hexit (J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ v)) (hJ : J.y ∈ K) (hJS : J.point ∈ S) :
      0 < J.weight none ∧ ⟪X.ν,J.y⟫ < r₀ := by
    have hh := J.height_point Z.S.pts_plane
    have h0 := Z.core_height hJ.1.2.1
    have hw : 0 < J.weight none := by
      refine lt_of_le_of_ne (J.nonneg none) fun h => ?_
      have := hJS.1
      rw [hh,← h,zero_mul] at this
      exact this.false
    refine ⟨hw,?_⟩
    rcases lt_or_ge ⟪X.ν,J.y⟫ (23/20*Z.R) with h | h
    · linarith
    obtain ⟨t,ht,hWt,hout⟩ := Z.out ham0 hJ.1.1.1 hJ.1.2.1 hJ.1.2.2 (hv.norm_le _ hJ.1.1.2)
      (hv.deriv_le _ hJ.1.1.2) hJ.2
    obtain ⟨t',ht',hact⟩ := hout.act
    obtain ⟨i,hi⟩ := hface t' ht'
    have h1 := J.affine_point (β i)
    have h2 : ∑ j,J.weight (some j)*β i (Z.S.pts j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases (J.nonneg (some j)).eq_or_lt with h3 | h3
      · rw [← h3,zero_mul]
      · have h4 := J.contact j h3
        rcases j with j | a
        · change _*β i (X.p j) = 0
          rw [hi j (hact j h4),mul_zero]
        · exact absurd h4 (hout.inactive h a.1 a.2).ne
    rw [h2,add_zero] at h1
    have h3 := hJS.2 i
    rw [h1,hh] at h3
    have h4 : κb*⟪X.ν,J.y⟫ < β i J.y := by
      have : J.weight none*(κb*⟪X.ν,J.y⟫) < J.weight none*β i J.y := by linarith
      exact lt_of_mul_lt_mul_left this hw.le
    have h5 := hCβ i J.y hJ.1.1.1
    by_contra hge
    push_neg at hge
    have := mul_le_mul_of_nonneg_left hge hκb
    linarith
  have hloc (J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ v)) (hJ : J.y ∈ K) (hJS : J.point ∈ S) :
      ∃ V : Set (PL.𝔼 d), IsOpen V ∧ J.point ∈ V ∧
        ∀ x ∈ S ∩ V, ∃ L : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ v), L.y ∈ K ∧ L.point = x := by
    obtain ⟨hw,htop⟩ := hexit J hJ hJS
    have h0 := Z.core_height hJ.1.2.1
    obtain ⟨t,ht,hWt,hout⟩ := Z.out ham0 hJ.1.1.1 hJ.1.2.1 hJ.1.2.2 (hv.norm_le _ hJ.1.1.2)
      (hv.deriv_le _ hJ.1.1.2) hJ.2
    have hhigh := hout.high
    have hJO : J.y ∈ O := by
      refine Z.near _ hJ.1.1.1 hJ.1.2.1 hJ.1.2.2 (⟪X.ν,J.y⟫ • v J.y) ?_ hJ.2
      rw [norm_smul,Real.norm_of_nonneg h0.le,mul_comm]
      exact mul_le_mul_of_nonneg_right (hv.norm_le _ hJ.1.1.2) h0.le
    have hU : O ∩ {W | 17/20*Z.R < ⟪X.ν,W⟫ ∧ ⟪X.ν,W⟫ < r₀} ∈ 𝓝 J.y := by
      have hcν : Continuous fun W : PL.𝔼 d => ⟪X.ν,W⟫ := continuous_const.inner continuous_id
      refine (hO.inter ((isOpen_lt continuous_const hcν).inter
        (isOpen_lt hcν continuous_const))).mem_nhds ⟨hJO,?_,htop⟩
      change 17/20*Z.R < ⟪X.ν,J.y⟫
      linarith
    obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hU
    let ell : PL.𝔼 d →ₗ[ℝ] ℝ := ((-1)/⟪X.ν,J.y⟫) • (innerSL ℝ X.ν).toLinearMap
    obtain ⟨e,he,h1⟩ := J.smooth_local_exists_rigid hw _
      (Z.Ψ_deriv hr₁ hlam2 hv (Z.adm_good hv hJ) hJ.1.1.2) (opNorm_lt_one_of_strict _ hout.point.short)
      (fun i j hi hj => hout.point.rigid i j hi hj) ell (fun i _ => by
        change (-1)/⟪X.ν,J.y⟫*⟪X.ν,Z.S.pts i-J.y⟫ = 1
        rw [inner_sub_right,Z.S.pts_plane]; field_simp; ring) K ρ hρ (fun W hW hWa => by
        obtain ⟨p1,p2,p3⟩ := hball hW
        obtain ⟨t',ht',hWt'⟩ := mem_iUnion₂.mp (hOb p1)
        exact ⟨⟨⟨Family.mem_core ht' (ball_subset_closedBall hWt'),subset_closure p1⟩,le_of_lt p2,le_of_lt p3⟩,hWa⟩)
    exact ⟨ball J.point e,isOpen_ball,mem_ball_self he,fun x hx => by
      obtain ⟨L,h2,_,h3⟩ := h1 x hx.2
      exact ⟨L,h2,h3⟩⟩
  -- the base point
  set B := b+ρb • X.ν with hBdef
  have hBh : ⟪X.ν,B⟫ = ρb := hhb ρb
  obtain ⟨tb,htb,hBt⟩ := mem_iUnion₂.mp (hOb q5)
  have hBt' := ball_subset_closedBall hBt
  have hBcore : B ∈ f.core := Family.mem_core htb hBt'
  have hBΩ : B ∈ X.Ω := f.sub (Family.core_D hBcore)
  have hBcl := subset_closure q5
  have hBnorm : ‖B-b‖ = ρb := by
    rw [hBdef,add_sub_cancel_left,norm_smul,X.unit,mul_one,Real.norm_of_nonneg (le_of_lt hρb)]
  have hBv : Z.Ψ v B = X.F B+Z.a ρb • fr.b B (ρb • v B) := by
    have h1 := Z.Φ_top hBΩ (by rw [hBh]; exact e1) (⟪X.ν,B⟫ • v B)
    rw [hBh] at h1
    change Z.Φ B (⟪X.ν,B⟫ • v B) = _
    rw [hBh]; exact h1
  have hBang : ‖Z.Ψ v B-X.F B‖ ≤ am*ρb := by
    rw [hBv,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (Z.a_nonneg _),fr.norm B hBΩ,norm_smul,
      Real.norm_of_nonneg (le_of_lt hρb)]
    calc _ ≤ 1*(ρb*am) := mul_le_mul (Z.a_le _)
          (mul_le_mul_of_nonneg_left (hv.norm_le B hBcl) (le_of_lt hρb)) (by positivity) zero_le_one
      _ = _ := by ring
  have hBK : B ∈ K := by
    refine ⟨⟨⟨hBcore,hBcl⟩,by rw [hBh]; linarith,by rw [hBh]; exact q1.le⟩,fun j => ?_⟩
    rcases j with i | a
    · change ‖Z.Ψ v B-X.q i‖ ≤ ‖B-X.p i‖
      have h1 := q4 i
      have h2 : ‖X.F B-X.F b‖ ≤ ρb := by
        have := X.short B hBΩ b (X.sub hb)
        rw [dist_eq_norm,dist_eq_norm,hBnorm] at this
        exact this.trans (mul_le_of_le_one_left (le_of_lt hρb) X.c_lt.le)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (Z.Ψ v B) (X.F B) (X.q i)
      have h4 := norm_sub_le_norm_sub_add_norm_sub (X.F B) (X.F b) (X.q i)
      have h5 := norm_sub_le_norm_sub_add_norm_sub b B (X.p i)
      rw [norm_sub_rev b B,hBnorm] at h5
      have h6 : am*ρb ≤ ρb := mul_le_of_le_one_left (le_of_lt hρb) ham1
      linarith
    · change ‖Z.Ψ v B-Z.S.U a.1‖ ≤ ‖B-a.1‖
      have h1 := hfar tb htb ρb (le_of_lt hρb) q2.le B hBt' hBh a.1 (Z.S.V_D a.2) (Z.S.V_plane a.2)
      have h2 := Z.S.close a.1 (Z.S.V_D a.2)
      rw [norm_sub_rev] at h2
      have h3 := norm_sub_le_norm_sub_add_norm_sub (Z.Ψ v B) (X.F B) (Z.S.U a.1)
      have h4 := norm_sub_le_norm_sub_add_norm_sub (X.F B) (X.F a.1) (Z.S.U a.1)
      have h6 : am*ρb ≤ X.gap/8*ρb := mul_le_mul_of_nonneg_right hamg (le_of_lt hρb)
      linarith
  have hBS : B ∈ S := ⟨by rw [hBh]; exact hρb,fun i => by rw [hBh,hBdef,hβν]; exact q3 i⟩
  have hshort : LipschitzOnWith 1 (Z.Ψ v) K := by
    refine LipschitzOnWith.of_dist_le_mul fun W hW W' hW' => ?_
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    exact (Z.adm_short hv hW hW').trans (mul_le_of_le_one_left (norm_nonneg _) Z.c₁_lt.le)
  let J₀ : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ v) := MarkedJoin.single _ _ _ B hBK.2
  have hJ₀ : J₀.point = B := MarkedJoin.single_point B _
  obtain ⟨_,_,hcov,_⟩ := lemma3_relative_extension Z.S.vals_short K (Z.adm_compact hr₁ hlam2 hv) hshort S
    hSconv.isPreconnected ⟨J₀,hBK,hJ₀.symm ▸ hBS⟩ hloc
  have hxS : x ∈ closure S := by
    have hc : Continuous fun t : ℝ => (1-t) • x+t • B := by fun_prop
    have h1 : Tendsto (fun t : ℝ => (1-t) • x+t • B) (𝓝[>] 0) (𝓝 x) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
    have h2 : ⟪X.ν,(1-t) • x+t • B⟫ = (1-t)*⟪X.ν,x⟫+t*⟪X.ν,B⟫ := by
      rw [inner_add_right,inner_smul_right,inner_smul_right]
    refine ⟨?_,fun i => ?_⟩
    · rw [h2]
      have := mul_pos ht.1 hBS.1
      have := mul_nonneg (sub_nonneg.mpr ht.2.le) hx.le
      linarith
    · rw [h2,hβcomb i _ _ _ _ (by ring)]
      have := mul_lt_mul_of_pos_left (hBS.2 i) ht.1
      have := mul_le_mul_of_nonneg_left (hxβ i) (sub_nonneg.mpr ht.2.le)
      linarith
  obtain ⟨J,hJ,hJx⟩ := hcov x hxS
  refine ⟨J,hJ,?_,hJx⟩
  have hh := J.height_point Z.S.pts_plane
  refine lt_of_le_of_ne (J.nonneg none) fun h => ?_
  rw [hJx,← h,zero_mul] at hh
  exact hx.ne' hh

end StripSetup
end PL

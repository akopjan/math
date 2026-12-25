module

public import StripPath
public import StripJoin

@[expose] public section

/-! Joins of the strip map near one point of the axis (§12). A point which is written by
marks and by one point near `t₀` has only joins with exterior points near `t₀`. Hence two
such points with equal values coincide, and so do their angular parameters. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

theorem affine_sum {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ] (β : E →ᵃ[ℝ] ℝ)
    {m : ℝ} {w : κ → ℝ} (h : m+∑ i, w i = 1) (y : E) (p : κ → E) :
    β (m • y+∑ i, w i • p i) = m*β y+∑ i, w i*β (p i) := by
  have ht : ∑ i : Option κ, (fun i : Option κ => i.elim m w) i = 1 := by rw [Fintype.sum_option]; exact h
  have h1 := Finset.map_affineCombination (s := Finset.univ) (fun i : Option κ => i.elim y p)
    (fun i : Option κ => i.elim m w) ht β
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ht,
    Finset.affineCombination_eq_linear_combination _ _ _ ht,Fintype.sum_option,Fintype.sum_option] at h1
  exact h1

/-- A join is short with respect to a rigid family of marks. -/
theorem MarkedJoin.marks_dist {E F κ κ' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype κ] [Fintype κ'] {p : κ → E} {q : κ → F} {U : E → F}
    (J : MarkedJoin p q U) (hm : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖) (l : κ' → κ) {b : κ' → ℝ} (hb0 : ∀ j, 0 ≤ b j)
    (hb : ∑ j, b j = 1) (hr : ∀ i j, 0 < b i → 0 < b j → ‖p (l i)-p (l j)‖ = ‖q (l i)-q (l j)‖) :
    ‖J.image-∑ j, b j • q (l j)‖ ≤ ‖J.point-∑ j, b j • p (l j)‖ := by
  have h := supported_join_identity J.weight b J.source (fun j => p (l j)) J.target (fun j => q (l j))
    J.total hb J.nonneg hb0 J.internal_exact hr
  have h1 : 0 ≤ ∑ i, ∑ j, J.weight i*b j*(‖J.source i-p (l j)‖^2-‖J.target i-q (l j)‖^2) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (J.nonneg i) (hb0 j)) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) ?_ 2))
    cases i with
    | none => exact J.admissible _
    | some i => exact hm _ _
  rw [← h] at h1
  exact le_of_sq_le_sq (sub_nonneg.mp h1) (norm_nonneg _)

private theorem defect_real_near {c ρ x s Y : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hρ : 0 < ρ) (hx : ρ/2 ≤ x)
    (hs : s ≤ (1-c)*ρ/4) (hY : 0 ≤ Y) (h : Y ≤ c*x+s) : (1-c)/8*ρ^2 ≤ x^2-Y^2 := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : Y ≤ (1+c)/2*x := by nlinarith
  have h2 : Y^2 ≤ ((1+c)/2)^2*x^2 := by
    have := pow_le_pow_left₀ hY h1 2
    rwa [mul_pow] at this
  have h3 : (ρ/2)^2 ≤ x^2 := pow_le_pow_left₀ (by linarith) hx 2
  have h4 : ((1+c)/2)^2 ≤ 1-(1-c)/2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
  have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ (1-c)/2)
  nlinarith

private theorem weight_real {A g m₀ C ρ G : ℝ} (hA : 0 ≤ A) (hg : 0 < g) (hm₀ : 0 < m₀) (hC : 0 < C)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hgA : g*m₀ ≤ A*C) (h : g*A*G ≤ (g*ρ)^2) (hG : C/m₀*ρ < G) : False := by
  have hA0 : 0 < A := by
    rcases hA.eq_or_lt with h0 | h0
    · rw [← h0,zero_mul] at hgA
      have := mul_pos hg hm₀
      linarith
    · exact h0
  have h1 : A*G ≤ g*ρ^2 := by
    have : g*(A*G) ≤ g*(g*ρ^2) := by nlinarith
    exact le_of_mul_le_mul_left this hg
  have h2 : g ≤ A*(C/m₀) := by
    rw [← mul_div_assoc,le_div_iff₀ hm₀]; exact hgA
  have h3 : ρ^2 ≤ ρ := by nlinarith
  have h4 : A*G ≤ A*(C/m₀*ρ) := by
    calc A*G ≤ g*ρ^2 := h1
      _ ≤ A*(C/m₀)*ρ := mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have := le_of_mul_le_mul_left h4 hA0
  linarith

namespace StripSetup
variable {d N : ℕ} {ι : Type} [Fintype ι] {X : StripSetup d N ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam T : ℝ} {s : ℕ} {k : Kernel d} {f : X.Family lam T s}

theorem Family.beta_bound (f : X.Family lam T s) {κ : Type*} [Finite κ] (β : κ → PL.𝔼 d →ᵃ[ℝ] ℝ) :
    ∃ C > 0, ∀ i, ∀ W ∈ f.D, β i W ≤ C := by
  have := Fintype.ofFinite κ
  have h (i) : ∃ C, ∀ W ∈ f.D, β i W ≤ C := by
    obtain ⟨C,hC⟩ := f.compact.bddAbove_image (β i).continuous_of_finiteDimensional.continuousOn
    exact ⟨C,fun W hW => hC (mem_image_of_mem _ hW)⟩
  choose C hC using h
  refine ⟨1+∑ i, |C i|,by positivity,fun i W hW => ?_⟩
  have h0 := hC i W hW
  have h1 := le_abs_self (C i)
  have h2 : |C i| ≤ ∑ i, |C i| :=
    Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

theorem beta_low {κ : Type*} [Finite κ] (β : κ → PL.𝔼 d →ᵃ[ℝ] ℝ) {t₀ : PL.𝔼 d} (h : ∀ i, 0 < β i t₀) :
    ∃ ρ₀ > 0, ∃ m₀ > 0, ∀ i y, ‖y-t₀‖ ≤ ρ₀ → m₀ ≤ β i y := by
  obtain ⟨m₀,hm₀,hm⟩ : ∃ m₀ > 0, ∀ i, m₀ < β i t₀ := by
    rcases isEmpty_or_nonempty κ with h0 | h0
    · exact ⟨1,one_pos,fun i => h0.elim i⟩
    · obtain ⟨i,hi⟩ := Finite.exists_min fun i => β i t₀
      refine ⟨β i t₀/2,half_pos (h i),fun j => ?_⟩
      have := hi j; have := h i; linarith
  have h1 : ∀ᶠ y in 𝓝 t₀, ∀ i, m₀ < β i y := eventually_all.mpr fun i =>
    ((β i).continuous_of_finiteDimensional.tendsto t₀).eventually_const_lt (hm i)
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff_ball.mp h1
  exact ⟨ρ/2,half_pos hρ,m₀,hm₀,fun i y hy => (hball y (by
    rw [mem_ball_iff_norm]; linarith) i).le⟩

/-- A point written by old marks which are exact at `t₀` and by one point near `t₀`. -/
structure Grp (X : StripSetup d N ι) (t₀ : PL.𝔼 d) (ρ : ℝ) (x : PL.𝔼 d) where
  m : ℝ
  w : ι → ℝ
  y : PL.𝔼 d
  pos : 0 < m
  nonneg : ∀ i, 0 ≤ w i
  total : m+∑ i, w i = 1
  act : ∀ i, 0 < w i → ‖X.F t₀-X.q i‖ = ‖t₀-X.p i‖
  near : ‖y-t₀‖ ≤ ρ
  eq : m • y+∑ i, w i • X.p i = x

namespace Grp
variable {t₀ x x₀ x₁ : PL.𝔼 d} {ρ : ℝ}

theorem height (g : Grp X t₀ ρ x) : ⟪X.ν,x⟫ = g.m*⟪X.ν,g.y⟫ := by
  have h : ∑ i, ⟪X.ν,g.w i • X.p i⟫ = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [inner_smul_right,X.plane,mul_zero]
  have h1 : ⟪X.ν,g.m • g.y+∑ i, g.w i • X.p i⟫ = g.m*⟪X.ν,g.y⟫ := by
    rw [inner_add_right,inner_smul_right,inner_sum,h,add_zero]
  rwa [g.eq] at h1

theorem height_le (g : Grp X t₀ ρ x) (ht₀ : t₀ ∈ X.A) : ⟪X.ν,g.y⟫ ≤ ρ := by
  have h1 : ⟪X.ν,g.y⟫ = ⟪X.ν,g.y-t₀⟫ := by rw [inner_sub_right,X.axis t₀ ht₀,sub_zero]
  have h2 := real_inner_le_norm X.ν (g.y-t₀)
  rw [X.unit,one_mul] at h2
  rw [h1]; exact h2.trans g.near

theorem beta (g : Grp X t₀ ρ x) (β : PL.𝔼 d →ᵃ[ℝ] ℝ) (hβ : ∀ j, 0 ≤ β (X.p j)) : g.m*β g.y ≤ β x := by
  have h := affine_sum β g.total g.y X.p
  rw [g.eq] at h
  rw [h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (g.nonneg i) (hβ i))

def mono (g : Grp X t₀ ρ x) {ρ' : ℝ} (h : ρ ≤ ρ') : Grp X t₀ ρ' x :=
  { g with near := g.near.trans h }

/-- Points of a segment. -/
theorem comb (g₀ : Grp X t₀ ρ x₀) (g₁ : Grp X t₀ ρ x₁) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Nonempty (Grp X t₀ ρ (x₀+s • (x₁-x₀))) := by
  have h0 : 0 ≤ 1-s := by linarith [hs.2]
  set m := (1-s)*g₀.m+s*g₁.m with hm
  have hmpos : 0 < m := by
    rcases hs.1.eq_or_lt with h | h
    · rw [hm,← h]; have := g₀.pos; linarith
    · have := mul_pos h g₁.pos
      have := mul_nonneg h0 g₀.pos.le
      linarith
  let y : PL.𝔼 d := m⁻¹ • (((1-s)*g₀.m) • g₀.y+(s*g₁.m) • g₁.y)
  have hy : m • y = ((1-s)*g₀.m) • g₀.y+(s*g₁.m) • g₁.y := smul_inv_smul₀ hmpos.ne' _
  refine ⟨{
    m := m
    w := fun i => (1-s)*g₀.w i+s*g₁.w i
    y := y
    pos := hmpos
    nonneg := fun i => add_nonneg (mul_nonneg h0 (g₀.nonneg i)) (mul_nonneg hs.1 (g₁.nonneg i))
    total := ?_
    act := fun i hi => ?_
    near := ?_
    eq := ?_ }⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have h1 := g₀.total; have h2 := g₁.total
    have h3 : ∑ i, g₀.w i = 1-g₀.m := by linarith
    have h4 : ∑ i, g₁.w i = 1-g₁.m := by linarith
    rw [h3,h4]; ring
  · by_cases h1 : 0 < g₀.w i
    · exact g₀.act i h1
    · by_cases h2 : 0 < g₁.w i
      · exact g₁.act i h2
      · have e1 := le_antisymm (not_lt.mp h1) (g₀.nonneg i)
        have e2 := le_antisymm (not_lt.mp h2) (g₁.nonneg i)
        rw [e1,e2] at hi; simp at hi
  · have h1 : m • (y-t₀) = ((1-s)*g₀.m) • (g₀.y-t₀)+(s*g₁.m) • (g₁.y-t₀) := by
      rw [smul_sub,hy,hm]; module
    have h2 : m*‖y-t₀‖ ≤ m*ρ := by
      have e : m*‖y-t₀‖ = ‖m • (y-t₀)‖ := by rw [norm_smul,Real.norm_of_nonneg hmpos.le]
      have a0 := mul_nonneg h0 g₀.pos.le
      have a1 := mul_nonneg hs.1 g₁.pos.le
      rw [e,h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg a0,Real.norm_of_nonneg a1]
      have b0 := mul_le_mul_of_nonneg_left g₀.near a0
      have b1 := mul_le_mul_of_nonneg_left g₁.near a1
      rw [hm]; linarith
    exact le_of_mul_le_mul_left h2 hmpos
  · have h1 : ∑ i, ((1-s)*g₀.w i+s*g₁.w i) • X.p i =
        (1-s) • ∑ i, g₀.w i • X.p i+s • ∑ i, g₁.w i • X.p i := by
      rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [add_smul,mul_smul,mul_smul]
    have h2 := g₀.eq; have h3 := g₁.eq
    rw [h1,hy]
    have h4 : x₀+s • (x₁-x₀) = (1-s) • x₀+s • x₁ := by module
    have h5 : (1-s) • x₀+s • x₁ = (1-s) • (g₀.m • g₀.y+∑ i, g₀.w i • X.p i)+
        s • (g₁.m • g₁.y+∑ i, g₁.w i • X.p i) := by rw [h2,h3]
    rw [h4,h5]; module

/-- A small shift in the normal direction. -/
theorem shift (g : Grp X t₀ ρ x) {ε ρ' : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ g.m*ρ') : Nonempty (Grp X t₀ (ρ+ρ') (x+ε • X.ν)) := by
  refine ⟨{ g with y := g.y+(ε/g.m) • X.ν, near := ?_, eq := ?_ }⟩
  · have h1 : g.y+(ε/g.m) • X.ν-t₀ = (g.y-t₀)+(ε/g.m) • X.ν := by abel
    have h2 : ‖(ε/g.m) • X.ν‖ ≤ ρ' := by
      rw [norm_smul,X.unit,mul_one,Real.norm_of_nonneg (div_nonneg h0 g.pos.le),div_le_iff₀ g.pos,mul_comm]
      exact h
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add g.near h2)
  · rw [smul_add,smul_smul,mul_div_cancel₀ _ g.pos.ne',add_right_comm,g.eq]

end Grp

theorem ang_const {O : Set (PL.𝔼 d)} {am r₀ : ℝ} (hamg : am ≤ X.gap/8) {v : H} (hv : ‖v‖ ≤ am) :
    Ang f O am r₀ fun _ => v where
  smooth := fun _ _ => contDiffAt_const
  norm_le := fun _ _ => hv
  deriv_le := fun W _ => by rw [fderiv_const_apply,norm_zero]; exact zero_le_one
  lip := fun W _ _ _ W' _ _ _ => by
    rw [← sub_smul,← inner_sub_right,norm_smul,Real.norm_eq_abs,mul_comm]
    have h := abs_real_inner_le_norm X.ν (W-W')
    rw [X.unit,one_mul] at h
    exact mul_le_mul (hv.trans hamg) h (abs_nonneg _) (by have := X.gap_pos; positivity)

set_option maxHeartbeats 2000000 in
/-- **Joins stay near `t₀`.** -/
theorem Family.near_join (f : X.Family lam T s) (k : Kernel d) (fr : X.Frame H) {am : ℝ} (ham0 : 0 ≤ am)
    (ham1 : am ≤ 1) {κ : Type*} [Finite κ] (β : κ → PL.𝔼 d →ᵃ[ℝ] ℝ) (hβp : ∀ i j, 0 ≤ β i (X.p j))
    (hface : ∀ t ∈ X.A, ∃ i, ∀ j, ‖X.F t-X.q j‖ = ‖t-X.p j‖ → β i (X.p j) = 0)
    {t₀ : PL.𝔼 d} (ht₀ : t₀ ∈ X.A) (hβ0 : ∀ i, 0 < β i t₀) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ρ' > 0, ∀ (O : Set (PL.𝔼 d)) (Λ r₀ r₁ δ : ℝ) (Z : Final k f fr O am Λ r₀ r₁ δ), δ ≤ ρ' →
      ∀ v : H, ‖v‖ ≤ am → ∀ x, Nonempty (Grp X t₀ ρ' x) →
        ∀ J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ fun _ => v), J.y ∈ Z.adm (fun _ => v) → J.point = x →
          ‖J.y-t₀‖ < ρ := by
  classical
  obtain ⟨C,hC,hCβ⟩ := f.beta_bound β
  obtain ⟨ρ₀,hρ₀,m₀,hm₀,hlow⟩ := beta_low β hβ0
  have hc := X.c_lt
  have hc0 := X.c_nonneg
  have hfC := f.C_pos
  have hCm : 0 < C/m₀ := div_pos hC hm₀
  set K := f.C+5+(C/m₀+2) with hK
  have hK0 : 0 < K := by positivity
  have hc' : 0 < 1-X.c := by linarith
  obtain ⟨ρ',⟨⟨q1,q2⟩,q3,q4⟩,hρ'⟩ : ∃ ρ', ((ρ' < ρ₀ ∧ ρ' < 1) ∧ (K+1)*ρ' < (1-X.c)*ρ/4 ∧
      C/m₀*ρ' < (1-X.c)/8*ρ^2) ∧ 0 < ρ' := by
    have h := (((small_eventually (fun x => x) continuous_id rfl hρ₀).and
      (small_eventually (fun x => x) continuous_id rfl one_pos)).and
      ((small_eventually (fun x => (K+1)*x) (by fun_prop) (by simp) (show 0 < (1-X.c)*ρ/4 by positivity)).and
        (small_eventually (fun x => C/m₀*x) (by fun_prop) (by simp)
          (show 0 < (1-X.c)/8*ρ^2 by positivity)))).and self_mem_nhdsWithin
    obtain ⟨x,hx,hx0⟩ := h.exists
    exact ⟨x,hx,hx0⟩
  refine ⟨ρ',hρ',fun O Λ r₀ r₁ δ Z hδ v hv x ⟨g⟩ J hJ hJx => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hycore : J.y ∈ f.core := hJ.1.1.1
  have hl := hJ.1.2.1
  have hh := hJ.1.2.2
  have hok : Z.Ok J.y (⟪X.ν,J.y⟫ • v) := hJ.2
  have hh0 := Z.core_height hl
  have hyΩ : J.y ∈ X.Ω := f.sub (Family.core_D hycore)
  have ht₀Ω := X.sub ht₀
  have hR := Z.hR
  have hε : Z.ε ≤ ρ' := Z.ε_lt.le.trans hδ
  have hRρ : Z.R ≤ ρ' := Z.R_lt.le.trans hδ
  have hε0 := Z.S.hε
  have hε1 := Z.S.hε1
  have hpow (n : ℕ) (hn : n ≠ 0) : Z.ε^n ≤ ρ' := (pow_le_of_le_one hε0.le (by linarith) hn).trans hε
  obtain ⟨t,ht,hWt,hout⟩ := Z.out ham0 hycore hl hh (L := 0) hv (by rw [norm_zero]; exact zero_le_one) hok
  obtain ⟨t',ht',hact⟩ := hout.act
  obtain ⟨i₀,hi₀⟩ := hface t' ht'
  have hcon' (s) (hs : 0 < J.weight (some s)) :
      ‖Z.Φ J.y (⟪X.ν,J.y⟫ • v)-Z.S.vals s‖ = ‖J.y-Z.S.pts s‖ := J.contact s hs
  have hconl (j) (hs : 0 < J.weight (some (Sum.inl j))) :
      ‖Z.Φ J.y (⟪X.ν,J.y⟫ • v)-X.q j‖ = ‖J.y-X.p j‖ := hcon' (Sum.inl j) hs
  have hconr (a : Z.S.V) (hs : 0 < J.weight (some (Sum.inr a))) :
      ‖Z.Φ J.y (⟪X.ν,J.y⟫ • v)-Z.S.U a.1‖ = ‖J.y-a.1‖ := hcon' (Sum.inr a) hs
  -- the weight of the exterior part
  set α := J.weight none with hα
  set A := α+∑ a : Z.S.V, J.weight (some (Sum.inr a)) with hA
  have hα0 : 0 ≤ α := J.nonneg none
  have hA0 : 0 ≤ A := add_nonneg hα0 (Finset.sum_nonneg fun a _ => J.nonneg _)
  have hold (j : ι) : J.weight (some (Sum.inl j))*β i₀ (Z.S.pts (Sum.inl j)) = 0 := by
    rcases (J.nonneg (some (Sum.inl j))).eq_or_lt with h3 | h3
    · rw [← h3,zero_mul]
    · change _*β i₀ (X.p j) = 0
      rw [hi₀ j (hact j (hconl j h3)),mul_zero]
  have hβ1 : β i₀ x ≤ A*C := by
    have h1 := J.affine_point (β i₀)
    rw [hJx,Fintype.sum_sum_type,Finset.sum_eq_zero (fun j _ => hold j),zero_add] at h1
    rw [h1,hA,add_mul,Finset.sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (hCβ _ _ (Family.core_D hycore)) hα0)
      (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hCβ _ _ (Z.S.V_D a.2)) (J.nonneg _))
  have hgA : g.m*m₀ ≤ A*C := by
    refine le_trans ?_ ((g.beta (β i₀) (hβp i₀)).trans hβ1)
    exact mul_le_mul_of_nonneg_left (hlow i₀ _ (g.near.trans q1.le)) g.pos.le
  have hgA' : g.m ≤ A*(C/m₀) := by rw [← mul_div_assoc,le_div_iff₀ hm₀]; exact hgA
  -- the height of the exterior point is small
  have hhy : ⟪X.ν,J.y⟫ ≤ (C/m₀+2)*ρ' := by
    rcases le_or_gt (23/20*Z.R) ⟪X.ν,J.y⟫ with h | h
    · have hnew : ∑ a : Z.S.V, J.weight (some (Sum.inr a)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rcases (J.nonneg (some (Sum.inr a))).eq_or_lt with h3 | h3
        · exact h3.symm
        · exact absurd (hconr a h3) (hout.inactive h a.1 a.2).ne
      have hAα : A = α := by rw [hA,hnew,add_zero]
      have h1 := J.height_point Z.S.pts_plane
      rw [hJx,g.height] at h1
      have h2 := mul_le_mul_of_nonneg_left (g.height_le ht₀) g.pos.le
      rw [hAα] at hgA'
      have h3 : α*⟪X.ν,J.y⟫ ≤ α*(C/m₀*ρ') := by
        calc α*⟪X.ν,J.y⟫ ≤ g.m*ρ' := by rw [← h1]; exact h2
          _ ≤ α*(C/m₀)*ρ' := mul_le_mul_of_nonneg_right hgA' hρ'.le
          _ = _ := by ring
      have hα1 : 0 < α := by
        rcases hα0.eq_or_lt with h4 | h4
        · rw [← h4,zero_mul] at hgA'
          exact absurd hgA' (not_le.mpr g.pos)
        · exact h4
      have := le_of_mul_le_mul_left h3 hα1
      linarith
    · have := mul_pos hCm hρ'
      linarith
  have hgn : ‖⟪X.ν,J.y⟫ • v‖ ≤ am*⟪X.ν,J.y⟫ := by
    rw [norm_smul,Real.norm_of_nonneg hh0.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hv hh0.le
  have hΨ : ‖Z.Ψ (fun _ => v) J.y-X.F J.y‖ ≤ K*ρ' := by
    have h1 := Z.close _ hycore hl hh _ hgn hok
    have h2 := Z.S.frame_norm fr (R := Z.R) (hR := Z.hR) (hR1 := Z.hR1) hyΩ (⟪X.ν,J.y⟫ • v)
    have h3 : Z.Ψ (fun _ => v) J.y-X.F J.y = (Z.S.fmap Z.R Z.hR Z.hR1 J.y-X.F J.y)+
        Z.a ⟪X.ν,J.y⟫ • Z.S.frame fr Z.R Z.hR Z.hR1 J.y (⟪X.ν,J.y⟫ • v) := by
      change Z.S.fmap Z.R Z.hR Z.hR1 J.y+_-_ = _
      abel
    have h4 : ‖Z.a ⟪X.ν,J.y⟫ • Z.S.frame fr Z.R Z.hR Z.hR1 J.y (⟪X.ν,J.y⟫ • v)‖ ≤ (C/m₀+2)*ρ' := by
      rw [norm_smul,Real.norm_of_nonneg (Z.a_nonneg _)]
      calc _ ≤ 1*(am*⟪X.ν,J.y⟫) := mul_le_mul (Z.a_le _) (h2.trans hgn) (norm_nonneg _) zero_le_one
        _ ≤ 1*⟪X.ν,J.y⟫ := by
          rw [one_mul,one_mul]; exact mul_le_of_le_one_left hh0.le ham1
        _ ≤ _ := by rw [one_mul]; exact hhy
    have h5 := mul_le_mul_of_nonneg_left (hpow 13 (by norm_num)) hfC.le
    have h6 := hpow 10 (by norm_num)
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [hK]
    linarith
  have hFt {a : PL.𝔼 d} (ha : a ∈ X.Ω) {b : PL.𝔼 d} (hb : b ∈ X.Ω) : ‖X.F a-X.F b‖ ≤ X.c*‖a-b‖ := by
    have := X.short a ha b hb
    rwa [dist_eq_norm,dist_eq_norm] at this
  have hUa (a : Z.S.V) : ‖Z.S.U a.1-X.F a.1‖ ≤ ρ' :=
    (Z.S.close a.1 (Z.S.V_D a.2)).trans (hpow 20 (by norm_num))
  -- defects with respect to `t₀`
  have hDy : (1-X.c)/8*ρ^2 ≤ ‖J.y-t₀‖^2-‖Z.Ψ (fun _ => v) J.y-X.F t₀‖^2 := by
    refine defect_real_near hc0 hc hρ (by linarith) (s := K*ρ') (by nlinarith) (norm_nonneg _) ?_
    have h1 := norm_sub_le_norm_sub_add_norm_sub (Z.Ψ (fun _ => v) J.y) (X.F J.y) (X.F t₀)
    have h2 := hFt hyΩ ht₀Ω
    linarith
  have hDa (a : Z.S.V) (ha : 0 < J.weight (some (Sum.inr a))) :
      (1-X.c)/8*ρ^2 ≤ ‖a.1-t₀‖^2-‖Z.S.U a.1-X.F t₀‖^2 := by
    have haΩ : a.1 ∈ X.Ω := f.sub (Z.S.V_D a.2)
    have h0 : ‖Z.Ψ (fun _ => v) J.y-Z.S.U a.1‖ = ‖J.y-a.1‖ := hconr a ha
    have h1 := norm_sub_le_norm_sub_add_norm_sub (Z.Ψ (fun _ => v) J.y) (X.F J.y) (Z.S.U a.1)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (X.F J.y) (X.F a.1) (Z.S.U a.1)
    have h3 := hFt hyΩ haΩ
    have h4 := hUa a
    have h4' := h4
    rw [norm_sub_rev] at h4'
    have h5 : (1-X.c)*‖J.y-a.1‖ ≤ (1-X.c)*(ρ/4) := by nlinarith
    have h6 := le_of_mul_le_mul_left h5 hc'
    have h7 := norm_sub_le_norm_sub_add_norm_sub J.y a.1 t₀
    refine defect_real_near hc0 hc hρ (by linarith) (s := ρ') (by nlinarith) (norm_nonneg _) ?_
    have h8 := norm_sub_le_norm_sub_add_norm_sub (Z.S.U a.1) (X.F a.1) (X.F t₀)
    have h9 := hFt haΩ ht₀Ω
    linarith
  -- comparison with the join of the point `t₀`
  let b : Option ι → ℝ := fun i => i.elim g.m g.w
  let p' : Option ι → PL.𝔼 d := fun i => i.elim t₀ X.p
  let q' : Option ι → PL.𝔼 N := fun i => i.elim (X.F t₀) X.q
  have hb : ∑ i, b i = 1 := by rw [Fintype.sum_option]; exact g.total
  have hb0 (i) : 0 ≤ b i := by
    cases i with
    | none => exact g.pos.le
    | some i => exact g.nonneg i
  have hbr : ∀ i j, 0 < b i → 0 < b j → ‖p' i-p' j‖ = ‖q' i-q' j‖ := by
    intro i j hi hj
    cases i <;> cases j
    · change ‖t₀-t₀‖ = ‖X.F t₀-X.F t₀‖
      rw [sub_self,sub_self,norm_zero,norm_zero]
    · exact (g.act _ hj).symm
    · change ‖X.p _-t₀‖ = ‖X.q _-X.F t₀‖
      rw [norm_sub_rev,norm_sub_rev (X.q _)]; exact (g.act _ hi).symm
    · exact X.rigid t₀ ht₀ _ _ (g.act _ hi) (g.act _ hj)
  have hid := supported_join_identity J.weight b J.source p' J.target q' J.total hb J.nonneg hb0
    J.internal_exact hbr
  have hsq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ b^2-a^2 := sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2)
  set G := (1-X.c)/8*ρ^2 with hG
  have h1 : g.m*A*G ≤ ∑ i, ∑ j, J.weight i*b j*(‖J.source i-p' j‖^2-‖J.target i-q' j‖^2) := by
    have h2 (i) : J.weight i*g.m*(‖J.source i-t₀‖^2-‖J.target i-X.F t₀‖^2) ≤
        ∑ j, J.weight i*b j*(‖J.source i-p' j‖^2-‖J.target i-q' j‖^2) := by
      rw [Fintype.sum_option]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (J.nonneg i) (hb0 _)) (hsq (norm_nonneg _) ?_))
      cases i with
      | none => exact J.admissible (Sum.inl j)
      | some i => exact Z.S.vals_short i (Sum.inl j)
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => h2 i)
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    have h3 : 0 ≤ ∑ j : ι, J.weight (some (Sum.inl j))*g.m*
        (‖J.source (some (Sum.inl j))-t₀‖^2-‖J.target (some (Sum.inl j))-X.F t₀‖^2) := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (J.nonneg _) g.pos.le) (hsq (norm_nonneg _) ?_)
      change ‖X.q j-X.F t₀‖ ≤ ‖X.p j-t₀‖
      rw [norm_sub_rev,norm_sub_rev (X.p j)]; exact X.adm t₀ ht₀ j
    have h4 : α*g.m*G ≤ J.weight none*g.m*(‖J.source none-t₀‖^2-‖J.target none-X.F t₀‖^2) :=
      mul_le_mul_of_nonneg_left hDy (mul_nonneg hα0 g.pos.le)
    have h5 : ∑ a : Z.S.V, J.weight (some (Sum.inr a))*g.m*G ≤ ∑ a : Z.S.V, J.weight (some (Sum.inr a))*g.m*
        (‖J.source (some (Sum.inr a))-t₀‖^2-‖J.target (some (Sum.inr a))-X.F t₀‖^2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rcases (J.nonneg (some (Sum.inr a))).eq_or_lt with h6 | h6
      · rw [← h6,zero_mul,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hDa a h6) (mul_nonneg h6.le g.pos.le)
    rw [← Finset.sum_mul,← Finset.sum_mul] at h5
    have h6 : g.m*A*G = α*g.m*G+(∑ a : Z.S.V, J.weight (some (Sum.inr a)))*g.m*G := by rw [hA]; ring
    rw [h6]
    linarith
  rw [← hid] at h1
  have h2 : barycenter J.weight J.source-barycenter b p' = g.m • (g.y-t₀) := by
    have e1 : barycenter J.weight J.source = x := hJx
    have e2 : barycenter b p' = g.m • t₀+∑ i, g.w i • X.p i := by
      unfold barycenter; rw [Fintype.sum_option]; rfl
    have e3 : x-(g.m • t₀+∑ i, g.w i • X.p i) =
        (g.m • g.y+∑ i, g.w i • X.p i)-(g.m • t₀+∑ i, g.w i • X.p i) := by rw [g.eq]
    rw [e1,e2,e3,smul_sub]; abel
  have h3 : ‖barycenter J.weight J.source-barycenter b p'‖^2 ≤ (g.m*ρ')^2 := by
    rw [h2,norm_smul,Real.norm_of_nonneg g.pos.le]
    exact pow_le_pow_left₀ (mul_nonneg g.pos.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left g.near g.pos.le) 2
  exact weight_real hA0 g.pos hm₀ hC hρ' q2.le hgA
    (h1.trans (by have := sq_nonneg ‖barycenter J.weight J.target-barycenter b q'‖; linarith)) q4

/-- The wedge over the face is covered. -/
def Final.Covers {κ : Type*} {fr : X.Frame H} {O : Set (PL.𝔼 d)} {am Λ r₀ r₁ δ : ℝ} (Z : Final k f fr O am Λ r₀ r₁ δ)
    (β : κ → PL.𝔼 d →ᵃ[ℝ] ℝ) (κb : ℝ) : Prop :=
  ∀ v : PL.𝔼 d → H, Ang f O am r₀ v → ∀ x, 0 < ⟪X.ν,x⟫ → (∀ i, κb*⟪X.ν,x⟫ ≤ β i x) →
    ∃ J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ v), J.y ∈ Z.adm v ∧ 0 < J.weight none ∧ J.point = x

/-- Joins of the same map with the same point have the same value. -/
theorem Final.image_unique {fr : X.Frame H} {O : Set (PL.𝔼 d)} {am Λ r₀ r₁ δ : ℝ} (Z : Final k f fr O am Λ r₀ r₁ δ)
    (hamg : am ≤ X.gap/8) {v v' : H} (hvv : v = v') (hv : ‖v‖ ≤ am)
    (J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ fun _ => v)) (hJ : J.y ∈ Z.adm fun _ => v)
    (J' : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ fun _ => v')) (hJ' : J'.y ∈ Z.adm fun _ => v') :
    ‖J.image-J'.image‖ ≤ ‖J.point-J'.point‖ ∧
      (J.point = J'.point → 0 < J.weight none → 0 < J'.weight none → J.y = J'.y) := by
  subst hvv
  have h := J.two_maps J' Z.S.vals_short
  have h1 := Z.adm_short (ang_const (f := f) (O := O) (r₀ := r₀) hamg hv) hJ hJ'
  have hc := Z.c₁_lt
  have hc0 := Z.c₁_nonneg
  have h2 : ‖Z.Ψ (fun _ => v) J.y-Z.Ψ (fun _ => v) J'.y‖ ≤ ‖J.y-J'.y‖ :=
    h1.trans (mul_le_of_le_one_left (norm_nonneg _) hc.le)
  have h3 : 0 ≤ ‖J.y-J'.y‖^2-‖Z.Ψ (fun _ => v) J.y-Z.Ψ (fun _ => v) J'.y‖^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  refine ⟨?_,fun hp hw hw' => ?_⟩
  · have := mul_nonneg (mul_nonneg (J.nonneg none) (J'.nonneg none)) h3
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  · rw [hp,sub_self,norm_zero] at h
    have h4 : ‖J.y-J'.y‖^2-‖Z.Ψ (fun _ => v) J.y-Z.Ψ (fun _ => v) J'.y‖^2 ≤ 0 := by
      by_contra h5
      push_neg at h5
      have := mul_pos (mul_pos hw hw') h5
      have := sq_nonneg ‖J.image-J'.image‖
      nlinarith
    by_contra hne
    have hpos : 0 < ‖J.y-J'.y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h5 : ‖Z.Ψ (fun _ => v) J.y-Z.Ψ (fun _ => v) J'.y‖ < ‖J.y-J'.y‖ :=
      h1.trans_lt (mul_lt_of_lt_one_left hpos hc)
    have := pow_lt_pow_left₀ h5 (norm_nonneg _) two_ne_zero
    linarith

set_option maxHeartbeats 1000000 in
/-- **Uniqueness near `t₀`.** Values of joins near `t₀` are as far apart as the points. -/
theorem Family.unique_near (f : X.Family lam T s) (k : Kernel d) (fr : X.Frame H) {am : ℝ} (ham0 : 0 ≤ am)
    (ham1 : am ≤ 1) (hamg : am ≤ X.gap/8) (hlam0 : 0 < lam) (hlam : 512*lam ≤ 1) (hT : 0 ≤ T)
    (hTs : 4*Real.sqrt (2*T) ≤ 1/64)
    {κ : Type*} [Finite κ] (β : κ → PL.𝔼 d →ᵃ[ℝ] ℝ) (hβp : ∀ i j, 0 ≤ β i (X.p j))
    (hface : ∀ t ∈ X.A, ∃ i, ∀ j, ‖X.F t-X.q j‖ = ‖t-X.p j‖ → β i (X.p j) = 0)
    {t₀ : PL.𝔼 d} (ht₀ : t₀ ∈ X.A) (hβ0 : ∀ i, 0 < β i t₀) (κm : ℝ) :
    ∃ ρ' > 0, ∀ (O : Set (PL.𝔼 d)) (Λ r₀ r₁ δ : ℝ) (Z : Final k f fr O am Λ r₀ r₁ δ), δ ≤ ρ' → 0 < r₁ →
      ∀ κb, 0 ≤ κb → κb ≤ κm → Z.Covers β κb → ∀ x₀ x₁, Nonempty (Grp X t₀ ρ' x₀) → Nonempty (Grp X t₀ ρ' x₁) →
      0 < ⟪X.ν,x₀⟫ → 0 < ⟪X.ν,x₁⟫ → ∀ v₀ v₁ : H, ‖v₀‖ ≤ am → ‖v₁‖ ≤ am →
      ∀ J₀ : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ fun _ => v₀), J₀.y ∈ Z.adm (fun _ => v₀) → J₀.point = x₀ →
      ∀ J₁ : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ fun _ => v₁), J₁.y ∈ Z.adm (fun _ => v₁) → J₁.point = x₁ →
        ∃ c > 0, 1/8*‖x₁-x₀‖+c*‖v₁-v₀‖ ≤ ‖J₁.image-J₀.image‖ := by
  classical
  obtain ⟨t,ht,ht₀t⟩ := mem_iUnion₂.mp (f.cover ht₀)
  have ht₀Ω := X.sub ht₀
  obtain ⟨ρa,hρa,hball⟩ := Metric.isOpen_iff.mp isOpen_ball t₀ ht₀t
  have hfrc : ContinuousAt fr.b t₀ := (fr.smooth.continuousOn).continuousAt (X.isOpen.mem_nhds ht₀Ω)
  obtain ⟨ρb,hρb,hfr⟩ := Metric.continuousAt_iff.mp hfrc (1/8) (by norm_num)
  obtain ⟨ρ₁,hρ₁,hnear⟩ := f.near_join k fr ham0 ham1 β hβp hface ht₀ hβ0 (lt_min hρa hρb)
  obtain ⟨ρ₀,hρ₀,m₀,hm₀,hlow⟩ := beta_low β hβ0
  obtain ⟨ρ',⟨⟨q1,q2⟩,q3⟩,hρ'⟩ : ∃ ρ', ((ρ' < ρ₁ ∧ ρ' < ρ₀) ∧ |κm| *ρ' < m₀) ∧ 0 < ρ' := by
    have h := (((small_eventually (fun x => x) continuous_id rfl hρ₁).and
      (small_eventually (fun x => x) continuous_id rfl hρ₀)).and
      (small_eventually (fun x => |κm| *x) (by fun_prop) (by simp) hm₀)).and self_mem_nhdsWithin
    obtain ⟨x,hx,hx0⟩ := h.exists
    exact ⟨x,hx,hx0⟩
  refine ⟨ρ',hρ',fun O Λ r₀ r₁ δ Z hδ hr₁ κb hκ0 hκm hcov x₀ x₁ ⟨g₀⟩ ⟨g₁⟩ h₀ h₁ v₀ v₁ hv₀ hv₁ J₀ hJ₀ hJ₀x J₁ hJ₁ hJ₁x => ?_⟩
  have hw {x} (g : Grp X t₀ ρ' x) (i) : κb*⟪X.ν,x⟫ ≤ β i x := by
    refine le_trans ?_ (g.beta (β i) (hβp i))
    rw [g.height,mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hlow i _ (g.near.trans q2.le))) g.pos.le
    calc κb*⟪X.ν,g.y⟫ ≤ κb*ρ' := mul_le_mul_of_nonneg_left (g.height_le ht₀) hκ0
      _ ≤ |κm| *ρ' := mul_le_mul_of_nonneg_right (hκm.trans (le_abs_self _)) hρ'.le
      _ ≤ m₀ := q3.le
  have hang {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ‖v₀+s • (v₁-v₀)‖ ≤ am := by
    have h1 : v₀+s • (v₁-v₀) = (1-s) • v₀+s • v₁ := by module
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg (by linarith [hs.2])]
    have h2 := mul_le_mul_of_nonneg_left hv₀ (by linarith [hs.2] : 0 ≤ 1-s)
    have h3 := mul_le_mul_of_nonneg_left hv₁ hs.1
    linarith
  have key (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ∃ J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ fun _ => v₀+s • (v₁-v₀)),
      J.y ∈ Z.adm (fun _ => v₀+s • (v₁-v₀)) ∧ J.point = x₀+s • (x₁-x₀) ∧ ‖J.y-t₀‖ < min ρa ρb := by
    obtain ⟨g⟩ := g₀.comb g₁ hs
    have hpos : 0 < ⟪X.ν,x₀+s • (x₁-x₀)⟫ := by
      rw [inner_add_right,inner_smul_right,inner_sub_right]
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · have := mul_pos h h₁
        have := mul_nonneg (by linarith [hs.2] : 0 ≤ 1-s) h₀.le
        linarith
    obtain ⟨J,a1,_,a2⟩ := hcov _ (ang_const (f := f) (O := O) (r₀ := r₀) hamg (hang hs)) _ hpos (hw g)
    exact ⟨J,a1,a2,hnear O Λ r₀ r₁ δ Z (hδ.trans q1.le) _ (hang hs) _ ⟨g.mono q1.le⟩ J a1 a2⟩
  choose J hJa hJp hJn using key
  have hJt := f.J_near t t₀ (f.half_mem t (ball_subset_closedBall ht₀t))
  let Q : Z.Path t (fr.b t₀) x₀ x₁ v₀ v₁ := {
    t_mem := ht
    h₀ := h₀
    h₁ := h₁
    hv₀ := hv₀
    hv₁ := hv₁
    join := J
    point := hJp
    near := fun s hs => ball_subset_closedBall (hball (by
      rw [mem_ball_iff_norm]; exact (hJn s hs).trans_le (min_le_left _ _)))
    low := fun s hs => (hJa s hs).1.2.1
    high := fun s hs => (hJa s hs).1.2.2
    b₀_le := fun h => (fr.norm t₀ ht₀Ω h).le
    b₀_J := fun z h => by
      have h1 : ⟪f.J t z,fr.b t₀ h⟫ = -⟪fderiv ℝ X.F t₀ z-f.J t z,fr.b t₀ h⟫ := by
        rw [inner_sub_left,fr.perp t₀ ht₀Ω]; ring
      rw [h1,abs_neg]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [fr.norm t₀ ht₀Ω]
      have h2 := mul_le_mul_of_nonneg_right (hJt z) (norm_nonneg h)
      have h3 : 2*lam*(‖z‖*‖h‖) ≤ 1/64*(‖z‖*‖h‖) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    b₀_near := fun s hs h => by
      have h1 := hfr (x := (J s hs).y) (by rw [dist_eq_norm]; exact (hJn s hs).trans_le (min_le_right _ _))
      rw [dist_eq_norm] at h1
      rw [← _root_.sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)) }
  obtain ⟨c,hc,hgain⟩ := Q.gain hr₁ hlam0 hlam hT hTs ham0 hamg
  refine ⟨c,hc,hgain.trans (le_of_eq ?_)⟩
  have e1 : (J 1 (right_mem_Icc.mpr zero_le_one)).image = J₁.image := by
    have h1 := (Z.image_unique hamg (by rw [one_smul]; abel) (hang (right_mem_Icc.mpr zero_le_one))
      (J 1 (right_mem_Icc.mpr zero_le_one)) (hJa 1 _) J₁ hJ₁).1
    have h2 : ‖(x₀+(1:ℝ) • (x₁-x₀))-x₁‖ = 0 := by rw [one_smul,add_sub_cancel,sub_self,norm_zero]
    rw [hJp,hJ₁x,h2] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  have e0 : (J 0 (left_mem_Icc.mpr zero_le_one)).image = J₀.image := by
    have h1 := (Z.image_unique hamg (by rw [zero_smul,add_zero]) (hang (left_mem_Icc.mpr zero_le_one))
      (J 0 (left_mem_Icc.mpr zero_le_one)) (hJa 0 _) J₀ hJ₀).1
    have h2 : ‖(x₀+(0:ℝ) • (x₁-x₀))-x₀‖ = 0 := by rw [zero_smul,add_zero,sub_self,norm_zero]
    rw [hJp,hJ₀x,h2] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  change ‖(J 1 _).image-(J 0 _).image‖ = _
  rw [e1,e0]

/-- A value at a point `x` which is short for all joins with the constant angle `v`. -/
def Final.ValAt {fr : X.Frame H} {O : Set (PL.𝔼 d)} {am Λ r₀ r₁ δ : ℝ} (Z : Final k f fr O am Λ r₀ r₁ δ)
    (v : H) (x : PL.𝔼 d) (R : PL.𝔼 N) : Prop :=
  ∀ J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ fun _ => v), J.y ∈ Z.adm (fun _ => v) → ‖J.image-R‖ ≤ ‖J.point-x‖

/-- **Uniqueness near `t₀`** with points on the axis allowed. -/
theorem Family.unique_axis (f : X.Family lam T s) (k : Kernel d) (fr : X.Frame H) {am : ℝ} (ham0 : 0 ≤ am)
    (ham1 : am ≤ 1) (hamg : am ≤ X.gap/8) (hlam0 : 0 < lam) (hlam : 512*lam ≤ 1) (hT : 0 ≤ T)
    (hTs : 4*Real.sqrt (2*T) ≤ 1/64)
    {κ : Type*} [Finite κ] (β : κ → PL.𝔼 d →ᵃ[ℝ] ℝ) (hβp : ∀ i j, 0 ≤ β i (X.p j))
    (hface : ∀ t ∈ X.A, ∃ i, ∀ j, ‖X.F t-X.q j‖ = ‖t-X.p j‖ → β i (X.p j) = 0)
    {t₀ : PL.𝔼 d} (ht₀ : t₀ ∈ X.A) (hβ0 : ∀ i, 0 < β i t₀) (κm : ℝ) :
    ∃ ρ' > 0, ∀ (O : Set (PL.𝔼 d)) (Λ r₀ r₁ δ : ℝ) (Z : Final k f fr O am Λ r₀ r₁ δ), δ ≤ ρ' → 0 < r₁ →
      ∀ κb, 0 ≤ κb → κb ≤ κm → Z.Covers β κb → ∀ x₀ x₁, Nonempty (Grp X t₀ ρ' x₀) → Nonempty (Grp X t₀ ρ' x₁) →
      0 ≤ ⟪X.ν,x₀⟫ → 0 ≤ ⟪X.ν,x₁⟫ → ∀ v : H, ‖v‖ ≤ am → ∀ R₀ R₁, Z.ValAt v x₀ R₀ → Z.ValAt v x₁ R₁ →
        1/8*‖x₁-x₀‖ ≤ ‖R₁-R₀‖ := by
  obtain ⟨ρ₁,hρ₁,huniq⟩ := f.unique_near k fr ham0 ham1 hamg hlam0 hlam hT hTs β hβp hface ht₀ hβ0 κm
  obtain ⟨ρ₀,hρ₀,m₀,hm₀,hlow⟩ := beta_low β hβ0
  obtain ⟨ρ',⟨⟨q1,q2⟩,q3⟩,hρ'⟩ : ∃ ρ', ((ρ' < ρ₁/2 ∧ ρ' < ρ₀/2) ∧ |κm| *(2*ρ') < m₀) ∧ 0 < ρ' := by
    have h := (((small_eventually (fun x => x) continuous_id rfl (half_pos hρ₁)).and
      (small_eventually (fun x => x) continuous_id rfl (half_pos hρ₀))).and
      (small_eventually (fun x => |κm| *(2*x)) (by fun_prop) (by simp) hm₀)).and self_mem_nhdsWithin
    obtain ⟨x,hx,hx0⟩ := h.exists
    exact ⟨x,hx,hx0⟩
  refine ⟨ρ',hρ',fun O Λ r₀ r₁ δ Z hδ hr₁ κb hκ0 hκm hcov x₀ x₁ ⟨g₀⟩ ⟨g₁⟩ h₀ h₁ v hv R₀ R₁ hR₀ hR₁ => ?_⟩
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min (e/2) (min (g₀.m*ρ') (g₁.m*ρ')) with hε
  have hε0 : 0 < ε := lt_min (half_pos he) (lt_min (mul_pos g₀.pos hρ') (mul_pos g₁.pos hρ'))
  have hεe : ε ≤ e/2 := min_le_left _ _
  have hνν : ⟪X.ν,X.ν⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,X.unit]; norm_num
  have key {x R} (g : Grp X t₀ ρ' x) (hx : 0 ≤ ⟪X.ν,x⟫) (hg : ε ≤ g.m*ρ') (hR : Z.ValAt v x R) :
      Nonempty (Grp X t₀ ρ₁ (x+ε • X.ν)) ∧ 0 < ⟪X.ν,x+ε • X.ν⟫ ∧
      ∃ J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ fun _ => v), J.y ∈ Z.adm (fun _ => v) ∧ J.point = x+ε • X.ν ∧
        ‖J.image-R‖ ≤ ε := by
    obtain ⟨g'⟩ := g.shift hε0.le hg
    have hpos : 0 < ⟪X.ν,x+ε • X.ν⟫ := by rw [inner_add_right,inner_smul_right,hνν]; linarith
    obtain ⟨J,a1,_,a2⟩ := hcov _ (ang_const (f := f) (O := O) (r₀ := r₀) hamg hv) _ hpos fun i => by
      refine le_trans ?_ (g'.beta (β i) (hβp i))
      rw [g'.height,mul_left_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hlow i _ (g'.near.trans (by linarith)))) g'.pos.le
      calc κb*⟪X.ν,g'.y⟫ ≤ κb*(2*ρ') := mul_le_mul_of_nonneg_left (by have := g'.height_le ht₀; linarith) hκ0
        _ ≤ |κm| *(2*ρ') := mul_le_mul_of_nonneg_right (hκm.trans (le_abs_self _)) (by linarith)
        _ ≤ m₀ := q3.le
    refine ⟨⟨g'.mono (by linarith)⟩,hpos,J,a1,a2,?_⟩
    have := hR J a1
    rw [a2,add_sub_cancel_left,norm_smul,X.unit,mul_one,Real.norm_of_nonneg hε0.le] at this
    exact this
  obtain ⟨a1,a2,J₀,a3,a4,a5⟩ := key g₀ h₀ ((min_le_right _ _).trans (min_le_left _ _)) hR₀
  obtain ⟨b1,b2,J₁,b3,b4,b5⟩ := key g₁ h₁ ((min_le_right _ _).trans (min_le_right _ _)) hR₁
  obtain ⟨c,_,h⟩ := huniq O Λ r₀ r₁ δ Z (by linarith) hr₁ κb hκ0 hκm hcov _ _ a1 b1 a2 b2 v v hv hv J₀ a3 a4 J₁ b3 b4
  rw [sub_self,norm_zero,mul_zero,add_zero,add_sub_add_right_eq_sub] at h
  have h1 := norm_sub_le_norm_sub_add_norm_sub J₁.image R₁ J₀.image
  have h2 := norm_sub_le_norm_sub_add_norm_sub R₁ R₀ J₀.image
  rw [norm_sub_rev R₀] at h2
  linarith

end StripSetup
end PL

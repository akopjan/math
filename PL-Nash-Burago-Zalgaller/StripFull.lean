module

public import StripNew

@[expose] public section

/-! The strip map near one contact centre with old and new marks (§9). For every
fixed accuracy and all sufficiently small cuts `R`, the points which are admissible
for all marks lie above `.95 R`, and there the derivative satisfies condition (27)
for the complete list of active marks. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL
/-- Sums over marks of two kinds, when no mark of the second kind is active. -/
theorem inactive_slope_aux {κ α E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : κ → E} {q : κ → F} {p' : κ ⊕ α → E}
    {q' : κ ⊕ α → F} (hp : ∀ i, p' (Sum.inl i) = p i) (hq : ∀ i, q' (Sum.inl i) = q i)
    {V : Finset α} {W : E} {Y : F} (R : E → F → Prop)
    (hin : ∀ a ∈ V, ‖Y-q' (Sum.inr a)‖ < ‖W-p' (Sum.inr a)‖)
    (hold : ∀ (I : Finset κ) (c : κ → ℝ), (∀ i ∈ I, ‖Y-q i‖ = ‖W-p i‖) →
      ∀ z v, z = ∑ i ∈ I, c i • (p i-W) → v = ∑ i ∈ I, c i • (q i-Y) → R z v)
    (I : Finset (κ ⊕ α)) (c : κ ⊕ α → ℝ) (hIV : ∀ a, Sum.inr a ∈ I → a ∈ V)
    (hI : ∀ s ∈ I, ‖Y-q' s‖ = ‖W-p' s‖) (z : E) (v : F) (hz : z = ∑ s ∈ I, c s • (p' s-W))
    (hv : v = ∑ s ∈ I, c s • (q' s-Y)) : R z v := by
  have hright : I.toRight = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have h := Finset.mem_toRight.mp ha
    exact (hin a (hIV a h)).ne (hI (Sum.inr a) h)
  have hI2 : I.toLeft.disjSum ∅ = I := by rw [← hright]; exact Finset.toLeft_disjSum_toRight
  have h1 : z = ∑ i ∈ I.toLeft, c (Sum.inl i) • (p i-W) := by
    rw [hz]
    conv_lhs => rw [← hI2]
    rw [Finset.sum_disjSum,Finset.sum_empty,add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]
  have h2 : v = ∑ i ∈ I.toLeft, c (Sum.inl i) • (q i-Y) := by
    rw [hv]
    conv_lhs => rw [← hI2]
    rw [Finset.sum_disjSum,Finset.sum_empty,add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [hq]
  refine hold I.toLeft (fun i => c (Sum.inl i)) (fun i hi => ?_) z v h1 h2
  have h := hI (Sum.inl i) (Finset.mem_toLeft.mp hi)
  rwa [hp,hq] at h

namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- A finite set of new marks in the face plane which represents every old
admissible point of `K`. -/
structure NewMarks (Z : ContactCenter n N ι) (ν : PL.𝔼 n) (U : PL.𝔼 n → PL.𝔼 N) (K : Set (PL.𝔼 n))
    (V : Finset (PL.𝔼 n)) : Prop where
  plane : ∀ a ∈ V, ⟪ν,a⟫ = 0
  adm : ∀ a ∈ V, ∀ i, ‖U a-Z.q i‖ ≤ ‖a-Z.p i‖
  exact : ∀ x ∈ K, ⟪ν,x⟫ = 0 → (∀ i, ‖U x-Z.q i‖ ≤ ‖x-Z.p i‖) → ∃ a ∈ V,
    (∀ᶠ z in 𝓝 x, ‖U z-U a‖ = ‖z-a‖) ∧
    ∀ i, ‖U x-Z.q i‖ = ‖x-Z.p i‖ → ‖U a-Z.q i‖ = ‖a-Z.p i‖

variable {Z : ContactCenter n N ι} {U P G : PL.𝔼 n → PL.𝔼 N} {κ ρ ρ₁ L θ c₀ : ℝ}

/-- New marks are marks of short joins. -/
theorem NewMarks.value {ν : PL.𝔼 n} {K : Set (PL.𝔼 n)} {V : Finset (PL.𝔼 n)}
    (hV : Z.NewMarks ν U K V) (hP : ∀ J : MarkedJoin Z.p Z.q U, P J.point = J.image)
    {a : PL.𝔼 n} (ha : a ∈ V) : P a = U a := by
  have h := hP (MarkedJoin.single Z.p Z.q U a (hV.adm a ha))
  rwa [MarkedJoin.single_point,MarkedJoin.single_image] at h

/-- Points just below the cut violate one of the new marks. -/
theorem eventually_violated (k : Kernel n) (hS : Z.Scale κ ρ ρ₁ L θ)
    (h : Z.StepLocal κ ρ ρ₁ θ c₀ U P) {ν : PL.𝔼 n} (hν : ‖ν‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/2) {C : ℝ} (hC : 0 ≤ C) (hεC : (C+2)^2*ε^10 ≤ 1/25) {ρs : ℝ} (hρs : ρs < ρ₁)
    {V : Finset (PL.𝔼 n)} (hV : Z.NewMarks ν U (closedBall Z.t₀ ρs) V) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∀ W ∈ closedBall Z.t₀ ρs,
      17/20*R ≤ ⟪ν,W⟫ → ⟪ν,W⟫ ≤ 19/20*R →
      ε*‖U ((mkStep ν hν ε R hε hε1 hR hR1).ctr W)-P ((mkStep ν hν ε R hε hε1 hR hR1).ctr W)‖ ≤
        C*(ε^6*⟪ν,W⟫) →
      (∀ i, ‖(mkStep ν hν ε R hε hε1 hR hR1).map k P U G W-Z.q i‖ ≤ ‖W-Z.p i‖) →
      ∃ a ∈ V, ‖W-a‖ < ‖(mkStep ν hν ε R hε hε1 hR hR1).map k P U G W-U a‖ := by
  have hP := h.lipP
  have hU := h.lipU
  by_contra hcon
  obtain ⟨u,hu,hu1⟩ := Filter.exists_seq_forall_of_frequently (Filter.not_eventually.mp hcon)
  simp only [not_forall] at hu1
  choose hR hR1 W hWK h1 h2 h3 h4 h5 using hu1
  obtain ⟨x,hx,φ,hφ,hWx⟩ := (isCompact_closedBall Z.t₀ ρs).tendsto_subseq hWK
  have hu0 : Tendsto (fun j => u (φ j)) atTop (𝓝 0) :=
    (hu.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  set S := fun j => mkStep ν hν ε (u (φ j)) hε hε1 (hR (φ j)) (hR1 (φ j)) with hSdef
  set r := fun j => ⟪ν,W (φ j)⟫ with hrdef
  have hr0 (j) : 0 < r j := by have := hR (φ j); have := h1 (φ j); dsimp only [r]; linarith
  have hrlim : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (hr0 j).le) (fun j => (h2 (φ j)).trans ?_) hu0
    have := hR (φ j); linarith
  have hνx : ⟪ν,x⟫ = 0 := by
    have q : Tendsto r atTop (𝓝 ⟪ν,x⟫) := tendsto_const_nhds.inner hWx
    exact tendsto_nhds_unique q hrlim
  have hXlim : Tendsto (fun j => (S j).ctr (W (φ j))) atTop (𝓝 x) := by
    have q1 : Tendsto (fun j => (S j).ctr (W (φ j))-W (φ j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) hu0
      change ‖W (φ j)+((S j).σ (r j)*(u (φ j)-r j)) • ν-W (φ j)‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,hν,mul_one,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (mkStep.σ_nonneg _)]
      have e1 : (S j).σ (r j) ≤ 1 := (mkStep.σ_le _).trans (pow_le_one₀ hε.le (by linarith))
      have e2 : |u (φ j)-r j| ≤ u (φ j) := by
        have := hR (φ j)
        have := hr0 j
        have : r j ≤ 19/20*u (φ j) := h2 (φ j)
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_of_le_one_left (abs_nonneg _) e1).trans e2
    have q2 := q1.add hWx
    simpa using q2
  have hμlim : Tendsto (fun j => ε^6*r j) atTop (𝓝 0) := by simpa using hrlim.const_mul (ε^6)
  have hμ0 (j) : 0 < ε^6*r j := mul_pos (by positivity) (hr0 j)
  have hxb : x ∈ ball Z.t₀ ρ₁ := closedBall_subset_ball hρs hx
  -- both maps agree in the limit
  have hclean : U x = P x := by
    have q1 : Tendsto (fun j => ε*‖U ((S j).ctr (W (φ j)))-P ((S j).ctr (W (φ j)))‖) atTop
        (𝓝 (ε*‖U x-P x‖)) :=
      (((hU.continuous.tendsto x).comp hXlim).sub ((hP.continuous.tendsto x).comp hXlim)).norm.const_mul ε
    have q2 : ε*‖U x-P x‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto' q1 (by simpa using hμlim.const_mul C) fun j => h3 (φ j)
    have q3 : ‖U x-P x‖ = 0 := by
      have := norm_nonneg (U x-P x)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp q3)
  have hBlim : Tendsto (fun j => k.blend P U (ε^2) ((S j).ctr (W (φ j))) (ε^6*r j)) atTop (𝓝 (U x)) := by
    have q1 {f : PL.𝔼 n → PL.𝔼 N} (hf : LipschitzWith 1 f) :
        Tendsto (fun j => k.avg f ((S j).ctr (W (φ j))) (ε^6*r j)) atTop (𝓝 (f x)) := by
      have e1 : Tendsto (fun j => k.avg f ((S j).ctr (W (φ j))) (ε^6*r j)-f ((S j).ctr (W (φ j)))) atTop
          (𝓝 0) := squeeze_zero_norm (fun j => k.avg_sub_le hf _ (hμ0 j).le) hμlim
      simpa using e1.add ((hf.continuous.tendsto x).comp hXlim)
    have q2 := ((q1 hP).const_smul (1-ε^2)).add ((q1 hU).const_smul (ε^2))
    have q3 : (1-ε^2) • P x+ε^2 • U x = U x := by rw [hclean]; module
    rw [q3] at q2
    exact q2
  have hmap (j) (h8 : r j ≤ ε^8) : (S j).map k P U G (W (φ j)) =
      (1-u (φ j)^3) • k.blend P U (ε^2) ((S j).ctr (W (φ j))) (ε^6*r j) := mkStep.map_low k P U G h8
  have hr8 : ∀ᶠ j in atTop, r j ≤ ε^8 :=
    (hrlim.eventually_lt_const (by positivity : 0 < ε^8)).mono fun _ hj => hj.le
  have hmlim : Tendsto (fun j => (S j).map k P U G (W (φ j))) atTop (𝓝 (U x)) := by
    have q1 : Tendsto (fun j => (1-u (φ j)^3) • k.blend P U (ε^2) ((S j).ctr (W (φ j))) (ε^6*r j)) atTop
        (𝓝 ((1-(0:ℝ)^3) • U x)) := (tendsto_const_nhds.sub (hu0.pow 3)).smul hBlim
    have q2 : (1-(0:ℝ)^3) • U x = U x := by norm_num
    rw [q2] at q1
    refine q1.congr' ?_
    filter_upwards [hr8] with j hj using (hmap j hj).symm
  have hadm (i : ι) : ‖U x-Z.q i‖ ≤ ‖x-Z.p i‖ :=
    le_of_tendsto_of_tendsto' ((hmlim.sub_const _).norm) ((hWx.sub_const _).norm) fun j => h4 (φ j) i
  -- the new mark
  obtain ⟨a,ha,hUa,hacta⟩ := hV.exact x hx hνx hadm
  have hPa := exact_near_clean hS h hxb hclean hUa hacta
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hPa.and hUa)
  set M := ‖U x-U a‖*‖U x‖+1 with hM
  have hM0 : 0 ≤ M := by positivity
  have e1 : ∀ᶠ j in atTop, ‖(S j).ctr (W (φ j))-x‖+ε^6*r j < δ := by
    have q := ((hXlim.sub_const x).norm).add hμlim
    simp only [sub_self,norm_zero,add_zero] at q
    exact q.eventually_lt_const hδ
  have e2 : ∀ᶠ j in atTop, ‖k.blend P U (ε^2) ((S j).ctr (W (φ j))) (ε^6*r j)-U a‖*
      ‖k.blend P U (ε^2) ((S j).ctr (W (φ j))) (ε^6*r j)‖ < M :=
    (((hBlim.sub_const (U a)).norm).mul hBlim.norm).eventually_lt_const (by rw [hM]; linarith)
  have e3 : ∀ᶠ j in atTop, 2*M*u (φ j) < ε^2/50 := by
    have q := hu0.const_mul (2*M)
    rw [mul_zero] at q
    exact q.eventually_lt_const (by positivity)
  obtain ⟨j,⟨⟨hj1,hj2⟩,hj3⟩,hj8⟩ := (((e1.and e2).and e3).and hr8).exists
  have hsub (Y) (hY : Y ∈ ball ((S j).ctr (W (φ j))) (ε^6*r j)) : Y ∈ ball x δ := by
    rw [mem_ball,dist_eq_norm] at hY ⊢
    have := norm_sub_le_norm_sub_add_norm_sub Y ((S j).ctr (W (φ j))) x
    linarith
  exact h5 (φ j) ⟨a,ha,new_violated k hP hU hj8 (h1 _) (h2 _) (hV.plane a ha)
    (fun Y hY => (hball Y (hsub Y hY)).1) (fun Y hY => (hball Y (hsub Y hY)).2) hC (h3 _) hεC hj2.le hj3.le⟩

/-- All marks, old and new. -/
def allP (Z : ContactCenter n N ι) : ι ⊕ PL.𝔼 n → PL.𝔼 n := Sum.elim Z.p id
def allQ (Z : ContactCenter n N ι) (U : PL.𝔼 n → PL.𝔼 N) : ι ⊕ PL.𝔼 n → PL.𝔼 N := Sum.elim Z.q U

/-- What is known about the strip map at one point which is admissible for all marks. -/
structure FullOut (Z : ContactCenter n N ι) (ν : PL.𝔼 n) (f : PL.𝔼 n → PL.𝔼 N) (U : PL.𝔼 n → PL.𝔼 N)
    (V : Finset (PL.𝔼 n)) (R T lam ϑ : ℝ) (Jok : (PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N) → Prop)
    (W : PL.𝔼 n) : Prop where
  high : 19/20*R ≤ ⟪ν,W⟫
  deriv : ∃ D : PL.𝔼 n →L[ℝ] PL.𝔼 N, HasFDerivAt f D W ∧ (∀ z, z ≠ 0 → ‖D z‖ < ‖z‖) ∧
    (∀ (I : Finset (ι ⊕ PL.𝔼 n)) (c : ι ⊕ PL.𝔼 n → ℝ), (∀ a, Sum.inr a ∈ I → a ∈ V) →
      (∀ s ∈ I, ‖f W-Z.allQ U s‖ = ‖W-Z.allP s‖) →
      ∀ z v, z = ∑ s ∈ I, c s • (Z.allP s-W) → v = ∑ s ∈ I, c s • (Z.allQ U s-f W) →
        ‖v‖ = ‖z‖ ∧ ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2)) ∧
    ∀ J₀, Jok J₀ → ∀ z, ‖D z-J₀ z‖ ≤ 2*lam*‖z‖
  act : ∀ i, ‖f W-Z.q i‖ = ‖W-Z.p i‖ → Z.Act i
  rigid : ∀ s s', (∀ a, s = Sum.inr a → a ∈ V) → (∀ a, s' = Sum.inr a → a ∈ V) →
    ‖f W-Z.allQ U s‖ = ‖W-Z.allP s‖ → ‖f W-Z.allQ U s'‖ = ‖W-Z.allP s'‖ →
    ‖Z.allP s-Z.allP s'‖ = ‖Z.allQ U s-Z.allQ U s'‖
  common : ∃ y ∈ closedBall Z.t₀ ϑ, ∀ a ∈ V, ‖f W-U a‖ = ‖W-a‖ → ‖U y-U a‖ = ‖y-a‖
  inactive : 11/10*R ≤ ⟪ν,W⟫ → ∀ a ∈ V, ‖f W-U a‖ < ‖W-a‖

/-- A set of small mass misses a point with all almost sure properties. -/
theorem exists_good {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {B : Set Ω} (hB : ℙ.real B < 1) {p : Ω → Prop} (hp : ∀ᵐ ω ∂ℙ, p ω) : ∃ ω, ω ∉ B ∧ p ω := by
  by_contra hcon
  push_neg at hcon
  have h1 : B =ᵐ[ℙ] univ := by
    filter_upwards [hp] with ω hω
    constructor
    · intro _; exact mem_univ _
    · intro _
      by_contra h2
      exact hcon ω h2 hω
  rw [measureReal_congr h1,probReal_univ] at hB
  exact lt_irrefl _ hB

/-- The share of pieces on which an active new mark is not exact tends to zero with the cut. -/
theorem eventually_new_share (k : Kernel n) (h : Z.StepLocal κ ρ ρ₁ θ c₀ U P)
    (hgap : ∀ (a : PL.𝔼 n) (b : PL.𝔼 N), ∃ g > 0, ∀ᵐ Y, Y ∈ ball Z.t₀ ρ₁ →
      Kernel.miss P a b Y = 0 ∨ g ≤ ‖Kernel.miss P a b Y‖)
    {ν : PL.𝔼 n} (hν : ‖ν‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) {a : PL.𝔼 n} (ha : ⟪ν,a⟫ = 0)
    (hPa : P a = U a) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∀ W,
      17/20*R ≤ ⟪ν,W⟫ → ⟪ν,W⟫ ≤ 11/10*R →
      closedBall ((mkStep ν hν ε R hε hε1 hR hR1).ctr W) (2*(ε^6*⟪ν,W⟫)) ⊆ ball Z.t₀ ρ₁ →
      ‖(mkStep ν hν ε R hε hε1 hR hR1).map k P U G W-U a‖ = ‖W-a‖ →
      k.law.real {x | Kernel.miss P a (U a)
        ((mkStep ν hν ε R hε hε1 hR hR1).ctr W+(ε^6*⟪ν,W⟫) • x) ≠ 0} ≤ m := by
  have hP := h.lipP
  have hU := h.lipU
  obtain ⟨g,hg,hgap⟩ := hgap a (U a)
  set L₁ := max 1 (ρ₁+‖Z.t₀-a‖) with hL₁
  have hL1 : 1 ≤ L₁ := le_max_left _ _
  have hL0 : 0 < L₁ := by linarith
  set M := ‖U a‖^2 with hM
  set K := (10+4*M)/(4*L₁*ε^6) with hK
  have hK0 : 0 < K := by positivity
  have h1 : ∀ᶠ R in 𝓝[>] (0:ℝ), 8*k.radC*L₁^2/g^2*Real.sqrt (K*R) < m :=
    small_eventually (fun R => 8*k.radC*L₁^2/g^2*Real.sqrt (K*R)) (by fun_prop) (by simp) hm
  have h2 : ∀ᶠ R in 𝓝[>] (0:ℝ), K*R < 1 := small_eventually (fun R => K*R) (by fun_prop) (by simp) one_pos
  have h3 : ∀ᶠ R in 𝓝[>] (0:ℝ), 11/10*R < ε^8 :=
    small_eventually (fun R => 11/10*R) (by fun_prop) (by simp) (by positivity)
  filter_upwards [h1,h2,h3] with R e1 e2 e3 hR hR1 W hW1 hW2 hball hact
  have hPs (Y) : ‖P Y-U a‖ ≤ ‖Y-a‖ := by rw [← hPa]; exact lip_norm hP Y a
  have hr : 0 < ⟪ν,W⟫ := by linarith
  set μ := ε^6*⟪ν,W⟫ with hμ
  have hμ0 : 0 < μ := by positivity
  have hd := new_defect (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) (G := G) k hP hU
    (hW2.trans e3.le) hW1 hW2 ha hPs (fun Y => lip_norm hU Y a) (le_refl M) hact.ge
  set X := (mkStep ν hν ε R hε hε1 hR hR1).ctr W with hX
  have hμ1 : μ ≤ L₁ := by
    refine le_trans ?_ hL1
    have q1 : ε^6 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    have q2 : ⟪ν,W⟫ ≤ 1 := by linarith
    exact mul_le_one₀ q1 hr.le q2
  have hsub : ball X μ ⊆ ball Z.t₀ ρ₁ :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hball)
  refine (k.bad_mass hP a (U a) X hμ0 hμ1 hg (mul_pos hK0 hR) e2.le ?_ ?_ ?_ (fun Y _ => hPs Y) ?_).trans e1.le
  · filter_upwards [h.isoP] with Y hY hYb using hY (hsub hYb)
  · filter_upwards [hgap] with Y hY hYb using hY (hsub hYb)
  · intro Y hY
    have q1 : ‖Y-a‖ ≤ L₁ := by
      have q2 := hball hY
      rw [mem_ball,dist_eq_norm] at q2
      have q3 := norm_sub_le_norm_sub_add_norm_sub Y Z.t₀ a
      exact le_trans (by linarith) (le_max_right _ _)
    exact ⟨q1,(hPs Y).trans q1⟩
  · refine hd.trans (le_of_eq ?_)
    rw [hK,hμ]; field_simp

/-- With inactive new marks only the old marks enter the slope estimate. -/
theorem inactive_slope {U : PL.𝔼 n → PL.𝔼 N} {V : Finset (PL.𝔼 n)} {T : ℝ} {W : PL.𝔼 n} {Y : PL.𝔼 N}
    (D : PL.𝔼 n →L[ℝ] PL.𝔼 N) (hin : ∀ a ∈ V, ‖Y-U a‖ < ‖W-a‖)
    (hold : ∀ (I : Finset ι) (c : ι → ℝ), (∀ i ∈ I, ‖Y-Z.q i‖ = ‖W-Z.p i‖) →
      ∀ z v, z = ∑ i ∈ I, c i • (Z.p i-W) → v = ∑ i ∈ I, c i • (Z.q i-Y) →
        ‖v‖ = ‖z‖ ∧ ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2)) :
    ∀ (I : Finset (ι ⊕ PL.𝔼 n)) (c : ι ⊕ PL.𝔼 n → ℝ), (∀ a, Sum.inr a ∈ I → a ∈ V) →
      (∀ s ∈ I, ‖Y-Z.allQ U s‖ = ‖W-Z.allP s‖) →
      ∀ z v, z = ∑ s ∈ I, c s • (Z.allP s-W) → v = ∑ s ∈ I, c s • (Z.allQ U s-Y) →
        ‖v‖ = ‖z‖ ∧ ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2) :=
  inactive_slope_aux (p := Z.p) (q := Z.q) (p' := Z.allP) (q' := Z.allQ U) (fun _ => rfl) (fun _ => rfl)
    (fun z v => ‖v‖ = ‖z‖ ∧ ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2)) hin hold
theorem inactive_rigid {U : PL.𝔼 n → PL.𝔼 N} {V : Finset (PL.𝔼 n)} {W : PL.𝔼 n} {Y : PL.𝔼 N}
    (hin : ∀ a ∈ V, ‖Y-U a‖ < ‖W-a‖) (hact : ∀ i, ‖Y-Z.q i‖ = ‖W-Z.p i‖ → Z.Act i) :
    ∀ s s', (∀ a, s = Sum.inr a → a ∈ V) → (∀ a, s' = Sum.inr a → a ∈ V) →
      ‖Y-Z.allQ U s‖ = ‖W-Z.allP s‖ → ‖Y-Z.allQ U s'‖ = ‖W-Z.allP s'‖ →
      ‖Z.allP s-Z.allP s'‖ = ‖Z.allQ U s-Z.allQ U s'‖ := by
  intro s s' hs hs' ha ha'
  rcases s with i | a
  · rcases s' with j | b
    · exact Z.rigid (hact i ha) (hact j ha')
    · exact ((hin b (hs' b rfl)).ne ha').elim
  · exact ((hin a (hs a rfl)).ne ha).elim

set_option maxHeartbeats 16000000 in
/-- The strip map near one contact centre, with all marks. -/
theorem exists_local_full (k : Kernel n) (hn : 0 < n) (hle : n ≤ N) (Z : ContactCenter n N ι)
    {ν : PL.𝔼 n} (hν : ‖ν‖ = 1) (haxis : ∀ i, ⟪ν,Z.p i⟫ = 0) (ht₀ : ⟪ν,Z.t₀⟫ = 0)
    {G : PL.𝔼 n → PL.𝔼 N} (hG0 : G Z.t₀ = Z.z₀) (hGd : ∀ᶠ y in 𝓝 Z.t₀, DifferentiableAt ℝ G y)
    (hGc : ContinuousAt (fderiv ℝ G) Z.t₀) {η g₀ : ℝ} (hT : Z.Tangent (fderiv ℝ G Z.t₀) η g₀)
    {κ : ℝ} (hκ : 0 < κ) {T lam : ℝ} (hT4 : 4*η^2 < T) (hT1 : T ≤ 1) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) {Ω : Set (PL.𝔼 n)} (hΩ : Ω ∈ 𝓝 Z.t₀) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hGΩ : ∀ y ∈ Ω, ∀ y' ∈ Ω, ‖G y-G y'‖ ≤ c*‖y-y'‖) {ρD : ℝ} (hρD : 0 < ρD) :
    ∃ ρ' > 0, ∃ ρs > 0, ∃ ϑ > 0, ∃ C > 0, (ρ' ≤ ρD ∧ ϑ ≤ ρ' ∧ closedBall Z.t₀ ρs ⊆ Ω) ∧ ∃ ε₀ > 0, ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1/2), ε ≤ ε₀ →
      ∀ U : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 U → ∀ m : Z.PieceMap κ ρ' U,
      (∀ y ∈ ball Z.t₀ ρ', ‖U y-G y‖ ≤ ε^20) → ∀ P : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 P →
      (∀ J : MarkedJoin Z.p Z.q U, P J.point = J.image) →
      ∀ V : Finset (PL.𝔼 n), Z.NewMarks ν U (closedBall Z.t₀ ρs) V →
      (∀ a ∈ V, a ∈ Ω ∧ ‖U a-G a‖ ≤ ε^20) →
      ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∀ W ∈ ball Z.t₀ ρs, 17/20*R ≤ ⟪ν,W⟫ →
      (∀ i, ‖(mkStep ν hν ε R hε hε1 hR hR1).map k P U G W-Z.q i‖ ≤ ‖W-Z.p i‖) →
      (∀ a ∈ V, ‖(mkStep ν hν ε R hε hε1 hR hR1).map k P U G W-U a‖ ≤ ‖W-a‖) →
      FullOut Z ν ((mkStep ν hν ε R hε hε1 hR hR1).map k P U G) U V R T lam ϑ (fun J₀ =>
        m.Controlled J₀ lam ∧ ∀ z, ‖fderiv ℝ G Z.t₀ z-J₀ z‖ ≤ lam*‖z‖) W ∧
      (⟪ν,W⟫ ≤ 2*ε^8 → ‖G ((mkStep ν hν ε R hε hε1 hR hR1).ctr W)-
        (mkStep ν hν ε R hε hε1 hR hR1).core k P U W‖ ≤ C*ε^13) := by
  obtain ⟨ρ',hρ',ρa,hρa,m₀,hm₀,C,hC,κ₁,ρ₂,ρ₁,L,ϑ,c₀,hS,hρa1,⟨hm₀1,hρD1,hρD2⟩,ε₁,hε₁,hloc⟩ :=
    exists_local_out k hn hle Z hν haxis ht₀ hG0 hGd hGc hT hκ hT4 hT1 hlam hlam1 hρD
  obtain ⟨ρΩ,hρΩ,hΩb⟩ := Metric.mem_nhds_iff.mp hΩ
  set ρs := min ρa (ρΩ/2) with hρsdef
  have hρs : 0 < ρs := lt_min hρa (half_pos hρΩ)
  obtain ⟨ε₂,hε₂,hev⟩ := exists_small
    (p := fun ε => ((C+2)^2*ε^10 < 1/25 ∧ 5*ε^2 < 1-c) ∧ 4*ε^10 < ρΩ/2) (by
      have q1 := small_eventually (fun x => (C+2)^2*x^10) (by fun_prop) (by simp)
        (by norm_num : (0:ℝ) < 1/25)
      have q2 := small_eventually (fun x => 5*x^2) (by fun_prop) (by simp) (by linarith : 0 < 1-c)
      have q3 := small_eventually (fun x => 4*x^10) (by fun_prop) (by simp) (half_pos hρΩ)
      exact (q1.and q2).and q3)
  refine ⟨ρ',hρ',ρs,hρs,ϑ,hS.θ_pos,C,hC,⟨hρD1,hρD2,(closedBall_subset_ball (by
    have := min_le_right ρa (ρΩ/2); linarith)).trans hΩb⟩,min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro ε hε hε1 hεε U hU m hUG P hP hPJ V hV hVΩ
  obtain ⟨⟨v1,v2⟩,v3⟩ := hev ε hε (hεε.trans (min_le_right _ _))
  obtain ⟨hL,hgap,hpt⟩ := hloc ε hε hε1 (hεε.trans (min_le_left _ _)) U hU m hUG P hP hPJ
  have hρ₁ := hS.ρ₁_pos
  have hρs1 : ρs < ρ₁ := by have := min_le_left ρa (ρΩ/2); linarith
  have hPV (a) (ha : a ∈ V) : P a = U a := hV.value hPJ ha
  set M := ∑ a ∈ V, ‖U a‖^2 with hM
  have hMa (a) (ha : a ∈ V) : ‖U a‖^2 ≤ M :=
    Finset.single_le_sum (f := fun a => ‖U a‖^2) (fun _ _ => sq_nonneg _) ha
  have h1 := eventually_violated (G := G) k hS hL hν hε hε1 hC.le v1.le hρs1 hV
  have hcard : (0:ℝ) < 2*(V.card+1) := by positivity
  have h2 := (Finset.eventually_all V).mpr fun a ha => eventually_new_share (G := G) k hL hgap hν hε hε1
    (hV.plane a ha) (hPV a ha) (div_pos hm₀ hcard)
  have h3 : ∀ᶠ R in 𝓝[>] (0:ℝ), R < ε^9 := small_eventually (fun R => R) continuous_id rfl (by positivity)
  have h4 : ∀ᶠ R in 𝓝[>] (0:ℝ), 2*M*R < ε^2/50 :=
    small_eventually (fun R => 2*M*R) (by fun_prop) (by simp) (by positivity)
  have h5 : ∀ᶠ R in 𝓝[>] (0:ℝ), 11/10*R < ε^8 :=
    small_eventually (fun R => 11/10*R) (by fun_prop) (by simp) (by positivity)
  filter_upwards [h1,h2,h3,h4,h5] with R r1 r2 r3 r4 r5 hR hR1 W hW hRW hold hnew
  set S := mkStep ν hν ε R hε hε1 hR hR1 with hSdef
  have hO := hpt R hR hR1 r3.le W (ball_subset_ball (min_le_left _ _) hW) hRW fun i _ => hold i
  have hr : 0 < ⟪ν,W⟫ := by linarith
  have hXΩ : S.ctr W ∈ Ω := by
    apply hΩb
    have q1 := mkStep.ctr_sub (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) (W := W) hr
      (by change R ≤ 2*⟪ν,W⟫; linarith)
    have q2 := norm_sub_le_norm_sub_add_norm_sub (S.ctr W) W Z.t₀
    have q3 := min_le_right ρa (ρΩ/2)
    rw [mem_ball,dist_eq_norm] at hW ⊢
    linarith
  refine ⟨?_,fun h => hO.jump h⟩
  have hhigh : 19/20*R ≤ ⟪ν,W⟫ := by
    by_contra hh
    push_neg at hh
    have h8 : ⟪ν,W⟫ ≤ ε^8 := by linarith
    obtain ⟨a,ha,h9⟩ := r1 hR hR1 W (ball_subset_closedBall hW) hRW hh.le (hO.gap h8) hold
    exact absurd (hnew a ha) (not_le.mpr h9)
  have hinact (h : 11/10*R ≤ ⟪ν,W⟫) (a) (ha : a ∈ V) : ‖S.map k P U G W-U a‖ < ‖W-a‖ := by
    refine new_inactive k hP hU h (hV.plane a ha)
      (fun Y => by rw [← hPV a ha]; exact lip_norm hP Y a) (fun Y => lip_norm hU Y a) hc0 hc1 ?_ v2
      (hMa a ha) r4.le
    have e1 := hGΩ _ hXΩ a (hVΩ a ha).1
    have e2 := norm_sub_le_norm_sub_add_norm_sub (G (S.ctr W)) (G a) (U a)
    rw [norm_sub_rev (G a)] at e2
    linarith [(hVΩ a ha).2]
  obtain ⟨D,hD,hDs,hDold,hDnew,hDJ⟩ := hO.deriv
  rcases lt_or_ge ⟪ν,W⟫ (11/10*R) with hlow | hlow
  · -- near the cut
    have h8 : ⟪ν,W⟫ ≤ ε^8 := by linarith
    set F := S.map k P U G W with hF
    set X := S.ctr W with hX
    set μ := ε^6*⟪ν,W⟫ with hμ
    have hμ0 : 0 < μ := by positivity
    let A := V.filter fun a => ‖F-U a‖ = ‖W-a‖
    let I₀ : Finset ι := Finset.univ.filter fun i => ‖F-Z.q i‖ = ‖W-Z.p i‖
    let bad : ι ⊕ PL.𝔼 n → Set (PL.𝔼 n) := fun s =>
      {x | Kernel.miss P (Z.allP s) (Z.allQ U s) (X+μ • x) ≠ 0}
    let B : Set (PL.𝔼 n) := {x | ∃ s ∈ I₀.disjSum A, x ∈ bad s}
    have hB : k.law.real B ≤ m₀ := by
      have q1 : B ⊆ {x | ∃ i ∈ I₀, Kernel.miss P (Z.p i) (Z.q i) (X+μ • x) ≠ 0} ∪
          ⋃ a ∈ A, {x | Kernel.miss P a (U a) (X+μ • x) ≠ 0} := by
        rintro x ⟨s,hs,hx⟩
        rcases Finset.mem_disjSum.mp hs with ⟨i,hi,rfl⟩ | ⟨a,ha,rfl⟩
        · exact Or.inl ⟨i,hi,hx⟩
        · exact Or.inr (mem_iUnion₂.mpr ⟨a,ha,hx⟩)
      have q2 : k.law.real {x | ∃ i ∈ I₀, Kernel.miss P (Z.p i) (Z.q i) (X+μ • x) ≠ 0} ≤ m₀/2 :=
        hO.share h8 I₀ fun i hi => (Finset.mem_filter.mp hi).2
      have q3 : k.law.real (⋃ a ∈ A, {x | Kernel.miss P a (U a) (X+μ • x) ≠ 0}) ≤ m₀/2 := by
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        have e1 : ∑ a ∈ A, k.law.real {x | Kernel.miss P a (U a) (X+μ • x) ≠ 0} ≤
            ∑ _a ∈ A, m₀/(2*(V.card+1)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha1,ha2⟩ := Finset.mem_filter.mp ha
          exact r2 a ha1 hR hR1 W hRW hlow.le hO.ball ha2
        refine e1.trans ?_
        rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hcard]
        have e2 : (A.card:ℝ) ≤ V.card := by exact_mod_cast Finset.card_filter_le _ _
        nlinarith
      have q4 := (measureReal_mono (μ := k.law) q1 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      linarith
    have hsub : ball X μ ⊆ ball Z.t₀ ρ₁ :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall
        (by change μ ≤ 2*(ε^6*⟪ν,W⟫); linarith)).trans hO.ball)
    obtain ⟨x,hxB,hx1,hxi⟩ := exists_good k.law (B := B) (by linarith)
      (p := fun x => ‖x‖ < 1 ∧ ∀ v, ‖fderiv ℝ P (X+μ • x) v‖ = ‖v‖) (by
        filter_upwards [k.law_ball,k.ae_shift hL.isoP X hμ0] with x hx hx2
        refine ⟨hx,hx2 (hsub ?_)⟩
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ0.le]
        nlinarith)
    set Y := X+μ • x with hY
    have hYb : Y ∈ ball Z.t₀ ρ₁ := by
      refine hsub ?_
      rw [mem_ball,dist_eq_norm,hY,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ0.le]
      nlinarith
    have hgood (s) (hs : s ∈ I₀.disjSum A) : fderiv ℝ P Y (Z.allP s-Y) = Z.allQ U s-P Y := by
      have q1 : Kernel.miss P (Z.allP s) (Z.allQ U s) Y = 0 := by
        by_contra hne; exact hxB ⟨s,hs,hne⟩
      unfold Kernel.miss at q1
      rw [← neg_sub Y,map_neg,sub_eq_zero.mp q1,neg_sub]
    have hmem (s : ι ⊕ PL.𝔼 n) (hs : ∀ a, s = Sum.inr a → a ∈ V)
        (hact : ‖F-Z.allQ U s‖ = ‖W-Z.allP s‖) : s ∈ I₀.disjSum A := by
      rcases s with i | a
      · exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hact⟩)
      · exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hs a rfl,hact⟩)
    have hrig (s) (hs : s ∈ I₀.disjSum A) (s') (hs' : s' ∈ I₀.disjSum A) :
        ‖Z.allP s-Z.allP s'‖ = ‖Z.allQ U s-Z.allQ U s'‖ := by
      have q1 : Z.allQ U s-Z.allQ U s' = fderiv ℝ P Y (Z.allP s-Z.allP s') := by
        have q2 : Z.allP s-Z.allP s' = (Z.allP s-Y)-(Z.allP s'-Y) := by abel
        rw [q2,map_sub,hgood s hs,hgood s' hs']; abel
      rw [q1,hxi]
    refine ⟨hhigh,⟨D,hD,hDs,?_,hDJ⟩,hO.act,?_,?_,fun h => (not_le.mpr hlow h).elim⟩
    · intro I c hIV hI z v hz hv
      have hIm (s) (hs : s ∈ I) : s ∈ I₀.disjSum A := hmem s (fun a ha => hIV a (ha ▸ hs)) (hI s hs)
      have hvz : ‖v‖ = ‖z‖ := by
        rw [hz,hv]
        refine norm_sum_of_rigid I _ _ c (fun s hs => ?_) (fun s hs s' hs' => ?_)
        · rw [norm_sub_rev,hI s hs,norm_sub_rev]
        · rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
          exact (hrig s (hIm s hs) s' (hIm s' hs')).symm
      refine ⟨hvz,hDnew h8 (ι ⊕ PL.𝔼 n) I Z.allP (Z.allQ U) c (fun s hs => ?_) ?_ z v hz hv hvz⟩
      · rcases s with i | a
        · exact haxis i
        · exact hV.plane a (hIV a hs)
      · refine (measureReal_mono (μ := k.law) ?_ (measure_ne_top _ _)).trans hB
        rintro x ⟨s,hs,hx⟩
        exact ⟨s,hIm s hs,hx⟩
    · intro s s' hs hs' ha ha'
      exact hrig s (hmem s hs ha) s' (hmem s' hs' ha')
    · obtain ⟨J,hJ⟩ := hL.joins Y hYb
      refine ⟨J.y,by rw [mem_closedBall,dist_eq_norm]; exact hJ.near,fun a ha hact => ?_⟩
      have q1 := hgood (Sum.inr a) (hmem _ (fun b hb => by cases hb; exact ha) hact)
      change fderiv ℝ P Y (a-Y) = U a-P Y at q1
      have q2 : ‖P Y-U a‖ = ‖Y-a‖ := by rw [norm_sub_rev,← q1,hxi,norm_sub_rev]
      have q3 := J.defect_at a (U a)
      rw [hJ.point,hJ.image,q2,sub_self] at q3
      have q4 : 0 ≤ ∑ i, J.weight (some i)*(‖Z.p i-a‖^2-‖Z.q i-U a‖^2) := by
        refine Finset.sum_nonneg fun i _ => mul_nonneg (J.nonneg _) (sub_nonneg.mpr ?_)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [norm_sub_rev,norm_sub_rev (Z.p i)]
        exact hV.adm a ha i
      have q5 := pow_le_pow_left₀ (norm_nonneg _) (lip_norm hU J.y a) 2
      have q6 : ‖J.y-a‖^2-‖U J.y-U a‖^2 = 0 := by
        have q7 : 0 ≤ ‖J.y-a‖^2-‖U J.y-U a‖^2 := by linarith
        have q8 := mul_le_mul_of_nonneg_right hJ.half q7
        linarith
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith))
  · -- above the cut all new marks are inactive
    exact ⟨hhigh,⟨D,hD,hDs,inactive_slope _ (hinact hlow) hDold,hDJ⟩,hO.act,
      inactive_rigid (hinact hlow) hO.act,⟨Z.t₀,mem_closedBall_self hS.θ_pos.le,
        fun a ha hact => ((hinact hlow a ha).ne hact).elim⟩,fun _ => hinact hlow⟩
end ContactCenter
end PL

module

public import StripShort

@[expose] public section

/-! The finished strip map: the stage, the height of the cut and the amplitude are
fixed, and everything known at admissible points is collected in one structure. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

namespace StripSetup
variable {d N : ℕ} {ι : Type} [Fintype ι] {X : StripSetup d N ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam T : ℝ} {s : ℕ} {k : Kernel d} {f : X.Family lam T s}

/-- The compact part of the strip which is covered by the centres. -/
def Family.core (f : X.Family lam T s) : Set (PL.𝔼 d) := ⋃ t ∈ f.cen, closedBall t.1 (f.ρs t/2)

theorem Family.core_mem {W : PL.𝔼 d} (h : W ∈ f.core) : ∃ t ∈ f.cen, W ∈ closedBall t.1 (f.ρs t/2) := by
  obtain ⟨t,ht,h1⟩ := mem_iUnion₂.mp h
  exact ⟨t,ht,h1⟩

theorem Family.mem_core {W : PL.𝔼 d} {t : X.A} (ht : t ∈ f.cen) (h : W ∈ closedBall t.1 (f.ρs t/2)) :
    W ∈ f.core := mem_iUnion₂.mpr ⟨t,ht,h⟩

theorem Family.core_D {W : PL.𝔼 d} (h : W ∈ f.core) : W ∈ f.D := by
  obtain ⟨t,_,h1⟩ := Family.core_mem h
  exact f.ball_sub t (ball_subset_closedBall (f.half_mem t h1))

/-- Points of small height which are admissible for the old marks lie near the axis. -/
theorem Family.near_A (f : X.Family lam T s) {O : Set (PL.𝔼 d)} (hO : IsOpen O) (hAO : X.A ⊆ O) :
    ∃ e > 0, ∀ W ∈ f.core, 0 ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ e → ∀ Y, ‖Y-X.F W‖ ≤ e →
      (∀ i, ‖Y-X.q i‖ ≤ ‖W-X.p i‖) → W ∈ O := by
  suffices h : ∃ e > 0, ∀ t ∈ f.cen, ∀ α, 0 ≤ α → α ≤ e → ∀ W ∈ closedBall t.1 (f.ρs t/2),
      0 ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ α → ∀ Y, ‖Y-X.F W‖ ≤ α → (∀ i, ‖Y-X.q i‖ ≤ ‖W-X.p i‖) → W ∈ O by
    obtain ⟨e,he,h⟩ := h
    refine ⟨e,he,fun W hW h0 h1 Y hY hadm => ?_⟩
    obtain ⟨t,ht,hWt⟩ := Family.core_mem hW
    exact h t ht e he.le le_rfl W hWt h0 h1 Y hY hadm
  refine finset_unif f.cen fun t _ => ?_
  suffices h : ∃ e > 0, ∀ W ∈ closedBall t.1 (f.ρs t/2), ∀ α, 0 ≤ α → α ≤ e →
      0 ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ α → ∀ Y, ‖Y-X.F W‖ ≤ α → (∀ i, ‖Y-X.q i‖ ≤ ‖W-X.p i‖) → W ∈ O by
    obtain ⟨e,he,h⟩ := h
    exact ⟨e,he,fun α h0 h1 W hW => h W hW α h0 h1⟩
  refine compact_unif (isCompact_closedBall _ _) fun W₀ hW₀ => ?_
  by_cases hν0 : ⟪X.ν,W₀⟫ = 0
  swap
  · refine ⟨|⟪X.ν,W₀⟫|/2,half_pos (abs_pos.mpr hν0),fun W hW _ α _ h1 h2 h3 => ?_⟩
    exfalso
    simp only [mem_ball,dist_eq_norm] at hW
    have h4 := abs_real_inner_le_norm X.ν (W-W₀)
    rw [X.unit,one_mul,inner_sub_right] at h4
    have h5 := abs_sub_abs_le_abs_sub ⟪X.ν,W₀⟫ ⟪X.ν,W⟫
    rw [abs_sub_comm,abs_of_nonneg h2] at h5
    linarith
  by_cases hadm : ∀ i, ‖X.F W₀-X.q i‖ ≤ ‖W₀-X.p i‖
  · have hA : W₀ ∈ X.A := f.comp W₀ (f.ball_sub t (ball_subset_closedBall (f.half_mem t hW₀))) hν0 hadm
    obtain ⟨r,hr,h1⟩ := Metric.isOpen_iff.mp hO W₀ (hAO hA)
    exact ⟨r,hr,fun W hW _ _ _ _ _ _ _ _ _ => h1 hW⟩
  · push_neg at hadm
    obtain ⟨i,hi⟩ := hadm
    obtain ⟨e,he,h1⟩ := violated_near (X.F_cont (f.half_Ω t hW₀)) hi
    refine ⟨e,he,fun W hW _ α _ h2 _ _ Y hY hYa => ?_⟩
    exact absurd (hYa i) (not_le.mpr (h1 W hW Y (hY.trans h2)))

namespace Stage
variable {ε : ℝ} (S : Stage k f ε)

theorem vals_short (i j : ι ⊕ S.V) : ‖S.vals i-S.vals j‖ ≤ ‖S.pts i-S.pts j‖ := by
  have hV {a : PL.𝔼 d} (ha : a ∈ S.V) (i : ι) : ‖S.U a-X.q i‖ ≤ ‖a-X.p i‖ := by
    have h := (S.mem_V.mp ha).1.2.2
    rw [S.run_U,S.run_p,S.run_q] at h
    exact h i
  rcases i with i | a <;> rcases j with j | b
  · exact X.marks_short i j
  · change ‖X.q i-S.U b.1‖ ≤ ‖X.p i-b.1‖
    rw [norm_sub_rev,norm_sub_rev (X.p i)]; exact hV b.2 i
  · exact hV a.2 j
  · have := S.lipU.dist_le_mul a.1 b.1
    rwa [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at this

/-- Smoothness of the strip map with an angular term. -/
theorem Phi_smooth (fr : X.Frame H) {a : ℝ → ℝ} {R : ℝ} {hR : 0 < R} {hR1 : R ≤ 1/2} {W : PL.𝔼 d}
    {g : PL.𝔼 d → H} {m : WithTop ℕ∞} (hm : m ≤ ∞) (hW : W ∈ X.Ω)
    (hf : ContDiffAt ℝ ∞ (S.fmap R hR hR1) W) (hinj : Function.Injective (fderiv ℝ (S.fmap R hR hR1) W))
    (ha : ContDiffAt ℝ ∞ a ⟪X.ν,W⟫) (hg : ContDiffAt ℝ m g W) :
    ContDiffAt ℝ m (fun W => S.Phi fr a R hR hR1 W (g W)) W := by
  have h1 : ContDiffAt ℝ m (S.frame fr R hR hR1) W :=
    ((contDiffAt_orthQ (hf.fderiv_right (m := ∞) (by simp)) hinj).clm_comp
      (fr.smooth.contDiffAt (X.isOpen.mem_nhds hW))).of_le hm
  have h2 : ContDiffAt ℝ m (fun W : PL.𝔼 d => a ⟪X.ν,W⟫) W :=
    (ha.comp W (contDiff_const.inner ℝ contDiff_id).contDiffAt).of_le hm
  exact (hf.of_le hm).add (h2.smul (h1.clm_apply hg))

theorem Phi_deriv (fr : X.Frame H) {a : ℝ → ℝ} {R : ℝ} {hR : 0 < R} {hR1 : R ≤ 1/2} {W : PL.𝔼 d}
    {v : PL.𝔼 d → H} (hW : W ∈ X.Ω)
    (hf : ContDiffAt ℝ ∞ (S.fmap R hR hR1) W) (hinj : Function.Injective (fderiv ℝ (S.fmap R hR hR1) W))
    (ha : ContDiffAt ℝ ∞ a ⟪X.ν,W⟫) (hv : ContDiffAt ℝ 1 v W) :
    HasStrictFDerivAt (fun W => S.Phi fr a R hR hR1 W (⟪X.ν,W⟫ • v W))
      (angD (S.fmap R hR hR1) (S.frame fr R hR hR1) X.ν (⟪X.ν,W⟫*a ⟪X.ν,W⟫)
        (a ⟪X.ν,W⟫+⟪X.ν,W⟫*deriv a ⟪X.ν,W⟫) (v W) (fderiv ℝ v W) W) W := by
  have hg : ContDiffAt ℝ 1 (fun W : PL.𝔼 d => ⟪X.ν,W⟫ • v W) W :=
    (contDiff_const.inner ℝ contDiff_id).contDiffAt.smul hv
  have h0 := S.Phi_smooth fr (m := 1) (by simp) hW hf hinj ha hg
  have h1 : ContDiffAt ℝ 1 (S.frame fr R hR hR1) W :=
    (contDiffAt_orthQ (hf.fderiv_right (m := 1) (by simp)) hinj).clm_comp
      ((fr.smooth.contDiffAt (X.isOpen.mem_nhds hW)).of_le (by simp))
  have h2 := hasFDerivAt_ang (ν := X.ν) (hf.differentiableAt (by simp)) (h1.differentiableAt (by simp))
    (ha.differentiableAt (by simp)) (hv.differentiableAt (by simp)).hasFDerivAt
  have h3 : (fun W => S.fmap R hR hR1 W+(⟪X.ν,W⟫*a ⟪X.ν,W⟫) • S.frame fr R hR hR1 W (v W)) =
      fun W => S.Phi fr a R hR hR1 W (⟪X.ν,W⟫ • v W) := by
    funext W
    unfold Stage.Phi
    rw [map_smul,smul_smul,mul_comm]
  rw [h3] at h2
  exact h0.hasStrictFDerivAt' h2 (by simp)

end Stage

/-- A finished strip map with everything known at admissible points. Here `r₀` is the
height of the tube, the amplitude is one above the height `r₁`, and `O` is a prescribed
neighbourhood of the axis. -/
structure Final (k : Kernel d) (f : X.Family lam T s) (fr : X.Frame H) (O : Set (PL.𝔼 d))
    (am Λ r₀ r₁ δ : ℝ) where
  ε : ℝ
  S : Stage k f ε
  R : ℝ
  hR : 0 < R
  hR1 : R ≤ 1/2
  α : ℝ
  α_pos : 0 < α
  α_le : α ≤ 1
  ε_lt : ε < δ
  R_lt : R < δ
  low : 8*ε^8 < r₀ ∧ ∀ t ∈ f.cen, 4*ε^10 ≤ f.ρs t/2
  angle : ∀ t ∈ f.cen, ∀ W ∈ closedBall t.1 (f.ρs t/2), 17/20*R ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ r₀ →
    ∀ (v₀ : H) (L : PL.𝔼 d →L[ℝ] H), ‖v₀‖ ≤ am → ‖L‖ ≤ 1 →
    (∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W (⟪X.ν,W⟫ • v₀)-S.vals s‖ ≤ ‖W-S.pts s‖) →
    S.AngleOut R t W (S.Phi fr (ampl α Λ r₁) R hR hR1 W (⟪X.ν,W⟫ • v₀))
      (angD (S.fmap R hR hR1) (S.frame fr R hR hR1) X.ν
        (⟪X.ν,W⟫*ampl α Λ r₁ ⟪X.ν,W⟫) (ampl α Λ r₁ ⟪X.ν,W⟫+⟪X.ν,W⟫*deriv (ampl α Λ r₁) ⟪X.ν,W⟫) v₀ L W)
      (S.frame fr R hR hR1 W) (2*T) (4*lam) (ampl α Λ r₁ ⟪X.ν,W⟫) am
  near : ∀ W ∈ f.core, 17/20*R ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ r₀ → ∀ g : H, ‖g‖ ≤ am*⟪X.ν,W⟫ →
    (∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) → W ∈ O
  close : ∀ W ∈ f.core, 17/20*R ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ r₀ → ∀ g : H, ‖g‖ ≤ am*⟪X.ν,W⟫ →
    (∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) →
    ‖S.fmap R hR hR1 W-X.F W‖ ≤ f.C*ε^13+5*ε^10
  c₁ : ℝ
  c₁_nonneg : 0 ≤ c₁
  c₁_lt : c₁ < 1
  pair : ∀ W ∈ f.core, 17/20*R ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ r₀ → ∀ W' ∈ f.core, 17/20*R ≤ ⟪X.ν,W'⟫ → ⟪X.ν,W'⟫ ≤ r₀ →
    ∀ g g' : H, ‖g‖ ≤ am*⟪X.ν,W⟫ → ‖g'‖ ≤ am*⟪X.ν,W'⟫ →
      (∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) →
      (∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W' g'-S.vals s‖ ≤ ‖W'-S.pts s‖) →
      ∀ ℓ, ‖W-W'‖ ≤ ℓ → ‖g-g'‖ ≤ X.gap/8*ℓ →
      ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.Phi fr (ampl α Λ r₁) R hR hR1 W' g'‖ ≤ c₁*ℓ

set_option maxHeartbeats 1000000 in
/-- Existence of finished strip maps with arbitrarily small parameters. -/
theorem Family.exists_final (f : X.Family lam T s) (k : Kernel d) (fr : X.Frame H) (hT : 0 < T)
    (hηT : X.η^2 ≤ T) (hlam : 0 < lam) (hlam2 : 32*lam ≤ 1) {am : ℝ} (ham0 : 0 ≤ am) (ham1 : am ≤ 1)
    (hK1 : ampK*am ≤ X.gap/8) (hK2 : ampK*am ≤ 2*lam/16)
    (hst : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ 1/2 → ε ≤ ε₀ → Nonempty (Stage k f ε))
    {O : Set (PL.𝔼 d)} (hO : IsOpen O) (hAO : X.A ⊆ O) :
    ∃ r₀ > 0, r₀ ≤ 1 ∧ ∀ r₀' > 0, r₀' ≤ r₀ → ∀ Λ, 1 ≤ Λ → ∀ r₁, 0 < r₁ → r₁ ≤ r₀' → ∀ δ > 0,
      Nonempty (Final k f fr O am Λ r₀' r₁ δ) := by
  obtain ⟨ra,hra,hra1,hangle⟩ := f.exists_angle k fr hT hηT hlam hlam2 ham0 ham1 hK1 hK2
  obtain ⟨rb,hrb,hrb1,hpairs⟩ := f.exists_pairs k fr hlam hlam2 ham0 ham1 hK1
  obtain ⟨eA,heA,hnear⟩ := f.near_A hO hAO
  obtain ⟨ε₀,hε₀,hst⟩ := hst
  have hCf := f.C_pos
  refine ⟨min (min ra rb) (eA/2),lt_min (lt_min hra hrb) (half_pos heA),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hra1,fun r₀ hr₀ hr₀m Λ hΛ r₁ hr₁ hr₁0 δ hδ => ?_⟩
  have m1 : r₀ ≤ ra := (hr₀m.trans (min_le_left _ _)).trans (min_le_left _ _)
  have m2 : r₀ ≤ rb := (hr₀m.trans (min_le_left _ _)).trans (min_le_right _ _)
  have m3 : r₀ ≤ eA/2 := hr₀m.trans (min_le_right _ _)
  obtain ⟨εa,hεa,hangle⟩ := hangle Λ hΛ r₁ hr₁ (hr₁0.trans m1)
  obtain ⟨εb,hεb,hpairs⟩ := hpairs Λ hΛ r₁ hr₁ (hr₁0.trans m2)
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), (((ε < εa ∧ ε < εb) ∧ (ε < ε₀ ∧ ε < 1/2)) ∧
      ((ε < δ ∧ 8*ε^8 < r₀) ∧ f.C*ε^13+5*ε^10 < eA/2)) ∧ ∀ t ∈ f.cen, 4*ε^10 < f.ρs t/2 := by
    have q (a : ℝ) (ha : 0 < a) := small_eventually (fun x => x) continuous_id rfl ha
    refine ((((q _ hεa).and (q _ hεb)).and ((q _ hε₀).and (q _ (by norm_num)))).and
      (((q _ hδ).and (small_eventually (fun x => 8*x^8) (by fun_prop) (by simp) hr₀)).and
        (small_eventually (fun x => f.C*x^13+5*x^10) (by fun_prop) (by simp) (half_pos heA)))).and
      ((Finset.eventually_all f.cen).mpr fun t _ =>
        small_eventually (fun x => 4*x^10) (by fun_prop) (by simp) (half_pos (f.ρs_pos t)))
  obtain ⟨ε,⟨⟨⟨⟨e1,e2⟩,e3,e4⟩,⟨e5,e6⟩,e7⟩,e8⟩,hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  obtain ⟨S⟩ := hst ε hε e4.le e3.le
  have hR := (((hangle ε hε e1.le S).and (hpairs ε hε e2.le S)).and
    (Ioo_mem_nhdsGT (lt_min hδ (by norm_num : (0:ℝ) < 1/2)))).exists
  obtain ⟨R,⟨hRa,hRb⟩,hR,hRm⟩ := hR
  have hR1 : R ≤ 1/2 := hRm.le.trans (min_le_right _ _)
  obtain ⟨α,⟨hαa,c₁,hc0,hc1,hclose,hpair⟩,hα,hα1⟩ := (((hRa hR hR1).and (hRb hR hR1)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have hbox {W} (h : W ∈ f.core) (h1 : 17/20*R ≤ ⟪X.ν,W⟫) (h2 : ⟪X.ν,W⟫ ≤ r₀) : W ∈ Stage.box f R rb :=
    ⟨h,h1,h2.trans m2⟩
  refine ⟨{
    ε := ε
    S := S
    R := R
    hR := hR
    hR1 := hR1
    α := α
    α_pos := hα
    α_le := hα1.le
    ε_lt := e5
    R_lt := hRm.trans_le (min_le_left _ _)
    low := ⟨e6,fun t ht => (e8 t ht).le⟩
    angle := fun t ht W hW h1 h2 v₀ L hv hL hadm => ?_
    near := fun W hW h1 h2 g hg hadm => ?_
    close := fun W hW h1 h2 g hg hadm => hclose W (hbox hW h1 h2) g hg hadm
    c₁ := c₁
    c₁_nonneg := hc0
    c₁_lt := hc1
    pair := fun W hW h1 h2 W' hW' h1' h2' g g' hg hg' had had' ℓ hℓ hℓg =>
      hpair W (hbox hW h1 h2) W' (hbox hW' h1' h2') g g' hg hg' had had' ℓ hℓ hℓg }⟩
  · refine hαa t ht W hW h1 (h2.trans m1) v₀ L hv hL _ ?_ hadm
    unfold Stage.Phi
    rw [map_smul,smul_smul,mul_comm]
  · have h3 := hclose W (hbox hW h1 h2) g hg hadm
    have hr0 : 0 ≤ ⟪X.ν,W⟫ := by linarith
    refine hnear W hW hr0 (h2.trans (m3.trans (by linarith))) (S.Phi fr (ampl α Λ r₁) R hR hR1 W g) ?_
      (fun i => hadm (Sum.inl i))
    have h4 : S.Phi fr (ampl α Λ r₁) R hR hR1 W g-X.F W = (S.fmap R hR hR1 W-X.F W)+
        ampl α Λ r₁ ⟪X.ν,W⟫ • S.frame fr R hR hR1 W g := by unfold Stage.Phi; abel
    have h5 : ‖ampl α Λ r₁ ⟪X.ν,W⟫ • S.frame fr R hR hR1 W g‖ ≤ r₀ := by
      rw [norm_smul,Real.norm_of_nonneg (hα.le.trans (ampl_ge hα1.le))]
      calc _ ≤ 1*(1*⟪X.ν,W⟫) := mul_le_mul (ampl_le hα1.le)
            ((S.frame_norm fr (f.sub (Family.core_D hW)) g).trans (hg.trans
              (mul_le_mul_of_nonneg_right ham1 hr0))) (norm_nonneg _) zero_le_one
        _ ≤ r₀ := by linarith
    rw [h4]
    have h6 := norm_add_le (S.fmap R hR hR1 W-X.F W) (ampl α Λ r₁ ⟪X.ν,W⟫ • S.frame fr R hR hR1 W g)
    linarith

namespace Final
variable {fr : X.Frame H} {O : Set (PL.𝔼 d)} {am Λ r₀ r₁ δ : ℝ} (Z : Final k f fr O am Λ r₀ r₁ δ)

/-- The amplitude. -/
def a : ℝ → ℝ := ampl Z.α Λ r₁

/-- The strip map with the angular term `g`. -/
def Φ (W : PL.𝔼 d) (g : H) : PL.𝔼 N := Z.S.Phi fr Z.a Z.R Z.hR Z.hR1 W g

/-- Admissibility for all marks. -/
def Ok (W : PL.𝔼 d) (g : H) : Prop := ∀ s, ‖Z.Φ W g-Z.S.vals s‖ ≤ ‖W-Z.S.pts s‖

theorem a_ge (r : ℝ) : Z.α ≤ Z.a r := ampl_ge Z.α_le
theorem a_le (r : ℝ) : Z.a r ≤ 1 := ampl_le Z.α_le
theorem a_nonneg (r : ℝ) : 0 ≤ Z.a r := Z.α_pos.le.trans (Z.a_ge r)

theorem core_height {W : PL.𝔼 d} (h1 : 17/20*Z.R ≤ ⟪X.ν,W⟫) : 0 < ⟪X.ν,W⟫ := by
  have := Z.hR; linarith

theorem fmap_smooth {W : PL.𝔼 d} (hW : W ∈ f.core) (h1 : 17/20*Z.R ≤ ⟪X.ν,W⟫) :
    ContDiffAt ℝ ∞ (Z.S.fmap Z.R Z.hR Z.hR1) W := by
  obtain ⟨t,ht,hWt⟩ := Family.core_mem hW
  have := Z.hR
  exact Z.S.fmap_smooth (Z.low.2 t ht) hWt (by linarith)

/-- The set of points of the slab where the derivative of the strip map is controlled. -/
def good : Set (PL.𝔼 d) := ⋃ t ∈ f.cen, {W ∈ closedBall t.1 (f.ρs t/2) ∩ {W | 17/20*Z.R ≤ ⟪X.ν,W⟫ ∧ ⟪X.ν,W⟫ ≤ r₀} |
  ∀ z, ‖fderiv ℝ (Z.S.fmap Z.R Z.hR Z.hR1) W z-f.J t z‖ ≤ 3*lam*‖z‖}

theorem good_core {W : PL.𝔼 d} (h : W ∈ Z.good) : W ∈ f.core ∧ 17/20*Z.R ≤ ⟪X.ν,W⟫ ∧ ⟪X.ν,W⟫ ≤ r₀ := by
  obtain ⟨t,ht,h1⟩ := mem_iUnion₂.mp h
  exact ⟨Family.mem_core ht h1.1.1,h1.1.2⟩

theorem good_inj (hlam : 32*lam ≤ 1) {W : PL.𝔼 d} (h : W ∈ Z.good) :
    Function.Injective (fderiv ℝ (Z.S.fmap Z.R Z.hR Z.hR1) W) := by
  obtain ⟨t,ht,h1⟩ := mem_iUnion₂.mp h
  exact injective_of_near (J := f.J t) (l := 3*lam) (by linarith) h1.2

theorem good_compact : IsCompact Z.good := by
  refine f.cen.isCompact_biUnion fun t ht => ?_
  set B := closedBall t.1 (f.ρs t/2) ∩ {W : PL.𝔼 d | 17/20*Z.R ≤ ⟪X.ν,W⟫ ∧ ⟪X.ν,W⟫ ≤ r₀} with hB
  have hBc : IsCompact B := (isCompact_closedBall _ _).inter_right
    (Stage.slab_closed _ _ _)
  have hc (z : PL.𝔼 d) : ContinuousOn (fun W => ‖fderiv ℝ (Z.S.fmap Z.R Z.hR Z.hR1) W z-f.J t z‖) B := by
    intro W hW
    have h1 := ((Z.fmap_smooth (Family.mem_core ht hW.1) hW.2.1).fderiv_right (m := 1) (by simp)).continuousAt
    exact ((h1.clm_apply continuousAt_const).sub continuousAt_const).norm.continuousWithinAt
  have h2 : {W ∈ B | ∀ z, ‖fderiv ℝ (Z.S.fmap Z.R Z.hR Z.hR1) W z-f.J t z‖ ≤ 3*lam*‖z‖} =
      B ∩ ⋂ z, {W ∈ B | ‖fderiv ℝ (Z.S.fmap Z.R Z.hR Z.hR1) W z-f.J t z‖ ≤ 3*lam*‖z‖} := by
    ext W; constructor
    · exact fun h => ⟨h.1,mem_iInter.mpr fun z => ⟨h.1,h.2 z⟩⟩
    · exact fun h => ⟨h.1,fun z => (mem_iInter.mp h.2 z).2⟩
  rw [h2]
  exact hBc.inter_right (isClosed_iInter fun z => hBc.isClosed.isClosed_le (hc z) continuousOn_const)

/-- The strip map is jointly smooth at controlled points. -/
theorem Φ_smooth (hr₁ : 0 < r₁) (hlam : 32*lam ≤ 1) {W : PL.𝔼 d} (h : W ∈ Z.good) (g : H) :
    ContDiffAt ℝ ∞ (fun z : PL.𝔼 d × H => Z.Φ z.1 z.2) (W,g) := by
  obtain ⟨h1,h2,_⟩ := Z.good_core h
  have hf := Z.fmap_smooth h1 h2
  have hb : ContDiffAt ℝ ∞ (Z.S.frame fr Z.R Z.hR Z.hR1) W :=
    (contDiffAt_orthQ (hf.fderiv_right (m := ∞) (by simp)) (Z.good_inj hlam h)).clm_comp
      (fr.smooth.contDiffAt (X.isOpen.mem_nhds (f.sub (Family.core_D h1))))
  have ha : ContDiffAt ℝ ∞ (fun W : PL.𝔼 d => Z.a ⟪X.ν,W⟫) W :=
    (ampl_smooth hr₁ (Z.core_height h2)).comp W (contDiff_const.inner ℝ contDiff_id).contDiffAt
  have hfst : ContDiffAt ℝ ∞ (Prod.fst : PL.𝔼 d × H → PL.𝔼 d) (W,g) := contDiffAt_fst
  exact (hf.comp (W,g) hfst).add ((ha.comp (W,g) hfst).smul ((hb.comp (W,g) hfst).clm_apply contDiffAt_snd))

/-- What is known at an admissible point. -/
theorem out (ham1 : 0 ≤ am) {W : PL.𝔼 d} (hW : W ∈ f.core) (h1 : 17/20*Z.R ≤ ⟪X.ν,W⟫) (h2 : ⟪X.ν,W⟫ ≤ r₀)
    {v₀ : H} {L : PL.𝔼 d →L[ℝ] H} (hv : ‖v₀‖ ≤ am) (hL : ‖L‖ ≤ 1) (hok : Z.Ok W (⟪X.ν,W⟫ • v₀)) :
    ∃ t ∈ f.cen, W ∈ closedBall t.1 (f.ρs t/2) ∧
      Z.S.AngleOut Z.R t W (Z.Φ W (⟪X.ν,W⟫ • v₀))
        (angD (Z.S.fmap Z.R Z.hR Z.hR1) (Z.S.frame fr Z.R Z.hR Z.hR1) X.ν (⟪X.ν,W⟫*Z.a ⟪X.ν,W⟫)
          (Z.a ⟪X.ν,W⟫+⟪X.ν,W⟫*deriv Z.a ⟪X.ν,W⟫) v₀ L W)
        (Z.S.frame fr Z.R Z.hR Z.hR1 W) (2*T) (4*lam) (Z.a ⟪X.ν,W⟫) am := by
  obtain ⟨t,ht,hWt⟩ := Family.core_mem hW
  exact ⟨t,ht,hWt,Z.angle t ht W hWt h1 h2 v₀ L hv hL hok⟩

theorem ok_good {W : PL.𝔼 d} (hW : W ∈ f.core) (h1 : 17/20*Z.R ≤ ⟪X.ν,W⟫) (h2 : ⟪X.ν,W⟫ ≤ r₀)
    {v₀ : H} (hv : ‖v₀‖ ≤ am) (hok : Z.Ok W (⟪X.ν,W⟫ • v₀)) : W ∈ Z.good := by
  obtain ⟨t,ht,hWt⟩ := Family.core_mem hW
  have h := Z.angle t ht W hWt h1 h2 v₀ 0 hv (by rw [norm_zero]; exact zero_le_one) hok
  exact mem_iUnion₂.mpr ⟨t,ht,⟨hWt,h1,h2⟩,h.base Z.hR Z.hR1⟩

/-- Above the layer the map is the smooth strip with its frame. -/
theorem Φ_top {W : PL.𝔼 d} (hW : W ∈ X.Ω) (h : 4*Z.ε^8 < ⟪X.ν,W⟫) (g : H) :
    Z.Φ W g = X.F W+Z.a ⟪X.ν,W⟫ • fr.b W g := by
  unfold Φ Stage.Phi
  rw [Z.S.fmap_top h.le,Z.S.frame_top fr h hW]

theorem Φ_high {W : PL.𝔼 d} (hΛ : 0 < Λ) (hr₁ : 0 < r₁) (hW : W ∈ X.Ω) (h : 4*Z.ε^8 < ⟪X.ν,W⟫)
    (h1 : r₁ ≤ ⟪X.ν,W⟫) (g : H) : Z.Φ W g = X.F W+fr.b W g := by
  rw [Z.Φ_top hW h]
  unfold a
  rw [ampl_high hr₁ hΛ h1,one_smul]

end Final
end StripSetup
end PL

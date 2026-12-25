module

public import StripPosition
public import PieceSecant
public import ShortExtension

@[expose] public section

/-! The local data of §9 at one contact centre, obtained from a piecewise
isometric approximation of the strip map. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL
variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- The joined map, extended to the whole space. -/
theorem exists_joinMap (hn : 0 < n) (hle : n ≤ N) (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N)
    (hm : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖) {U : PL.𝔼 n → PL.𝔼 N} (hU : LipschitzWith 1 U) :
    ∃ P : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 P ∧ ∀ J : MarkedJoin p q U, P J.point = J.image := by
  obtain ⟨W,hW,hWJ⟩ := covered_join_map p q U {x | ∃ J : MarkedJoin p q U, J.point = x} univ hm
    hU.lipschitzOnWith (fun x hx => by obtain ⟨J,hJ⟩ := hx; exact ⟨J,mem_univ _,hJ⟩)
  obtain ⟨P,hP,hPW⟩ := extend_short_on_subset hn hle _ W hW
  exact ⟨P,hP,fun J => (hPW ⟨J,rfl⟩).trans (hWJ J (mem_univ _) ⟨J,rfl⟩)⟩

/-- Almost every point of an open set covered by convex sets is interior to one of them. -/
theorem ae_interior_piece {num : ℕ} {Q : Fin num → Set (PL.𝔼 n)} (hQ : ∀ a, Convex ℝ (Q a))
    {O : Set (PL.𝔼 n)} (hO : O ⊆ ⋃ a,Q a) : ∀ᵐ Y : PL.𝔼 n, Y ∈ O → ∃ a, Y ∈ interior (Q a) := by
  have h1 : ∀ᵐ Y : PL.𝔼 n, ∀ a, Y ∉ frontier (Q a) :=
    ae_all_iff.mpr fun a => measure_eq_zero_iff_ae_notMem.mp ((hQ a).addHaar_frontier volume)
  filter_upwards [h1] with Y hY hYO
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hO hYO)
  refine ⟨a,?_⟩
  by_contra h
  exact hY a ⟨subset_closure ha,h⟩

theorem fderiv_of_affine {f : PL.𝔼 n → PL.𝔼 N} {B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N} {Y : PL.𝔼 n}
    (h : ∀ᶠ y in 𝓝 Y, f y = B y) (v : PL.𝔼 n) : fderiv ℝ f Y v = B.linear v := by
  let L : PL.𝔼 n →L[ℝ] PL.𝔼 N := LinearMap.toContinuousLinearMap B.linear
  have h1 : HasFDerivAt (fun y => L y+B 0) L Y := L.hasFDerivAt.add_const _
  have h2 : HasFDerivAt f L Y := by
    refine h1.congr_of_eventuallyEq (h.mono fun y hy => ?_)
    rw [hy]
    have h3 := AffineMap.sub_apply_linear B y 0
    rw [sub_zero] at h3
    change B y = B.linear y+B 0
    rw [← h3]; abel
  rw [h2.fderiv]; rfl

namespace ContactCenter
variable (Z : ContactCenter n N ι)

/-- Finitely many convex isometric pieces of a map near the contact centre,
with slopes away from the contact isometry. -/
structure PieceMap (κ ρ : ℝ) (U : PL.𝔼 n → PL.𝔼 N) where
  num : ℕ
  Q : Fin num → Set (PL.𝔼 n)
  B : Fin num → (PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N)
  closed : ∀ a, IsClosed (Q a)
  convex : ∀ a, Convex ℝ (Q a)
  isom : ∀ a, Isometry (B a)
  formula : ∀ a, ∀ y ∈ Q a, y ∈ ball Z.t₀ ρ → U y = B a y
  cover : ball Z.t₀ ρ ⊆ ⋃ a,Q a
  low : ∀ a, (Q a ∩ ball Z.t₀ ρ).Nonempty → ∀ z ∈ Z.span, κ*‖z‖ ≤ ‖(B a).linear z-Z.V z‖

/-- Slope control of every exact extension of the pieces. -/
def PieceMap.Controlled {Z : ContactCenter n N ι} {κ ρ : ℝ} {U : PL.𝔼 n → PL.𝔼 N}
    (m : Z.PieceMap κ ρ U) (J₀ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N) (lam : ℝ) : Prop :=
  ∀ a, ∀ y ∈ m.Q a ∩ ball Z.t₀ ρ, ∀ I : Finset ι, (∀ i ∈ I, ‖U y-Z.q i‖ = ‖y-Z.p i‖) →
    ∃ B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, (∀ x, ‖B.linear x-J₀ x‖ ≤ lam*‖x‖) ∧ (∀ i ∈ I, B (Z.p i) = Z.q i) ∧
      ∀ z ∈ m.Q a ∩ ball Z.t₀ ρ, (∀ i ∈ I, ‖U z-Z.q i‖ = ‖z-Z.p i‖) → B z = U z

/-- The lower bound along segments. -/
theorem inv_of_pieces {κ ρ : ℝ} (hκ : 0 ≤ κ) {U : PL.𝔼 n → PL.𝔼 N} (hU : LipschitzWith 1 U)
    (m : Z.PieceMap κ ρ U) : Z.Inv (κ^2/2) ρ U := by
  intro s hs y w τ hτ hy hyw
  rcases hτ.eq_or_lt with h0 | hτ
  · rw [← h0]; simp
  set K := (1-κ^2/2)*‖s‖^2+‖s‖*‖w-s‖ with hK
  let M := |K|+‖s‖*‖w‖+1
  have hM : 0 < (K+M)/2 := by
    have := neg_abs_le K
    have : 0 ≤ ‖s‖*‖w‖ := by positivity
    dsimp only [M]; linarith
  have hseg : ∀ σ ∈ Icc (0:ℝ) τ, y+σ • w ∈ ball Z.t₀ ρ := by
    intro σ hσ
    have h1 := (convex_ball Z.t₀ ρ).add_smul_sub_mem hy hyw
      (show σ/τ ∈ Icc (0:ℝ) 1 from ⟨by have := hσ.1; positivity,(div_le_one hτ).mpr hσ.2⟩)
    rwa [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hτ.ne'] at h1
  have hbound : ∀ a, (m.Q a ∩ ball Z.t₀ ρ).Nonempty →
      |⟪Z.V s,(m.B a).linear w⟫-(K-M)/2| ≤ (K+M)/2 := by
    intro a ha
    have hn := AffineMap.norm_linear_of_isometry (m.isom a)
    have h1 := m.low a ha s hs
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [norm_sub_sq_real,hn,Z.V.norm_map,mul_pow,real_inner_comm] at h2
    have h3 : ⟪Z.V s,(m.B a).linear w⟫ = ⟪Z.V s,(m.B a).linear s⟫+⟪Z.V s,(m.B a).linear (w-s)⟫ := by
      rw [← inner_add_right,← map_add,add_sub_cancel]
    have h4 := real_inner_le_norm (Z.V s) ((m.B a).linear (w-s))
    have h5 := abs_real_inner_le_norm (Z.V s) ((m.B a).linear w)
    rw [hn,Z.V.norm_map] at h4 h5
    have h6 := (abs_le.mp h5).1
    have h7 := abs_nonneg K
    rw [abs_le]
    dsimp only [M] at *
    constructor
    · linarith [neg_abs_le K]
    · rw [h3]; linarith
  have hc : Continuous fun σ : ℝ => ⟪Z.V s,U (y+σ • w)⟫ :=
    continuous_const.inner (hU.continuous.comp (by fun_prop))
  have h1 := piecewiseAffine_secant_deviation (Icc (0:ℝ) τ) (convex_Icc _ _)
    (fun σ : ℝ => ⟪Z.V s,U (y+σ • w)⟫) hc.continuousOn (fun a => {σ : ℝ | y+σ • w ∈ m.Q a})
    (fun a => (m.closed a).preimage (by fun_prop))
    (fun σ hσ => by
      obtain ⟨a,ha⟩ := mem_iUnion.mp (m.cover (hseg σ hσ))
      exact mem_iUnion.mpr ⟨a,ha⟩)
    (fun a => ⟪Z.V s,(m.B a).linear w⟫ • ContinuousLinearMap.id ℝ ℝ) (fun a => ⟪Z.V s,m.B a y⟫)
    (fun a σ hσ => by
      change ⟪Z.V s,U (y+σ • w)⟫ = ⟪Z.V s,(m.B a).linear w⟫*σ+⟪Z.V s,m.B a y⟫
      rw [m.formula a _ hσ.1 (hseg σ hσ.2)]
      have h2 := AffineMap.sub_apply_linear (m.B a) (y+σ • w) y
      rw [add_sub_cancel_left,map_smul] at h2
      rw [sub_eq_iff_eq_add.mp h2,inner_add_right,inner_smul_right]; ring)
    (((K-M)/2) • ContinuousLinearMap.id ℝ ℝ) ((K+M)/2) hM
    (fun a ha => by
      obtain ⟨σ,hσ,hσ'⟩ := ha
      refine ContinuousLinearMap.opNorm_le_bound _ hM.le fun x => ?_
      change |⟪Z.V s,(m.B a).linear w⟫*x-(K-M)/2*x| ≤ (K+M)/2*|x|
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound a ⟨_,hσ,hseg σ hσ'⟩) (abs_nonneg _))
    τ ⟨hτ.le,le_rfl⟩ 0 ⟨le_rfl,hτ.le⟩
  change |⟪Z.V s,U (y+τ • w)⟫-⟪Z.V s,U (y+(0:ℝ) • w)⟫-(K-M)/2*(τ-0)| ≤ (K+M)/2*|τ-0| at h1
  rw [zero_smul,add_zero,sub_zero,abs_of_pos hτ] at h1
  have h2 := (abs_le.mp h1).2
  rw [inner_sub_right]
  nlinarith

/-- All constants of §9 at one contact centre. The radius `ρ'` and the gap `c₀`
do not depend on the final size `θ`. -/
theorem exists_stepLocal (hn : 0 < n) (hle : n ≤ N) {G : PL.𝔼 n → PL.𝔼 N} (hG0 : G Z.t₀ = Z.z₀)
    {A : PL.𝔼 n →L[ℝ] PL.𝔼 N} (hA : ‖A‖ < 1) (hG : HasFDerivAt G A Z.t₀) {c ρ κ : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1) (hρ : 0 < ρ)
    (hGc : ∀ y ∈ ball Z.t₀ ρ, ‖G y-Z.z₀‖ ≤ c*‖y-Z.t₀‖) (hκ : 0 < κ) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ∃ c₀ > 0, ∃ L, ∃ θ₀ > 0, ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ ρ₁ > 0, ∃ e₁ > 0,
      Z.Scale (κ^2/2) ρ' ρ₁ L θ ∧ ∀ U : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 U →
        ∀ m : Z.PieceMap κ ρ' U, (∀ y ∈ ball Z.t₀ ρ', ‖U y-G y‖ ≤ e₁) →
        ∀ P : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 P → (∀ J : MarkedJoin Z.p Z.q U, P J.point = J.image) →
          Z.StepLocal (κ^2/2) ρ' ρ₁ θ c₀ U P ∧
          (∀ (a : PL.𝔼 n) (b : PL.𝔼 N), ∃ g > 0, ∀ᵐ Y, Y ∈ ball Z.t₀ ρ₁ →
            Kernel.miss P a b Y = 0 ∨ g ≤ ‖Kernel.miss P a b Y‖) ∧ ∀ (J₀ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N) (lam : ℝ), m.Controlled J₀ lam →
            (∀ᵐ Y, Y ∈ ball Z.t₀ ρ₁ → ∀ v, ‖fderiv ℝ U Y v-J₀ v‖ ≤ lam*‖v‖) ∧
            (∀ᵐ Y, Y ∈ ball Z.t₀ ρ₁ → ∀ v, ‖fderiv ℝ P Y v-J₀ v‖ ≤ lam*‖v‖) := by
  obtain ⟨ρR,eR,hR⟩ := Z.exists_radius
  have hρ' : 0 < min ρ ρR := lt_min hρ hR.pos
  set ρ' := min ρ ρR with hρ'def
  have hρρ : ρ' ≤ ρ := min_le_left _ _
  have hGc' : ∀ y ∈ ball Z.t₀ ρ', ‖G y-Z.z₀‖ ≤ c*‖y-Z.t₀‖ := fun y hy => hGc y (ball_subset_ball hρρ hy)
  obtain ⟨c₀,hc₀,θf,hθf,hfold⟩ := Z.exists_foldCover hle hκ
  have hκ1 : 0 < κ^2/2 := by positivity
  have hh := Z.height_pos
  let L := 1+∑ i, (‖Z.t₀-Z.p i‖+‖Z.z₀-Z.q i‖)+‖Z.z₀‖
  have hs0 : 0 ≤ ∑ i, (‖Z.t₀-Z.p i‖+‖Z.z₀-Z.q i‖) := by positivity
  have hs1 (i : ι) : ‖Z.t₀-Z.p i‖+‖Z.z₀-Z.q i‖ ≤ ∑ i, (‖Z.t₀-Z.p i‖+‖Z.z₀-Z.q i‖) :=
    Finset.single_le_sum (f := fun i => ‖Z.t₀-Z.p i‖+‖Z.z₀-Z.q i‖) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have hz0 := norm_nonneg Z.z₀
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  let θ₀ := min (min (min (1/16) (ρ'/2)) (min (Z.height/4) (κ^2/2*Z.height/10)))
    (min (κ^2/2*Z.height^2/(16*L)) (θf/2))
  have hθ₀ : 0 < θ₀ := by dsimp only [θ₀]; positivity
  refine ⟨ρ',hρ',hρρ,c₀,hc₀,L,θ₀,hθ₀,fun θ hθ hθθ => ?_⟩
  have t1 : θ ≤ 1/16 := hθθ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have t2 : θ ≤ ρ'/2 := hθθ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have t3 : θ ≤ Z.height/4 :=
    hθθ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have t4 : θ ≤ κ^2/2*Z.height/10 :=
    hθθ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have t5 : θ ≤ κ^2/2*Z.height^2/(16*L) := hθθ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t6 : θ ≤ θf/2 := hθθ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ρc,hρc,ec,hec,hρcρ,hcover⟩ := cover hn hle G hG0 A hA hG hc0 hc hρ' hGc'
  have h1c : 0 < 1-c := sub_pos.mpr hc
  let e₁ := min (min eR ec) ((1-c)*θ/4)
  have he₁ : 0 < e₁ := lt_min (lt_min hR.epos hec) (by positivity)
  let ρ₁ := min (ρc/2) (θ*(1-c)/4)
  have hρ₁ : 0 < ρ₁ := by dsimp only [ρ₁]; positivity
  have r1 : ρ₁ < ρc := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have r2 : ρ₁ ≤ θ*(1-c)/4 := min_le_right _ _
  have r3 : θ*(1-c) ≤ θ := mul_le_of_le_one_right hθ.le (by linarith)
  have hS : Z.Scale (κ^2/2) ρ' ρ₁ L θ :=
    { κ_pos := hκ1
      θ_pos := hθ
      θ_le := t1
      θ_lt := by linarith
      ρ₁_pos := hρ₁
      ρ₁_le := by linarith
      θ_height := by linarith
      θ_gap := by linarith
      θ_cut := by rw [le_div_iff₀ (by positivity)] at t5; exact t5
      L_one := hL
      L_p := fun i => by have := hs1 i; have := norm_nonneg (Z.z₀-Z.q i); dsimp only [L]; linarith
      L_q := fun i => by have := hs1 i; have := norm_nonneg (Z.t₀-Z.p i); dsimp only [L]; linarith
      L_z := by dsimp only [L]; linarith }
  refine ⟨ρ₁,hρ₁,e₁,he₁,hS,?_⟩
  intro U hU m hclose P hP hPJ
  have hR' : Z.Radius ρ' e₁ := hR.mono hρ' (min_le_right _ _) he₁ ((min_le_left _ _).trans (min_le_left _ _))
  have hval : ∀ y ∈ ball Z.t₀ ρ', ‖U y-Z.z₀‖ ≤ c*‖y-Z.t₀‖+e₁ := by
    intro y hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub (U y) (G y) Z.z₀
    linarith [hclose y hy,hGc' y hy]
  have hjoin : ∀ X ∈ closedBall Z.t₀ ρ₁, ∃ J : MarkedJoin Z.p Z.q U, J.y ∈ ball Z.t₀ ρ' ∧
      NearJoin Z θ U P X J ∧ ‖J.y-Z.t₀‖+‖U J.y-Z.z₀‖ ≤ θf := by
    intro X hX
    obtain ⟨J,hJy,hJX⟩ := hcover U (fun y _ y' _ => lip_norm hU y y')
      (fun y hy => (hclose y hy).trans ((min_le_left _ _).trans (min_le_right _ _))) X
      (mem_ball.mpr ((mem_closedBall.mp hX).trans_lt r1))
    have hXn : ‖J.point-Z.t₀‖ ≤ ρ₁ := by rw [hJX,← dist_eq_norm]; exact hX
    have e1 : e₁ ≤ (1-c)*θ/4 := min_le_right _ _
    have h1 := localize hR' hc0 hc J hJy (hval _ hJy) (half_pos hθ) (by linarith) (by linarith)
      (by linarith)
    have h2 := hval _ hJy
    have h3 : c*‖J.y-Z.t₀‖ ≤ ‖J.y-Z.t₀‖ := mul_le_of_le_one_left (norm_nonneg _) hc.le
    have h4 : (1-c)*θ ≤ θ := by rw [mul_comm]; exact r3
    refine ⟨J,hJy,⟨hJX,by rw [← hJX,hPJ],fun i hi => act_weight hR' hc.le J hJy (hval _ hJy) hi,
      by linarith,by linarith,mass_half hR' hc.le J hJy (hval _ hJy) ?_⟩,by linarith⟩
    rw [mem_ball,dist_eq_norm]
    linarith
  obtain ⟨f,hgap,hform⟩ := hfold U m.num (fun a => m.Q a ∩ ball Z.t₀ ρ') m.B m.isom
    (fun a y hy => m.formula a y hy.1 hy.2) ρ' (fun y hy => by
      obtain ⟨a,ha⟩ := mem_iUnion.mp (m.cover hy)
      exact mem_iUnion.mpr ⟨a,ha,hy⟩) (fun a ha => m.low a (ha.mono inter_subset_left)) P ρ₁ hρ₁ hP.lipschitzOnWith
    (fun x hx => by
      obtain ⟨J,h1,h2,h3⟩ := hjoin x hx
      exact ⟨J,h1,h2.point,h2.image,h2.act,h3⟩)
  have hρ₁' : ball Z.t₀ ρ₁ ⊆ ball Z.t₀ ρ' := ball_subset_ball (by linarith)
  have hUpiece := ae_interior_piece m.convex (hρ₁'.trans m.cover)
  have hPpiece := ae_interior_piece f.convex (ball_subset_closedBall.trans f.cover)
  have hUd {Y : PL.𝔼 n} (hYb : Y ∈ ball Z.t₀ ρ₁) {a} (ha : Y ∈ interior (m.Q a)) :
      ∀ᶠ y in 𝓝 Y, y ∈ m.Q a ∩ ball Z.t₀ ρ' :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp ha) (isOpen_ball.mem_nhds (hρ₁' hYb))
  have hPd {Y : PL.𝔼 n} {a} (ha : Y ∈ interior (f.C a)) : ∀ᶠ y in 𝓝 Y, P y = f.B a y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ha] with y hy using f.formula a y hy
  refine ⟨⟨hU,hP,Z.inv_of_pieces hκ.le hU m,fun X hX => by
      obtain ⟨J,_,h,_⟩ := hjoin X (ball_subset_closedBall hX)
      exact ⟨J,h⟩,?_,?_,?_⟩,?_,?_⟩
  · filter_upwards [hUpiece] with Y hY hYb v
    obtain ⟨a,ha⟩ := hY hYb
    rw [fderiv_of_affine ((hUd hYb ha).mono fun y hy => m.formula a y hy.1 hy.2)]
    exact AffineMap.norm_linear_of_isometry (m.isom a) v
  · filter_upwards [hPpiece] with Y hY hYb v
    obtain ⟨a,ha⟩ := hY hYb
    rw [fderiv_of_affine (hPd ha)]
    exact AffineMap.norm_linear_of_isometry (f.isom a) v
  · intro i hi
    filter_upwards [hPpiece] with Y hY hYb
    obtain ⟨a,ha⟩ := hY hYb
    have h1 : Kernel.miss P (Z.p i) (Z.q i) Y = Z.q i-f.B a (Z.p i) := by
      unfold Kernel.miss
      rw [fderiv_of_affine (hPd ha),← AffineMap.sub_apply_linear,(hPd ha).self_of_nhds]; abel
    rw [h1]
    rcases hgap i hi a with h | h
    · exact Or.inl (by rw [h,sub_self])
    · exact Or.inr (by rwa [norm_sub_rev])
  · intro a b
    have h0 : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ m, f.B m a = b ∨ g ≤ ‖b-f.B m a‖ := by
      refine eventually_all.mpr fun m => ?_
      by_cases h : f.B m a = b
      · exact Eventually.of_forall fun _ => Or.inl h
      · have h1 : 0 < ‖b-f.B m a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
        filter_upwards [Ioo_mem_nhdsGT h1] with g hg using Or.inr hg.2.le
    obtain ⟨g,hg,hg0⟩ := (h0.and self_mem_nhdsWithin).exists
    refine ⟨g,hg0,?_⟩
    filter_upwards [hPpiece] with Y hY hYb
    obtain ⟨m,hm⟩ := hY hYb
    have h1 : Kernel.miss P a b Y = b-f.B m a := by
      unfold Kernel.miss
      rw [fderiv_of_affine (hPd hm),← AffineMap.sub_apply_linear,(hPd hm).self_of_nhds]; abel
    rw [h1]
    rcases hg m with h | h
    · exact Or.inl (by rw [h,sub_self])
    · exact Or.inr h
  · intro J₀ lam hctl
    constructor
    · filter_upwards [hUpiece] with Y hY hYb v
      obtain ⟨a,ha⟩ := hY hYb
      have h1 := hUd hYb ha
      obtain ⟨B,hB,_,hBU⟩ := hctl a Y h1.self_of_nhds ∅ (by simp)
      rw [fderiv_of_affine (h1.mono fun y hy => (hBU y hy (by simp)).symm)]
      exact hB v
    · filter_upwards [hPpiece] with Y hY hYb v
      obtain ⟨a,ha⟩ := hY hYb
      rw [fderiv_of_affine (hPd ha)]
      obtain ⟨b,I,⟨y,hy,hyI⟩,huniq⟩ := hform a
      obtain ⟨B,hB,hBp,hBU⟩ := hctl b y hy.1 I hyI
      rw [huniq B hBp fun z hz hzI => hBU z hz.1 hzI]
      exact hB v

end ContactCenter
end PL

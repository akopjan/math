module

public import TubeAng
public import StripFinal
public import StripOf

@[expose] public section

/-! The new exterior map of one coface near the prepared face: its derivative splits
into a strip part and a link part, it is strictly short and an immersion. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

/-- A strip vector and a link vector with the same image vanish. -/
theorem strip_link_inj {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : E →L[ℝ] F} {b : H →L[ℝ] F} {J : E →ₗᵢ[ℝ] F} {l a : ℝ} (hl : l ≤ 1/8) (ha : 0 < a)
    (h1 : ∀ z, ‖D z-J z‖ ≤ l*‖z‖) (h2 : ∀ z h, |⟪D z,b h⟫| ≤ l*(‖z‖*‖h‖)) (h3 : ∀ h, ‖h‖/2 ≤ ‖b h‖)
    {z : E} {h : H} (h0 : D z+a • b h = 0) : z = 0 ∧ h = 0 := by
  have e1 : D z = -(a • b h) := eq_neg_of_add_eq_zero_left h0
  have e2 : ‖D z‖ = a*‖b h‖ := by rw [e1,norm_neg,norm_smul,Real.norm_of_nonneg ha.le]
  have e3 : a*‖h‖ ≤ 2*‖D z‖ := by
    have := mul_le_mul_of_nonneg_left (h3 h) ha.le
    linarith
  have e4 : ‖D z‖^2 ≤ a*(l*(‖z‖*‖h‖)) := by
    have q : ⟪D z,D z⟫ = -(a*⟪D z,b h⟫) := by
      conv_lhs => rw [e1]
      rw [inner_neg_right,inner_smul_right,← e1]
    rw [← real_inner_self_eq_norm_sq,q]
    have := (abs_le.mp (h2 z h)).1
    nlinarith
  have e5 := h1 z
  have e6 := norm_sub_norm_le (J z) (D z)
  rw [norm_sub_rev,J.norm_map] at e6
  have hz : z = 0 := by
    by_contra hne
    have hp := norm_pos_iff.mpr hne
    have q1 : (1-l)*‖z‖ ≤ ‖D z‖ := by linarith
    have q2 : 0 < ‖D z‖ := lt_of_lt_of_le (by nlinarith) q1
    have q3 : ‖D z‖^2 ≤ l*‖z‖*(2*‖D z‖) := by
      have hl0 : 0 ≤ l := by
        by_contra hneg
        push_neg at hneg
        have := (norm_nonneg _).trans e5
        nlinarith
      calc _ ≤ l*‖z‖*(a*‖h‖) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)
    have q4 : ‖D z‖ ≤ 2*l*‖z‖ := by
      refine le_of_mul_le_mul_right ?_ q2
      nlinarith
    nlinarith
  refine ⟨hz,?_⟩
  rw [hz,map_zero,norm_zero,mul_zero] at e3
  have := norm_nonneg h
  exact norm_eq_zero.mp (le_antisymm (by nlinarith) this)

theorem hasFDerivAt_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) (a : F) (b y : E) : HasFDerivAt (fun y => a+L (y-b)) L y := by
  have h1 : (fun y => a+L (y-b)) = fun y => (a-L b)+L y := by ext1 y; rw [map_sub]; abel
  rw [h1]; exact L.hasFDerivAt.const_add _

theorem hasFDerivAt_affine' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) (b y : E) : HasFDerivAt (fun y => L (y-b)) L y := by
  have h1 : (fun y => L (y-b)) = fun y => L y-L b := by ext1 y; rw [map_sub]
  rw [h1]; exact L.hasFDerivAt.sub_const _

/-- The derivative of `g (p y, q y)` on a vector killed by the derivative of `p`. -/
theorem fderiv_pair {E G H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : G × H → F} {p : E → G} {q : E → H} {y w : E} {P : E →L[ℝ] G} {Q : E →L[ℝ] H} {L : H →L[ℝ] F}
    (hg : DifferentiableAt ℝ g (p y,q y)) (hp : HasFDerivAt p P y) (hq : HasFDerivAt q Q y)
    (h2 : HasFDerivAt (fun x => g (p y,x)) L (q y)) (hw : P w = 0) :
    fderiv ℝ (fun y => g (p y,q y)) y w = L (Q w) := by
  have h : HasFDerivAt (fun y => g (p y,q y)) ((fderiv ℝ g (p y,q y)).comp (P.prod Q)) y :=
    HasFDerivAt.comp (g := g) (f := fun y => (p y,q y)) y hg.hasFDerivAt (hp.prodMk hq)
  have h8 := h2.unique (HasFDerivAt.comp (g := g) (q y) hg.hasFDerivAt (hasFDerivAt_prodMk_right (p y) (q y)))
  rw [h.fderiv,h8]
  change fderiv ℝ g (p y,q y) (P w,Q w) = fderiv ℝ g (p y,q y) (0,Q w)
  rw [hw]

/-- The derivative of the strip point vanishes on link vectors. -/
theorem stp_deriv_link (C : StripCoord τ.val.card (X.axSub τ τ)) {y w : PL.𝔼 n} (hy : X.perp τ σ y ≠ 0)
    (hw : X.perpLin τ σ w = w) (huw : ⟪tdir τ σ y,w⟫ = 0) : fderiv ℝ (stp C σ) y w = 0 := by
  have h1 : HasFDerivAt (X.foot τ σ) (X.footLin τ σ) y := hasFDerivAt_affine _ _ _ _
  have h2 : HasFDerivAt (X.perp τ σ) (X.perpLin τ σ) y := hasFDerivAt_affine' _ _ _
  have h3 : HasFDerivAt (fun y => ‖X.perp τ σ y‖) (fderiv ℝ (fun y => ‖X.perp τ σ y‖) y) y :=
    (h2.differentiableAt.norm ℝ hy).hasFDerivAt
  have h4 : fderiv ℝ (fun y => ‖X.perp τ σ y‖) y w = 0 := by
    have q1 : HasFDerivAt (fun y => ‖X.perp τ σ y‖^2) (2 • (innerSL ℝ (X.perp τ σ y)).comp (X.perpLin τ σ)) y :=
      h2.norm_sq
    have q2 := h3.pow 2
    have q3 := congrArg (fun T : PL.𝔼 n →L[ℝ] ℝ => T w) (q2.unique q1)
    have q4 : ⟪X.perp τ σ y,w⟫ = 0 := by
      rw [← norm_smul_tdir hy,real_inner_smul_left,huw,mul_zero]
    simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,hw,innerSL_apply_apply,q4,
      smul_zero,smul_eq_mul] at q3
    have q5 := norm_ne_zero_iff.mpr hy
    have q6 : (2:ℝ)*‖X.perp τ σ y‖ ≠ 0 := mul_ne_zero two_ne_zero q5
    simpa [q5] using q3
  have h5 : HasFDerivAt (stp C σ) (C.R.comp (X.footLin τ σ)+
      (fderiv ℝ (fun y => ‖X.perp τ σ y‖) y).smulRight C.ν) y := by
    unfold stp StripCoord.pt
    exact (C.R.hasFDerivAt.comp y (h1.sub_const _)).add (h3.smul_const C.ν)
  rw [h5.fderiv]
  change C.R (X.footLin τ σ w)+(fderiv ℝ (fun y => ‖X.perp τ σ y‖) y w) • C.ν = 0
  rw [h4,zero_smul,add_zero,← hw,footLin_perpLin,map_zero]

namespace ConicalFaceState
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} (A : P.Cof σ)

/-- The derivative of the angular term on link vectors. -/
theorem Cof.ang_deriv_link {y w : PL.𝔼 n} (h0 : X.perp τ σ y ≠ 0) (hO : (X.foot τ σ y,tdir τ σ y) ∈ A.O)
    (hw : X.perpLin τ σ w = w) (huw : ⟪tdir τ σ y,w⟫ = 0) :
    fderiv ℝ A.ang y w = fderiv ℝ A.v (X.foot τ σ y,tdir τ σ y) (0,w) := by
  set r := ‖X.perp τ σ y‖ with hr
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mpr h0
  -- the curve `y + t w` keeps the foot
  have hd := (A.ang_smooth h0 hO).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t : ℝ => y+t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
  have hd0 : HasFDerivAt A.ang (fderiv ℝ A.ang y) (y+(0:ℝ) • w) := by
    rw [zero_smul,add_zero]; exact hd.hasFDerivAt
  have h2 := hd0.comp_hasDerivAt (0:ℝ) h1
  have hperp (t : ℝ) : X.perp τ σ (y+t • w) = X.perp τ σ y+t • w := by
    have : X.perp τ σ (y+t • w)-X.perp τ σ y = X.perpLin τ σ (y+t • w-y) := perp_sub _ _
    rw [add_sub_cancel_left,map_smul,hw] at this
    exact sub_eq_iff_eq_add'.mp this
  have hfoot (t : ℝ) : X.foot τ σ (y+t • w) = X.foot τ σ y := by
    have : X.foot τ σ (y+t • w)-X.foot τ σ y = X.footLin τ σ (y+t • w-y) := foot_sub _ _
    have h0' : X.footLin τ σ w = 0 := by rw [← hw,footLin_perpLin]
    rw [add_sub_cancel_left,map_smul,h0',smul_zero] at this
    exact sub_eq_zero.mp this
  -- the radius is stationary
  have h3 : HasDerivAt (fun t : ℝ => X.perp τ σ y+t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add (X.perp τ σ y)
  have h4 : HasDerivAt (fun t : ℝ => ‖X.perp τ σ y+t • w‖) 0 0 := by
    have hq : DifferentiableAt ℝ (fun t : ℝ => ‖X.perp τ σ y+t • w‖) 0 :=
      h3.differentiableAt.norm ℝ (by rw [zero_smul,add_zero]; exact h0)
    have q1 := hq.hasDerivAt.pow 2
    have q2 := h3.norm_sq
    have q3 := q1.unique q2
    have q4 : ⟪X.perp τ σ y,w⟫ = 0 := by
      rw [← norm_smul_tdir h0,real_inner_smul_left,huw,mul_zero]
    simp only [zero_smul,add_zero,q4,mul_zero] at q3
    have q5 : deriv (fun t : ℝ => ‖X.perp τ σ y+t • w‖) 0 = 0 := by
      have q6 : (2:ℝ)*‖X.perp τ σ y‖ ≠ 0 := mul_ne_zero two_ne_zero hr0
      have : (2:ℝ)*‖X.perp τ σ y‖*deriv (fun t : ℝ => ‖X.perp τ σ y+t • w‖) 0 = 0 := by simpa using q3
      exact (mul_eq_zero.mp this).resolve_left q6
    have q7 := hq.hasDerivAt
    rwa [q5] at q7
  have hr1 : ‖X.perp τ σ y+(0:ℝ) • w‖ = r := by rw [zero_smul,add_zero]
  have h5 : HasDerivAt (fun t : ℝ => ‖X.perp τ σ y+t • w‖⁻¹ • (X.perp τ σ y+t • w)) (r⁻¹ • w) 0 := by
    have q1 := (h4.inv (by rw [hr1]; exact hr0)).smul h3
    convert q1 using 1
    simp [hr]
  have hvd : HasFDerivAt A.v (fderiv ℝ A.v (X.foot τ σ y,tdir τ σ y))
      (X.foot τ σ y,‖X.perp τ σ y+(0:ℝ) • w‖⁻¹ • (X.perp τ σ y+(0:ℝ) • w)) := by
    rw [zero_smul,add_zero]
    exact ((A.openAt.smooth.contDiffAt (A.openAt.isOpen.mem_nhds hO)).differentiableAt (by simp)).hasFDerivAt
  have h6 := hvd.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) (X.foot τ σ y)).prodMk h5)
  have h7 := h4.smul h6
  have h8 : (fun t : ℝ => A.ang (y+t • w)) = fun t : ℝ => ‖X.perp τ σ y+t • w‖ •
      A.v (X.foot τ σ y,‖X.perp τ σ y+t • w‖⁻¹ • (X.perp τ σ y+t • w)) := by
    ext1 t
    unfold Cof.ang angF
    rw [hfoot,hperp]
  have h9 : HasDerivAt (fun t : ℝ => A.ang (y+t • w)) (fderiv ℝ A.ang y w) 0 := h2
  rw [h8] at h9
  have h10 := h9.unique h7
  rw [h10,hr1,zero_smul,add_zero]
  have h11 : r • fderiv ℝ A.v (X.foot τ σ y,tdir τ σ y) (0,r⁻¹ • w) =
      fderiv ℝ A.v (X.foot τ σ y,tdir τ σ y) (0,w) := by
    rw [← map_smul,Prod.smul_mk,smul_zero,smul_smul,mul_inv_cancel₀ hr0,one_smul]
  exact h11

/-- The angular term along the half-plane in the direction `u`. -/
def Cof.dirv (C : StripCoord τ.val.card (X.axSub τ τ)) (u : PL.𝔼 n) (W : PL.𝔼 τ.val.card) :
    PL.𝔼 (N-τ.val.card) := A.v (C.ft (org X τ) W,u)

variable (C : StripCoord τ.val.card (X.axSub τ τ))

theorem Cof.dirv_deriv {u : PL.𝔼 n} {W : PL.𝔼 τ.val.card} (hO : (C.ft (org X τ) W,u) ∈ A.O) :
    ContDiffAt ℝ ∞ (A.dirv C u) W ∧ ‖fderiv ℝ (A.dirv C u) W‖ ≤ ‖fderiv ℝ A.v (C.ft (org X τ) W,u)‖ := by
  have h1 : HasFDerivAt (fun W => (C.ft (org X τ) W,u)) (C.E.prod 0) W :=
    (C.hasFDerivAt_ft W).prodMk (hasFDerivAt_const u W)
  have h2 : ContDiffAt ℝ ∞ A.v (C.ft (org X τ) W,u) :=
    A.openAt.smooth.contDiffAt (A.openAt.isOpen.mem_nhds hO)
  refine ⟨h2.comp W (C.ft_contDiff.contDiffAt.prodMk contDiffAt_const),?_⟩
  have h3 : HasFDerivAt (A.dirv C u) ((fderiv ℝ A.v (C.ft (org X τ) W,u)).comp (C.E.prod 0)) W :=
    (h2.differentiableAt (by simp)).hasFDerivAt.comp W h1
  rw [h3.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  change ‖fderiv ℝ A.v (C.ft (org X τ) W,u) (C.E z,0)‖ ≤ _
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
  exact C.E_le z

theorem Cof.ang_lft {u : PL.𝔼 n} (hu : X.perpLin τ σ u = u) (hu1 : ‖u‖ = 1) {W : PL.𝔼 τ.val.card}
    (hW : 0 < ⟪C.ν,W⟫) : A.ang (lft C σ u W) = ⟪C.ν,W⟫ • A.dirv C u W := by
  rw [A.ang_eq,tdir_lft C A.sub.subset hu hu1 hW,lft_foot C A.sub.subset hu,lft_perp C A.sub.subset hu,
    norm_smul,hu1,mul_one,Real.norm_of_nonneg hW.le]
  rfl

end ConicalFaceState

namespace StripSetup
open ConicalFaceState
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} (A : P.Cof σ)
  {C : StripCoord τ.val.card (X.axSub τ τ)} {S : StripSetup τ.val.card N (P.state.faceMarks τ)}
  {lam T : ℝ} {s : ℕ} {k : Kernel τ.val.card} {f : S.Family lam T s}
  {fr : S.Frame (PL.𝔼 (N-τ.val.card))} {O : Set (PL.𝔼 τ.val.card)} {Λ r₀ r₁ δ : ℝ}
  (Z : Final k f fr O (amp P.gap) Λ r₀ r₁ δ)

/-- The new exterior map near the prepared face. -/
def Final.Vt (C : StripCoord τ.val.card (X.axSub τ τ)) (y : PL.𝔼 n) : PL.𝔼 N :=
  Z.Φ (stp C σ y) (A.ang y)

/-- A point of the tube where the new map is controlled. -/
structure Final.At (C : StripCoord τ.val.card (X.axSub τ τ)) (y : PL.𝔼 n) : Prop where
  base : X.foot τ σ y ∈ P.base
  inQ : X.foot τ σ y ∈ A.Q
  inK : X.perp τ σ y ∈ A.K
  pos : X.perp τ σ y ≠ 0
  core : stp C σ y ∈ f.core
  low : 17/20*Z.R ≤ ‖X.perp τ σ y‖
  high : ‖X.perp τ σ y‖ ≤ r₀

variable {Z A}

theorem Final.At.link {y : PL.𝔼 n} (h : Z.At A C y) :
    (X.foot τ σ y,tdir τ σ y) ∈ A.O ∧ ‖A.v (X.foot τ σ y,tdir τ σ y)‖ ≤ amp P.gap ∧
      ‖fderiv ℝ A.v (X.foot τ σ y,tdir τ σ y)‖ ≤ amp P.gap ∧
      ∀ w, X.perpLin τ σ w = w → ⟪tdir τ σ y,w⟫ = 0 →
        fderiv ℝ A.v (X.foot τ σ y,tdir τ σ y) (0,w) = 0 → w = 0 :=
  A.link h.base h.inQ (foot_mem_plane A.sub.subset y) (A.tdir_mem h.inK) (tdir_unit h.pos)

theorem Final.At.ang_eq {y : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν) :
    A.ang y = ⟪S.ν,stp C σ y⟫ • A.v (X.foot τ σ y,tdir τ σ y) := by
  rw [hν,stp_height]; exact A.ang_eq y

theorem Final.At.height {y : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν) :
    17/20*Z.R ≤ ⟪S.ν,stp C σ y⟫ ∧ ⟪S.ν,stp C σ y⟫ ≤ r₀ ∧ 0 < ⟪S.ν,stp C σ y⟫ := by
  rw [hν,stp_height]; exact ⟨h.low,h.high,norm_pos_iff.mpr h.pos⟩

theorem Final.At.good {y : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν)
    (hok : Z.Ok (stp C σ y) (A.ang y)) : stp C σ y ∈ Z.good := by
  obtain ⟨h1,h2,_⟩ := h.height hν
  refine Z.ok_good h.core h1 h2 (h.link.2.1) ?_
  rw [← h.ang_eq hν]; exact hok

theorem Final.At.smooth {y : PL.𝔼 n} (h : Z.At A C y) (hr₁ : 0 < r₁) (hlam : 32*lam ≤ 1)
    (hg : stp C σ y ∈ Z.good) : ContDiffAt ℝ ∞ (Z.Vt A C) y :=
  ContDiffAt.comp (g := fun z : PL.𝔼 τ.val.card × PL.𝔼 (N-τ.val.card) => Z.Φ z.1 z.2)
    (f := fun y => (stp C σ y,A.ang y)) y (Z.Φ_smooth hr₁ hlam hg (A.ang y))
    ((stp_contDiffAt C h.pos).prodMk (A.ang_smooth h.pos h.link.1))

/-- The strip derivative at a point of the tube. -/
def Final.Ds (Z : Final k f fr O (amp P.gap) Λ r₀ r₁ δ) (A : P.Cof σ)
    (C : StripCoord τ.val.card (X.axSub τ τ)) (y : PL.𝔼 n) : PL.𝔼 τ.val.card →L[ℝ] PL.𝔼 N :=
  angD (Z.S.fmap Z.R Z.hR Z.hR1) (Z.S.frame fr Z.R Z.hR Z.hR1) S.ν
    (⟪S.ν,stp C σ y⟫*Z.a ⟪S.ν,stp C σ y⟫) (Z.a ⟪S.ν,stp C σ y⟫+⟪S.ν,stp C σ y⟫*deriv Z.a ⟪S.ν,stp C σ y⟫)
    (A.v (X.foot τ σ y,tdir τ σ y)) (fderiv ℝ (A.dirv C (tdir τ σ y)) (stp C σ y)) (stp C σ y)

/-- The transverse frame at a point of the tube. -/
def Final.Bs (Z : Final k f fr O (amp P.gap) Λ r₀ r₁ δ) (σ : X.K.faces)
    (C : StripCoord τ.val.card (X.axSub τ τ)) (y : PL.𝔼 n) : PL.𝔼 (N-τ.val.card) →L[ℝ] PL.𝔼 N :=
  Z.S.frame fr Z.R Z.hR Z.hR1 (stp C σ y)

set_option maxHeartbeats 1000000 in
/-- The derivative on strip vectors. -/
theorem Final.At.deriv_strip {y : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν) (hr₁ : 0 < r₁)
    (hlam : 32*lam ≤ 1) (hg : stp C σ y ∈ Z.good) (z : PL.𝔼 τ.val.card) :
    fderiv ℝ (Z.Vt A C) y (lftD C σ (tdir τ σ y) z) = Z.Ds A C y z := by
  set u := tdir τ σ y with hu
  set W := stp C σ y with hW
  have hu1 : ‖u‖ = 1 := tdir_unit h.pos
  have hu2 : X.perpLin τ σ u = u := tdir_perp y
  have hy : lft C σ u W = y := lft_stp C A.sub.subset h.pos
  obtain ⟨hh1,hh2,hh3⟩ := h.height hν
  have hft : C.ft (org X τ) W = X.foot τ σ y := stp_ft C A.sub.subset y
  have h1 := (h.smooth hr₁ hlam hg).differentiableAt (by simp)
  have h2 : HasFDerivAt (Z.Vt A C) (fderiv ℝ (Z.Vt A C) y) (lft C σ u W) := by
    rw [hy]; exact h1.hasFDerivAt
  have h3 := h2.comp W (hasFDerivAt_lft C u W)
  obtain ⟨g1,g2,_⟩ := Z.good_core hg
  have hv : ContDiffAt ℝ 1 (A.dirv C u) W :=
    (A.dirv_deriv C (by rw [hft]; exact h.link.1)).1.of_le (by exact_mod_cast le_top)
  have h4 := (Z.S.Phi_deriv fr (a := Z.a) (f.sub (Family.core_D g1)) (Z.fmap_smooth g1 g2) (Z.good_inj hlam hg)
    (ampl_smooth (α := Z.α) (Λ := Λ) hr₁ hh3) hv).hasFDerivAt
  have h5 : (Z.Vt A C) ∘ (lft C σ u) =ᶠ[𝓝 W]
      fun W => Z.S.Phi fr (ampl Z.α Λ r₁) Z.R Z.hR Z.hR1 W (⟪S.ν,W⟫ • A.dirv C u W) := by
    have hO : IsOpen {W : PL.𝔼 τ.val.card | 0 < ⟪S.ν,W⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    filter_upwards [hO.mem_nhds hh3] with W' hW'
    have hW' : 0 < ⟪C.ν,W'⟫ := by rw [← hν]; exact hW'
    change Z.Φ (stp C σ (lft C σ u W')) (A.ang (lft C σ u W')) = _
    rw [stp_lft C A.sub.subset hu2 hu1 hW'.le,A.ang_lft C hu2 hu1 hW',hν]
    rfl
  have h6 := (h4.congr_of_eventuallyEq h5).unique h3
  have h7 := congrArg (fun L : PL.𝔼 τ.val.card →L[ℝ] PL.𝔼 N => L z) h6
  have h8 : A.dirv C u W = A.v (X.foot τ σ y,u) := by unfold Cof.dirv; rw [hft]
  rw [h8] at h7
  exact h7.symm

set_option maxHeartbeats 1000000 in
/-- The derivative on link vectors. -/
theorem Final.At.deriv_link {y w : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν) (hr₁ : 0 < r₁)
    (hlam : 32*lam ≤ 1) (hg : stp C σ y ∈ Z.good) (hw : X.perpLin τ σ w = w) (huw : ⟪tdir τ σ y,w⟫ = 0) :
    fderiv ℝ (Z.Vt A C) y w =
      Z.a ⟪S.ν,stp C σ y⟫ • Z.Bs σ C y (fderiv ℝ A.v (X.foot τ σ y,tdir τ σ y) (0,w)) := by
  have h1 : HasFDerivAt (stp C σ) (fderiv ℝ (stp C σ) y) y :=
    ((stp_contDiffAt (k := 1) C h.pos).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt A.ang (fderiv ℝ A.ang y) y :=
    ((A.ang_smooth h.pos h.link.1).differentiableAt (by simp)).hasFDerivAt
  have h3 := (Z.Φ_smooth hr₁ hlam hg (A.ang y)).differentiableAt (by simp)
  -- the map is affine in the angular term
  have h6 : HasFDerivAt (fun x : PL.𝔼 (N-τ.val.card) => Z.Φ (stp C σ y) x)
      (Z.a ⟪S.ν,stp C σ y⟫ • Z.S.frame fr Z.R Z.hR Z.hR1 (stp C σ y)) (A.ang y) :=
    ((Z.S.frame fr Z.R Z.hR Z.hR1 (stp C σ y)).hasFDerivAt.const_smul (Z.a ⟪S.ν,stp C σ y⟫)).const_add _
  have h7 := fderiv_pair (g := fun z : PL.𝔼 τ.val.card × PL.𝔼 (N-τ.val.card) => Z.Φ z.1 z.2) h3 h1 h2 h6
    (stp_deriv_link C h.pos hw huw)
  rw [A.ang_deriv_link h.pos h.link.1 hw huw] at h7
  exact h7

/-- Everything known at an admissible point of the tube. -/
theorem Final.At.out {y : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν) (ham0 : 0 ≤ amp P.gap)
    (ham1 : amp P.gap ≤ 1) (hok : Z.Ok (stp C σ y) (A.ang y)) :
    ∃ t ∈ f.cen, stp C σ y ∈ closedBall t.1 (f.ρs t/2) ∧
      Z.S.AngleOut Z.R t (stp C σ y) (Z.Vt A C y) (Z.Ds A C y) (Z.Bs σ C y) (2*T) (4*lam)
        (Z.a ⟪S.ν,stp C σ y⟫) (amp P.gap) := by
  obtain ⟨h1,h2,_⟩ := h.height hν
  have hft : C.ft (org X τ) (stp C σ y) = X.foot τ σ y := stp_ft C A.sub.subset y
  have hL := (A.dirv_deriv C (u := tdir τ σ y) (W := stp C σ y) (by rw [hft]; exact h.link.1)).2
  rw [hft] at hL
  have hok' := hok
  rw [h.ang_eq hν] at hok'
  obtain ⟨t,ht,hW,h3⟩ := Z.out ham0 h.core h1 h2 (L := fderiv ℝ (A.dirv C (tdir τ σ y)) (stp C σ y))
    h.link.2.1 ((hL.trans h.link.2.2.1).trans ham1) hok'
  rw [← h.ang_eq hν] at h3
  exact ⟨t,ht,hW,h3⟩

set_option maxHeartbeats 1000000 in
/-- The new map is strictly short and an immersion at admissible points of the tube. -/
theorem Final.At.short_inj {y : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν) (hr₁ : 0 < r₁)
    (hlam0 : 0 < lam) (hlam : 32*lam ≤ 1) (ham0 : 0 ≤ amp P.gap) (ham1 : amp P.gap ≤ 1)
    (hok : Z.Ok (stp C σ y) (A.ang y)) :
    (∀ z, z ≠ 0 → ‖fderiv ℝ (Z.Vt A C) y z‖ < ‖z‖) ∧ Function.Injective (fderiv ℝ (Z.Vt A C) y) := by
  have hg := h.good hν hok
  obtain ⟨t,ht,hW,q⟩ := h.out hν ham0 ham1 hok
  set u := tdir τ σ y with hu
  have hu1 : ‖u‖ = 1 := tdir_unit h.pos
  have hu2 : X.perpLin τ σ u = u := tdir_perp y
  have key (x : PL.𝔼 n) : ∃ z w, x = lftD C σ u z+w ∧ X.perpLin τ σ w = w ∧ ⟪u,w⟫ = 0 ∧
      ‖x‖^2 = ‖z‖^2+‖w‖^2 ∧ fderiv ℝ (Z.Vt A C) y x =
        Z.Ds A C y z+Z.a ⟪S.ν,stp C σ y⟫ • Z.Bs σ C y (fderiv ℝ A.v (X.foot τ σ y,u) (0,w)) := by
    obtain ⟨z,w,h1,h2,h3,h4⟩ := split_tube C A.sub.subset hu2 hu1 x
    refine ⟨z,w,h1,h2,h3,h4,?_⟩
    conv_lhs => rw [h1]
    rw [map_add,h.deriv_strip hν hr₁ hlam hg,h.deriv_link hν hr₁ hlam hg h2 h3]
  constructor
  · intro x hx
    obtain ⟨z,w,h1,h2,h3,h4,h5⟩ := key x
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [h5,h4]
    refine q.joint z _ ‖w‖ (norm_nonneg _) ?_ ?_
    · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h.link.2.2.1 ?_ (norm_nonneg _) ham0)
      rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    · by_contra hcon
      push_neg at hcon
      have hw : w = 0 := norm_eq_zero.mp (le_antisymm hcon.2 (norm_nonneg _))
      rw [h1,hcon.1,hw,map_zero,add_zero] at hx
      exact hx rfl
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨z,w,h1,h2,h3,h4,h5⟩ := key x
    rw [h5] at hx
    obtain ⟨e1,e2⟩ := strip_link_inj (l := 4*lam) (by linarith)
      (Z.α_pos.trans_le (Z.a_ge _)) q.point.near q.point.frame_near q.point.frame_low hx
    have e3 := h.link.2.2.2 w h2 h3 e2
    rw [h1,e1,e3,map_zero,add_zero]

end StripSetup
end PL

module

public import TubeCone
public import ConicalOpen
public import LipCompact

@[expose] public section

/-! The angular map of a coface in tube coordinates: bounds, compatibility on common
faces and the Lipschitz estimate of the term `r v(s,u)`. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

/-- The homogeneous angular term. -/
def angF {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E × E → F) (s p : E) : F := ‖p‖ • v (s,‖p‖⁻¹ • p)

/-- The homogeneous angular term along a segment which avoids the origin. -/
theorem angF_segment {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : E × E → F} {s p w : E} {am : ℝ}
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, p+t • w ≠ 0)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ v (s,‖p+t • w‖⁻¹ • (p+t • w)))
    (hv : ∀ t ∈ Icc (0:ℝ) 1, ‖v (s,‖p+t • w‖⁻¹ • (p+t • w))‖ ≤ am)
    (hv' : ∀ t ∈ Icc (0:ℝ) 1, ‖fderiv ℝ v (s,‖p+t • w‖⁻¹ • (p+t • w))‖ ≤ am) :
    ‖angF v s (p+w)-angF v s p‖ ≤ 3*am*‖w‖ := by
  let n₀ : ℝ → ℝ := fun t => ‖p+t • w‖
  let e : ℝ → E := fun t => (n₀ t)⁻¹ • (p+t • w)
  let φ : ℝ → F := fun t => angF v s (p+t • w)
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ => p+t • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add p
  have hLip : LipschitzWith ‖w‖₊ n₀ := by
    refine LipschitzWith.of_dist_le_mul fun t t' => ?_
    rw [Real.dist_eq,Real.dist_eq,coe_nnnorm]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
  have key (t) (ht : t ∈ Icc (0:ℝ) 1) : ∃ φ' : F, HasDerivAt φ φ' t ∧ ‖φ'‖ ≤ 3*am*‖w‖ := by
    have hne := h0 t ht
    have hn0 : n₀ t ≠ 0 := norm_ne_zero_iff.mpr hne
    have h1 : HasDerivAt n₀ (deriv n₀ t) t := ((hline t).differentiableAt.norm ℝ hne).hasDerivAt
    have h2 : |deriv n₀ t| ≤ ‖w‖ := by
      have := norm_deriv_le_of_lipschitz (x₀ := t) hLip
      rwa [Real.norm_eq_abs,coe_nnnorm] at this
    have h3 := (h1.inv hn0).smul (hline t)
    set e' := (n₀ t)⁻¹ • w+(-deriv n₀ t/n₀ t^2) • (p+t • w) with he'
    have h3 : HasDerivAt e e' t := h3
    have h4 : n₀ t • e' = w-(deriv n₀ t) • e t := by
      change _ = w-(deriv n₀ t) • ((n₀ t)⁻¹ • (p+t • w))
      rw [he',smul_add,smul_smul,smul_smul,smul_smul,mul_inv_cancel₀ hn0,one_smul,sub_eq_add_neg,← neg_smul]
      congr 2
      field_simp
    have h5 : ‖e t‖ ≤ 1 := by
      change ‖(n₀ t)⁻¹ • (p+t • w)‖ ≤ 1
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
      exact (inv_mul_cancel₀ hn0).le
    have h6 : ‖n₀ t • e'‖ ≤ 2*‖w‖ := by
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs]
      have := mul_le_mul h2 h5 (norm_nonneg _) (norm_nonneg w)
      linarith
    have h7 : HasDerivAt (fun t => v (s,e t)) (fderiv ℝ v (s,e t) (0,e')) t :=
      HasFDerivAt.comp_hasDerivAt t (hd t ht).hasFDerivAt ((hasDerivAt_const t s).prodMk h3)
    refine ⟨_,h1.smul h7,?_⟩
    have h8 : n₀ t • fderiv ℝ v (s,e t) (0,e') = fderiv ℝ v (s,e t) (0,n₀ t • e') := by
      rw [← map_smul,Prod.smul_mk,smul_zero]
    have ham : 0 ≤ am := (norm_nonneg _).trans (hv t ht)
    have h9 : ‖fderiv ℝ v (s,e t) (0,n₀ t • e')‖ ≤ am*(2*‖w‖) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hv' t ht) ?_ (norm_nonneg _) ham)
      rw [Prod.norm_mk,norm_zero]
      exact max_le (by positivity) h6
    have h10 : ‖deriv n₀ t • v (s,e t)‖ ≤ ‖w‖*am := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul h2 (hv t ht) (norm_nonneg _) (norm_nonneg w)
    rw [h8]
    refine (norm_add_le _ _).trans ?_
    linarith
  choose! φ' hφ hb using key
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := φ) (f' := φ') (C := 3*am*‖w‖)
    (fun t ht => (hφ t ht).hasDerivWithinAt) (fun t ht => hb t ⟨ht.1,ht.2.le⟩)
  simpa [φ] using h

namespace ConicalFaceState
variable (P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol)

/-- The angular data of one coface. -/
structure Cof (σ : X.K.faces) where
  sub : τ.val ⊂ σ.val
  O : Set (PL.𝔼 n × PL.𝔼 n)
  v : PL.𝔼 n × PL.𝔼 n → PL.𝔼 (N-τ.val.card)
  openAt : P.OpenAt σ O v
  K : Set (PL.𝔼 n)
  Q : Set (PL.𝔼 n)
  cone : TubeCone τ σ K Q

theorem exists_cof (hP : P.OpenForm) {σ : X.K.faces} (h : τ.val ⊂ σ.val) : Nonempty (P.Cof σ) := by
  obtain ⟨O,v,hO⟩ := hP σ h
  obtain ⟨K,Q,hK⟩ := exists_tube_cone (X := X) h.subset
  exact ⟨⟨h,O,v,hO,K,Q,hK⟩⟩

variable {P} {σ θ : X.K.faces} (A : P.Cof σ)

/-- The angular term in the chart. -/
def Cof.ang (y : PL.𝔼 n) : PL.𝔼 (N-τ.val.card) := angF A.v (X.foot τ σ y) (X.perp τ σ y)

theorem Cof.ang_eq (y : PL.𝔼 n) : A.ang y = ‖X.perp τ σ y‖ • A.v (X.foot τ σ y,tdir τ σ y) := rfl

/-- A point of the coface over a point of the axis. -/
theorem Cof.isFoot {s p : PL.𝔼 n} (hs : s ∈ A.Q) (hsp : s ∈ X.axPlane τ) (hp : p ∈ A.K) {x : PL.𝔼 X.m}
    (hx : x ∈ simplex σ.val) (he : X.chart σ x = X.chart σ (X.axPt τ s)+p) :
    X.IsFoot σ τ.val (X.axPt τ s) x where
  mem_axis := A.cone.axis s hs hsp
  mem_face := hx
  perp := fun w hw => by
    rw [he,add_sub_cancel_left,← A.cone.perp p hp]
    rw [X.axisDir_eq] at hw
    exact inner_perpLin _ hw

/-- The bounds of the angular map over the whole link. -/
theorem Cof.link {s u : PL.𝔼 n} (hb : s ∈ P.base) (hs : s ∈ A.Q) (hsp : s ∈ X.axPlane τ) (hu : u ∈ A.K)
    (hu1 : ‖u‖ = 1) : (s,u) ∈ A.O ∧ ‖A.v (s,u)‖ ≤ amp P.gap ∧ ‖fderiv ℝ A.v (s,u)‖ ≤ amp P.gap ∧
      ∀ w, X.perpLin τ σ w = w → ⟪u,w⟫ = 0 → fderiv ℝ A.v (s,u) (0,w) = 0 → w = 0 := by
  obtain ⟨ρ,hρ,h1⟩ := A.cone.enter {s} (singleton_subset_iff.mpr hs) isCompact_singleton
  obtain ⟨x,hx,he⟩ := h1 s rfl hsp (ρ • u) (A.cone.cone u hu ρ hρ.le)
    (by rw [norm_smul,hu1,mul_one,Real.norm_of_nonneg hρ.le])
  have hf := A.isFoot hs hsp (A.cone.cone u hu ρ hρ.le) hx he
  have hct : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ s) = s := chart_axPt hsp
  have hd : X.chart σ x-X.chart σ (X.axPt τ s) = ρ • u := by rw [he,add_sub_cancel_left]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff,hu1]; exact one_ne_zero
  have hne : x ≠ X.axPt τ s := by
    intro h
    rw [h,sub_self] at hd
    exact (smul_ne_zero hρ.ne' hu0) hd.symm
  have htu : X.transverseUnit σ (X.axPt τ s) x = u := by
    unfold Polyhedron.transverseUnit
    rw [hd,norm_smul,hu1,mul_one,Real.norm_of_nonneg hρ.le,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
  have hb' : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ s) ∈ P.base := by rw [hct]; exact hb
  have k1 := A.openAt.mem _ _ hf hne hb'
  have k2 := A.openAt.norm_le _ _ hf hne hb'
  have k3 := A.openAt.deriv_le _ _ hf hne hb'
  have k4 := A.openAt.imm _ _ hf hne hb'
  rw [hct,htu] at k1 k2 k3 k4
  refine ⟨k1,k2,k3,fun w hw huw h => k4 w (fun d hd => ?_) huw h⟩
  rw [← hw]
  rw [X.axisDir_eq] at hd
  exact inner_perpLin _ hd

theorem Cof.tdir_mem {y : PL.𝔼 n} (hy : X.perp τ σ y ∈ A.K) : tdir τ σ y ∈ A.K :=
  A.cone.cone _ hy _ (inv_nonneg.mpr (norm_nonneg _))

/-- The angular term at a point of the coface is given by the common angular map. -/
theorem Cof.ang_point {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hb : X.foot τ σ (X.chart σ x) ∈ P.base)
    (hs : X.foot τ σ (X.chart σ x) ∈ A.Q) (h0 : X.perp τ σ (X.chart σ x) ≠ 0) :
    A.v (X.foot τ σ (X.chart σ x),tdir τ σ (X.chart σ x)) =
      P.angle (X.foot τ σ (X.chart σ x)) (x-X.axPt τ (X.foot τ σ (X.chart σ x))) := by
  set y := X.chart σ x with hy
  set s := X.foot τ σ y with hsd
  have hsp : s ∈ X.axPlane τ := foot_mem_plane A.sub.subset y
  have he : X.chart σ x = X.chart σ (X.axPt τ s)+X.perp τ σ y := (tube_point A.sub.subset y).symm
  have hf := A.isFoot hs hsp (A.cone.mem x hx) hx he
  have hct : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ s) = s := chart_axPt hsp
  have hd : X.chart σ x-X.chart σ (X.axPt τ s) = X.perp τ σ y := by
    conv_lhs => rw [he]
    rw [add_sub_cancel_left]
  have hne : x ≠ X.axPt τ s := by
    intro h
    rw [← h,sub_self] at hd
    exact h0 hd.symm
  have k := A.openAt.eq _ _ hf hne (by rw [hct]; exact hb)
  rw [hct] at k
  have htu : X.transverseUnit σ (X.axPt τ s) x = tdir τ σ y := by
    unfold Polyhedron.transverseUnit tdir; rw [hd]
  rw [htu] at k
  exact k

/-- Compatibility on a common face. -/
theorem Cof.ang_common (B : P.Cof θ) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (hb : X.foot τ σ (X.chart σ x) ∈ P.base) (hs : X.foot τ σ (X.chart σ x) ∈ A.Q)
    (hs' : X.foot τ σ (X.chart σ x) ∈ B.Q) (h0 : X.perp τ σ (X.chart σ x) ≠ 0) :
    A.ang (X.chart σ x) = B.ang (X.chart θ x) := by
  have h1 := foot_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  have h2 := perp_norm_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  have h3 : X.perp τ θ (X.chart θ x) ≠ 0 := by
    rw [← norm_ne_zero_iff,← h2]; exact norm_ne_zero_iff.mpr h0
  rw [A.ang_eq,B.ang_eq,A.ang_point hx hb hs h0,B.ang_point hx' (h1 ▸ hb) (h1 ▸ hs') h3,← h1,h2]

/-- Bound of the angular term. -/
theorem Cof.ang_le {y : PL.𝔼 n} (hb : X.foot τ σ y ∈ P.base) (hs : X.foot τ σ y ∈ A.Q)
    (hK : X.perp τ σ y ∈ A.K) (h0 : X.perp τ σ y ≠ 0) : ‖A.ang y‖ ≤ amp P.gap*‖X.perp τ σ y‖ := by
  rw [A.ang_eq,norm_smul,norm_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (A.link hb hs (foot_mem_plane A.sub.subset y) (A.tdir_mem hK) (tdir_unit h0)).2.1 (norm_nonneg _)

/-- The angular map is Lipschitz over compact parts of the axis. -/
theorem Cof.exists_lip {B : Set (PL.𝔼 n)} (hB : IsCompact B) (hBb : B ⊆ P.base) (hBQ : B ⊆ A.Q) :
    ∃ L ≥ (0:ℝ), ∀ s ∈ B, s ∈ X.axPlane τ → ∀ s' ∈ B, s' ∈ X.axPlane τ → ∀ u ∈ A.K, ‖u‖ = 1 →
      ‖A.v (s,u)-A.v (s',u)‖ ≤ L*‖s-s'‖ := by
  have hM : IsCompact ((B ∩ X.axPlane τ) ×ˢ (A.K ∩ sphere (0:PL.𝔼 n) 1)) :=
    (hB.inter_right axPlane_closed).prod ((isCompact_sphere _ _).inter_left A.cone.closed)
  obtain ⟨L,hL,h⟩ := lip_on_compact hM A.openAt.isOpen (fun z hz =>
    (A.link (hBb hz.1.1) (hBQ hz.1.1) hz.1.2 hz.2.1 (by simpa using hz.2.2)).1)
    (A.openAt.smooth.of_le (by exact_mod_cast le_top))
  refine ⟨L,hL,fun s hs hsp s' hs' hsp' u hu hu1 => ?_⟩
  refine (h (s,u) ⟨⟨hs,hsp⟩,hu,by simpa using hu1⟩ (s',u) ⟨⟨hs',hsp'⟩,hu,by simpa using hu1⟩).trans
    (le_of_eq ?_)
  rw [Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]

/-- The Lipschitz estimate of the angular term in a thin tube. -/
theorem Cof.ang_lip {B : Set (PL.𝔼 n)} (hBb : B ⊆ P.base) (hBQ : B ⊆ A.Q) {L r₀ g : ℝ}
    (hL : ∀ s ∈ B, s ∈ X.axPlane τ → ∀ s' ∈ B, s' ∈ X.axPlane τ → ∀ u ∈ A.K, ‖u‖ = 1 →
      ‖A.v (s,u)-A.v (s',u)‖ ≤ L*‖s-s'‖) (hL0 : 0 ≤ L) (hr₀ : L*r₀ ≤ g/16) (ham : 3*amp P.gap ≤ g/16)
    {y y' : PL.𝔼 n} (hy : X.foot τ σ y ∈ B) (hy' : X.foot τ σ y' ∈ B) (hK : X.perp τ σ y ∈ A.K)
    (hK' : X.perp τ σ y' ∈ A.K) (h0 : X.perp τ σ y ≠ 0) (h0' : X.perp τ σ y' ≠ 0)
    (hr' : ‖X.perp τ σ y'‖ ≤ r₀) : ‖A.ang y-A.ang y'‖ ≤ g/8*‖y-y'‖ := by
  set s := X.foot τ σ y with hs
  set s' := X.foot τ σ y' with hs'
  set p := X.perp τ σ y with hp
  set p' := X.perp τ σ y' with hp'
  have hsp : s ∈ X.axPlane τ := foot_mem_plane A.sub.subset y
  have hsp' : s' ∈ X.axPlane τ := foot_mem_plane A.sub.subset y'
  have hseg (t) (ht : t ∈ Icc (0:ℝ) 1) : p'+t • (p-p') ∈ A.K ∧ p'+t • (p-p') ≠ 0 := by
    have e : p'+t • (p-p') = (1-t) • p'+t • p := by module
    rw [e]
    have k1 := A.cone.cone p' hK' (1-t) (by linarith [ht.2])
    have k2 := A.cone.cone p hK t ht.1
    refine ⟨A.cone.convex hK' hK (by linarith [ht.2]) ht.1 (by ring),fun h => ?_⟩
    have k3 : -((1-t) • p') = t • p := by rw [neg_eq_iff_add_eq_zero]; exact h
    have k4 := A.cone.pointed _ k1 (by rw [k3]; exact k2)
    have k5 : t • p = 0 := by rw [← k3,k4,neg_zero]
    have k6 := (smul_eq_zero.mp k4).resolve_right h0'
    have k7 := (smul_eq_zero.mp k5).resolve_right h0
    linarith
  have hunit (q : PL.𝔼 n) (hq : q ∈ A.K) (hq0 : q ≠ 0) : ‖q‖⁻¹ • q ∈ A.K ∧ ‖‖q‖⁻¹ • q‖ = 1 :=
    ⟨A.cone.cone q hq _ (inv_nonneg.mpr (norm_nonneg _)),norm_smul_inv_norm hq0⟩
  have hlk (t) (ht : t ∈ Icc (0:ℝ) 1) := A.link (hBb hy) (hBQ hy) hsp
    (hunit _ (hseg t ht).1 (hseg t ht).2).1 (hunit _ (hseg t ht).1 (hseg t ht).2).2
  have h1 : ‖angF A.v s (p'+(p-p'))-angF A.v s p'‖ ≤ 3*amp P.gap*‖p-p'‖ := by
    refine angF_segment (fun t ht => (hseg t ht).2) (fun t ht => ?_) (fun t ht => (hlk t ht).2.1)
      (fun t ht => (hlk t ht).2.2.1)
    exact (A.openAt.smooth.contDiffAt (A.openAt.isOpen.mem_nhds (hlk t ht).1)).differentiableAt (by simp)
  rw [add_sub_cancel] at h1
  have h2 : ‖angF A.v s p'-angF A.v s' p'‖ ≤ g/16*‖s-s'‖ := by
    unfold angF
    rw [← smul_sub,norm_smul,norm_norm]
    have k1 := hL s hy hsp s' hy' hsp' _ (hunit p' hK' h0').1 (hunit p' hK' h0').2
    calc _ ≤ r₀*(L*‖s-s'‖) := mul_le_mul hr' k1 (norm_nonneg _) ((norm_nonneg _).trans hr')
      _ = L*r₀*‖s-s'‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr₀ (norm_nonneg _)
  have h3 : ‖p-p'‖ ≤ ‖y-y'‖ := by rw [hp,hp',perp_sub]; exact perpLin_le _
  have h4 : ‖s-s'‖ ≤ ‖y-y'‖ := by rw [hs,hs',foot_sub]; exact footLin_le _
  have hg : 0 ≤ g/16 := (mul_nonneg hL0 ((norm_nonneg _).trans hr')).trans hr₀
  have h5 := mul_le_mul_of_nonneg_right ham (norm_nonneg (p-p'))
  have h6 := mul_le_mul_of_nonneg_left h3 hg
  have h7 := mul_le_mul_of_nonneg_left h4 hg
  have h8 := norm_sub_le_norm_sub_add_norm_sub (angF A.v s p) (angF A.v s p') (angF A.v s' p')
  change ‖angF A.v s p-angF A.v s' p'‖ ≤ _
  linarith

/-- The angular term is smooth over the link. -/
theorem Cof.ang_smooth {y : PL.𝔼 n} (h0 : X.perp τ σ y ≠ 0) (hO : (X.foot τ σ y,tdir τ σ y) ∈ A.O) :
    ContDiffAt ℝ ∞ A.ang y := by
  have h1 : ContDiffAt ℝ ∞ (fun y => (X.foot τ σ y,tdir τ σ y)) y :=
    foot_contDiff.contDiffAt.prodMk (tdir_contDiffAt h0)
  have h2 : ContDiffAt ℝ ∞ A.v (X.foot τ σ y,tdir τ σ y) :=
    A.openAt.smooth.contDiffAt (A.openAt.isOpen.mem_nhds hO)
  exact (perp_contDiff.contDiffAt.norm ℝ h0).smul (h2.comp y h1)

end ConicalFaceState
end PL

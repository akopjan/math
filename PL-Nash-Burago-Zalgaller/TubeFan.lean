module

public import TubeDeriv
public import StripFan
public import FaceNoCollision
public import VertexStar

@[expose] public section

/-! Two cofaces at a common point of the tube: the strip data agree, and the
differential fan of the new exterior maps is injective. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

theorem lin_sub_foot (h : τ.val ⊆ σ.val) (x : PL.𝔼 X.m) :
    X.lin σ (x-X.axPt τ (X.foot τ σ (X.chart σ x))) = X.perp τ σ (X.chart σ x) := by
  rw [X.lin_sub]
  have := tube_point h (X.chart σ x)
  nth_rw 1 [← this]
  rw [add_sub_cancel_left]

theorem sub_axPt_mem (h : τ.val ⊆ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (s : PL.𝔼 n) :
    x-X.axPt τ s ∈ faceSpan σ.val := by
  have h1 : x-X.axPt τ s = (x-X.ctr τ)-X.lift τ (s-X.chart τ (X.ctr τ)) := by
    unfold Polyhedron.axPt; abel
  rw [h1]
  exact Submodule.sub_mem _ (sub_mem_faceSpan hx (simplex_mono h (X.ctr_mem τ))) (faceSpan_mono h (lift_mem _))

theorem sector_sub_span {m : ℕ} {σ : Finset (PL.𝔼 m)} {x u : PL.𝔼 m} (hx : x ∈ simplex σ)
    (hu : u ∈ tangentSector σ x) : u ∈ faceSpan σ := by
  obtain ⟨ε,hε,h⟩ := hu
  have h1 := sub_mem_faceSpan (h (ε/2) ⟨by positivity,by linarith⟩) hx
  rw [add_sub_cancel_left] at h1
  have h2 := Submodule.smul_mem _ (ε/2)⁻¹ h1
  rwa [smul_smul,inv_mul_cancel₀ (by positivity),one_smul] at h2

/-- A strip vector is orthogonal to a link vector. -/
theorem lftD_link (C : StripCoord τ.val.card (X.axSub τ τ)) (h : τ.val ⊆ σ.val) {u w : PL.𝔼 n}
    (hw : X.perpLin τ σ w = w) (huw : ⟪u,w⟫ = 0) (z : PL.𝔼 τ.val.card) : ⟪lftD C σ u z,w⟫ = 0 := by
  obtain ⟨e,he,he'⟩ := C.E_mem z
  have he' : X.lin τ e = C.E z := he'
  have h1 : X.trans τ σ (C.E z) ∈ X.axSub τ σ := by
    rw [← he',X.trans_lin (Finset.Subset.refl _) h he]; exact lin_mem_axSub he
  rw [lftD_apply,inner_add_left,real_inner_smul_left,huw,mul_zero,add_zero,real_inner_comm,← hw]
  exact inner_perpLin _ h1

/-- The contact vector of a mark in the face. -/
theorem lftD_mark (C : StripCoord τ.val.card (X.axSub τ τ)) (h : τ.val ⊆ σ.val) {y : PL.𝔼 n}
    (hy : X.perp τ σ y ≠ 0) {a : PL.𝔼 X.m} (ha : a ∈ simplex τ.val) :
    X.chart σ a-y = lftD C σ (tdir τ σ y) (C.pt (X.chart τ (X.ctr τ)) (X.chart τ a) 0-stp C σ y) := by
  rw [← lft_sub,lft_axis C h _ ha,lft_stp C h hy]

/-- The distance to a mark in the face is measured in the strip. -/
theorem stp_mark_dist (C : StripCoord τ.val.card (X.axSub τ τ)) (h : τ.val ⊆ σ.val) {y : PL.𝔼 n}
    (hy : X.perp τ σ y ≠ 0) {a : PL.𝔼 X.m} (ha : a ∈ simplex τ.val) :
    ‖y-X.chart σ a‖ = ‖stp C σ y-C.pt (X.chart τ (X.ctr τ)) (X.chart τ a) 0‖ := by
  rw [norm_sub_rev,lftD_mark C h hy ha,lftD_norm C h (tdir_perp y) (tdir_unit hy),norm_sub_rev]

namespace ConicalFaceState
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol}

/-- Points of the cone near the axis belong to the coface. -/
theorem Cof.enter' (A : P.Cof σ) {s : PL.𝔼 n} (hs : s ∈ A.Q) (hsp : s ∈ X.axPlane τ) :
    ∃ ρ > 0, ∀ x', x'-X.axPt τ s ∈ faceSpan σ.val → X.lin σ (x'-X.axPt τ s) ∈ A.K →
      ‖X.lin σ (x'-X.axPt τ s)‖ ≤ ρ → x' ∈ simplex σ.val := by
  obtain ⟨ρ,hρ,h⟩ := A.cone.enter {s} (singleton_subset_iff.mpr hs) isCompact_singleton
  refine ⟨ρ,hρ,fun x' h1 h2 h3 => ?_⟩
  obtain ⟨x₁,h4,h5⟩ := h s rfl hsp _ h2 h3
  have h6 : x' = x₁ := by
    have h7 := X.lin_inj σ h1 (sub_axPt_mem A.sub.subset h4 s) (by
      rw [X.lin_sub σ x₁,h5,add_sub_cancel_left])
    exact sub_left_injective h7
  rw [h6]; exact h4

/-- The angular map of the coface in terms of the common angular map, for all feet. -/
theorem Cof.v_angle (A : P.Cof σ) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (h0 : X.perp τ σ (X.chart σ x) ≠ 0) {s : PL.𝔼 n} (hs : s ∈ A.Q) (hsp : s ∈ X.axPlane τ)
    (hb : s ∈ P.base) : A.v (s,tdir τ σ (X.chart σ x)) =
      P.angle s (x-X.axPt τ (X.foot τ σ (X.chart σ x))) := by
  set y := X.chart σ x with hy
  set t := X.axPt τ (X.foot τ σ y) with ht
  set u := tdir τ σ y with hu
  have huK : u ∈ A.K := A.tdir_mem (A.cone.mem x hx)
  have hu1 : ‖u‖ = 1 := tdir_unit h0
  obtain ⟨ρ,hρ,h1⟩ := A.enter' hs hsp
  set r := ‖X.perp τ σ y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr h0
  have hl : X.lin σ (x-t) = r • u := by
    rw [ht,hy,lin_sub_foot A.sub.subset,← hy,hr,hu,norm_smul_tdir h0]
  set x' := X.axPt τ s+(ρ*r⁻¹) • (x-t) with hx'
  have e1 : x'-X.axPt τ s = (ρ*r⁻¹) • (x-t) := by rw [hx',add_sub_cancel_left]
  have e2 : X.lin σ (x'-X.axPt τ s) = ρ • u := by
    rw [e1,map_smul,hl,smul_smul,mul_assoc,inv_mul_cancel₀ hr0.ne',mul_one]
  have hx1 : x' ∈ simplex σ.val := by
    refine h1 x' ?_ ?_ ?_
    · rw [e1]; exact Submodule.smul_mem _ _ (sub_axPt_mem A.sub.subset hx _)
    · rw [e2]; exact A.cone.cone u huK ρ hρ.le
    · rw [e2,norm_smul,hu1,mul_one,Real.norm_of_nonneg hρ.le]
  have he : X.chart σ x' = X.chart σ (X.axPt τ s)+ρ • u := by
    rw [← e2,X.lin_sub]; abel
  have hf := A.isFoot hs hsp (A.cone.cone u huK ρ hρ.le) hx1 he
  have hct : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ s) = s := chart_axPt hsp
  have hd : X.chart σ x'-X.chart σ (X.axPt τ s) = ρ • u := by rw [he,add_sub_cancel_left]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff,hu1]; exact one_ne_zero
  have hne : x' ≠ X.axPt τ s := by
    intro h
    rw [h,sub_self] at hd
    exact (smul_ne_zero hρ.ne' hu0) hd.symm
  have htu : X.transverseUnit σ (X.axPt τ s) x' = u := by
    unfold Polyhedron.transverseUnit
    rw [hd,norm_smul,hu1,mul_one,Real.norm_of_nonneg hρ.le,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
  have k := A.openAt.eq _ _ hf hne (by rw [hct]; exact hb)
  rw [hct,htu,e1,P.angle_ray _ _ _ (by positivity)] at k
  exact k

theorem Cof.v_common (A : P.Cof σ) (B : P.Cof θ) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (hx' : x ∈ simplex θ.val) (h0 : X.perp τ σ (X.chart σ x) ≠ 0) {s : PL.𝔼 n} (hs : s ∈ A.Q)
    (hs' : s ∈ B.Q) (hsp : s ∈ X.axPlane τ) (hb : s ∈ P.base) :
    A.v (s,tdir τ σ (X.chart σ x)) = B.v (s,tdir τ θ (X.chart θ x)) := by
  have h1 := foot_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  have h2 := perp_norm_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  have h3 : X.perp τ θ (X.chart θ x) ≠ 0 := by
    rw [← norm_ne_zero_iff,← h2]; exact norm_ne_zero_iff.mpr h0
  rw [A.v_angle hx h0 hs hsp hb,B.v_angle hx' h3 hs' hsp hb,h1]

/-- Derivative of the unit direction of a curve in the cone. -/
theorem unit_curve_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q₀ u w : E} {r β : ℝ}
    (hr : 0 < r) (hu : ‖u‖ = 1) (h0 : q₀ = r • u) (huw : ⟪u,w⟫ = 0) :
    HasDerivAt (fun ε : ℝ => ‖q₀+ε • (β • u+w)‖⁻¹ • (q₀+ε • (β • u+w))) (r⁻¹ • w) 0 := by
  set q' := β • u+w with hq'
  have hn : ‖q₀‖ = r := by rw [h0,norm_smul,hu,mul_one,Real.norm_of_nonneg hr.le]
  have hq0 : q₀ ≠ 0 := by rw [← norm_ne_zero_iff,hn]; exact hr.ne'
  have h3 : HasDerivAt (fun ε : ℝ => q₀+ε • q') q' 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const q').const_add q₀
  have h4 : HasDerivAt (fun ε : ℝ => ‖q₀+ε • q'‖) β 0 := by
    have hq : DifferentiableAt ℝ (fun ε : ℝ => ‖q₀+ε • q'‖) 0 :=
      h3.differentiableAt.norm ℝ (by rw [zero_smul,add_zero]; exact hq0)
    have q3 := (hq.hasDerivAt.pow 2).unique h3.norm_sq
    have q4 : ⟪q₀,q'⟫ = r*β := by
      rw [h0,hq',real_inner_smul_left,inner_add_right,inner_smul_right,huw,real_inner_self_eq_norm_sq,hu]
      ring
    simp only [zero_smul,add_zero,q4,hn] at q3
    have q5 : deriv (fun ε : ℝ => ‖q₀+ε • q'‖) 0 = β := by
      have q6 : (2*r)*deriv (fun ε : ℝ => ‖q₀+ε • q'‖) 0 = (2*r)*β := by
        have : (2:ℝ)*r*deriv (fun ε : ℝ => ‖q₀+ε • q'‖) 0 = 2*(r*β) := by simpa using q3
        linarith
      exact mul_left_cancel₀ (by positivity) q6
    rw [← q5]; exact hq.hasDerivAt
  have hr1 : ‖q₀+(0:ℝ) • q'‖ = r := by rw [zero_smul,add_zero,hn]
  have q1 : HasDerivAt (fun ε : ℝ => ‖q₀+ε • q'‖⁻¹ • (q₀+ε • q'))
      (‖q₀+(0:ℝ) • q'‖⁻¹ • q'+(-β/‖q₀+(0:ℝ) • q'‖^2) • (q₀+(0:ℝ) • q')) 0 :=
    (h4.inv (by rw [hr1]; exact hr.ne')).smul h3
  convert q1 using 1
  rw [hr1,zero_smul,add_zero,h0,hq',smul_add,smul_smul,smul_smul,add_right_comm]
  have : r⁻¹*β+-β/r^2*r = 0 := by field_simp; ring
  rw [← add_smul,this,zero_smul,zero_add]

private theorem quad_zero {A B e₀ : ℝ} (he : 0 < e₀) (h : ∀ ε, 0 < ε → ε ≤ e₀ → ε*A+ε^2*B = 0) : A = 0 := by
  have h1 := h e₀ he le_rfl
  have h2 := h (e₀/2) (by linarith) (by linarith)
  have h3 : e₀*A = 0 := by nlinarith
  exact (mul_eq_zero.mp h3).resolve_left he.ne'

set_option maxHeartbeats 2000000 in
/-- The link fan: tangent vectors into two cofaces with the same strip part and the
same derivative of the angular map coincide. -/
theorem Cof.link_fan (A : P.Cof σ) (B : P.Cof θ) (C : StripCoord τ.val.card (X.axSub τ τ))
    {x u v : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (h0 : X.perp τ σ (X.chart σ x) ≠ 0) (hQ : X.foot τ σ (X.chart σ x) ∈ A.Q)
    (hQ' : X.foot τ σ (X.chart σ x) ∈ B.Q) (hb : X.foot τ σ (X.chart σ x) ∈ P.base)
    (hu : u ∈ tangentSector σ.val x) (hv : v ∈ tangentSector θ.val x) {z : PL.𝔼 τ.val.card} {w w' : PL.𝔼 n}
    (hu1 : X.lin σ u = lftD C σ (tdir τ σ (X.chart σ x)) z+w) (hw : X.perpLin τ σ w = w)
    (huw : ⟪tdir τ σ (X.chart σ x),w⟫ = 0)
    (hv1 : X.lin θ v = lftD C θ (tdir τ θ (X.chart θ x)) z+w') (hw' : X.perpLin τ θ w' = w')
    (huw' : ⟪tdir τ θ (X.chart θ x),w'⟫ = 0)
    (hg : fderiv ℝ A.v (X.foot τ σ (X.chart σ x),tdir τ σ (X.chart σ x)) (0,w) =
      fderiv ℝ B.v (X.foot τ σ (X.chart σ x),tdir τ θ (X.chart θ x)) (0,w')) : u = v := by
  have hfc := foot_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  have hrc := perp_norm_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  have h0' : X.perp τ θ (X.chart θ x) ≠ 0 := by
    rw [← norm_ne_zero_iff,← hrc]; exact norm_ne_zero_iff.mpr h0
  set s := X.foot τ σ (X.chart σ x) with hs
  have hsp : s ∈ X.axPlane τ := foot_mem_plane A.sub.subset _
  set t := X.axPt τ s with ht
  set r := ‖X.perp τ σ (X.chart σ x)‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr h0
  set β := ⟪C.ν,z⟫ with hβ
  obtain ⟨e,he,he'⟩ := C.E_mem z
  have he' : X.lin τ e = C.E z := he'
  -- the same argument for both cofaces
  have side {χ : X.K.faces} (D : P.Cof χ) (hxχ : x ∈ simplex χ.val) (hfχ : X.foot τ χ (X.chart χ x) = s)
      (hrχ : ‖X.perp τ χ (X.chart χ x)‖ = r) (hQχ : s ∈ D.Q) {u : PL.𝔼 X.m} {w : PL.𝔼 n}
      (hu : u ∈ tangentSector χ.val x) (hu1 : X.lin χ u = lftD C χ (tdir τ χ (X.chart χ x)) z+w)
      (hw : X.perpLin τ χ w = w) (huw : ⟪tdir τ χ (X.chart χ x),w⟫ = 0) :
      X.lin χ (u-e) = β • tdir τ χ (X.chart χ x)+w ∧ X.lin χ (x-t) = r • tdir τ χ (X.chart χ x) ∧
      ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∃ ε₀ > 0,
        (∀ ε ∈ Icc (0:ℝ) ε₀, ∀ α : ℝ, 1/2 ≤ α → α ≤ 2 →
          X.IsFoot χ τ.val t (t+α • (c • (x-t))+ε • (u-e)) ∧
          t+α • (c • (x-t))+ε • (u-e) ≠ t ∧
          X.lin χ (t+α • (c • (x-t))+ε • (u-e)-t) = (α*c*r) • tdir τ χ (X.chart χ x)+
            ε • (β • tdir τ χ (X.chart χ x)+w)) ∧
        HasDerivWithinAt (fun ε : ℝ => P.angle s (t+c • (x-t)+ε • (u-e)-t))
          ((c*r)⁻¹ • fderiv ℝ D.v (s,tdir τ χ (X.chart χ x)) (0,w)) (Ici 0) 0 := by
    set uχ := tdir τ χ (X.chart χ x) with huχ
    have hp0 : X.perp τ χ (X.chart χ x) ≠ 0 := by rw [← norm_ne_zero_iff,hrχ]; exact hr0.ne'
    have huχ1 : ‖uχ‖ = 1 := tdir_unit hp0
    have huχp : X.perpLin τ χ uχ = uχ := tdir_perp _
    have l1 : X.lin χ (u-e) = β • uχ+w := by
      rw [map_sub,hu1,lftD_apply,← he',X.trans_lin (Finset.Subset.refl _) D.sub.subset he]
      abel
    have l2 : X.lin χ (x-t) = r • uχ := by
      have := lin_sub_foot D.sub.subset x
      rw [hfχ] at this
      rw [ht,this,← hrχ,huχ,norm_smul_tdir hp0]
    refine ⟨l1,l2,?_⟩
    obtain ⟨ρ,hρ,hent⟩ := D.enter' hQχ hsp
    obtain ⟨εu,hεu,husec⟩ := hu
    set M := ‖β • uχ+w‖ with hM
    have hM0 : 0 ≤ M := norm_nonneg _
    refine ⟨ρ/(4*r),by positivity,fun c hc hcρ => ?_⟩
    have hcr : c*r ≤ ρ/4 := by
      have := mul_le_mul_of_nonneg_right hcρ hr0.le
      rwa [div_mul_eq_mul_div,mul_comm (4:ℝ) r,← div_div,mul_div_assoc,div_self hr0.ne',mul_one] at this
    set ε₀ := min (min (c*εu/4) (ρ/(4*(M+1)))) (c*r/(4*(M+1))) with hε₀
    have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
    have hstep : ∀ ε ∈ Icc (0:ℝ) ε₀, ∀ α : ℝ, 1/2 ≤ α → α ≤ 2 →
        X.IsFoot χ τ.val t (t+α • (c • (x-t))+ε • (u-e)) ∧ t+α • (c • (x-t))+ε • (u-e) ≠ t ∧
          X.lin χ (t+α • (c • (x-t))+ε • (u-e)-t) = (α*c*r) • uχ+ε • (β • uχ+w) := by
      intro ε hε α hα1 hα2
      have m1 : ε ≤ c*εu/4 := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
      have m2 : ε ≤ ρ/(4*(M+1)) := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
      have m3 : ε ≤ c*r/(4*(M+1)) := hε.2.trans (min_le_right _ _)
      have m2' : ε*M ≤ ρ/4 := by
        have := mul_le_mul m2 (by linarith : M ≤ M+1) hM0 (by positivity)
        refine this.trans (le_of_eq ?_)
        field_simp
      have m3' : ε*M ≤ c*r/4 := by
        have := mul_le_mul m3 (by linarith : M ≤ M+1) hM0 (by positivity)
        refine this.trans (le_of_eq ?_)
        field_simp
      set x' := t+α • (c • (x-t))+ε • (u-e) with hx'
      have e1 : x'-t = α • (c • (x-t))+ε • (u-e) := by rw [hx']; abel
      have e2 : X.lin χ (x'-t) = (α*c*r) • uχ+ε • (β • uχ+w) := by
        rw [e1,map_add,map_smul,map_smul,map_smul,l1,l2,smul_smul,smul_smul,mul_assoc]
      have hαc : 0 < α*c := by positivity
      -- the transverse part belongs to the cone
      have e3 : (α*c*r) • uχ+ε • (β • uχ+w) ∈ D.K := by
        have k1 : ε/(α*c) < εu := by
          rw [div_lt_iff₀ hαc]
          have : c*εu/4 < εu*(1/2*c) := by nlinarith [mul_pos hc hεu]
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα1 hc.le) hεu.le
          linarith
        have k2 : r • uχ+(ε/(α*c)) • (β • uχ+w) ∈ D.K := by
          rcases hε.1.eq_or_lt with k3 | k3
          · rw [← k3,zero_div,zero_smul,add_zero,← hrχ,huχ,norm_smul_tdir hp0]
            exact D.cone.mem x hxχ
          · have k4 := D.cone.mem _ (husec (ε/(α*c)) ⟨by positivity,k1⟩)
            have k5 : X.perp τ χ (X.chart χ (x+(ε/(α*c)) • u)) = r • uχ+(ε/(α*c)) • (β • uχ+w) := by
              have k6 : X.chart χ (x+(ε/(α*c)) • u)-X.chart χ x = (ε/(α*c)) • X.lin χ u := by
                rw [← X.lin_sub,add_sub_cancel_left,map_smul]
              have k7 := perp_sub (τ := τ) (σ := χ) (X.chart χ (x+(ε/(α*c)) • u)) (X.chart χ x)
              rw [k6,map_smul,hu1,map_add (X.perpLin τ χ),hw,lftD_apply,map_add (X.perpLin τ χ),
                map_smul (X.perpLin τ χ),huχp,← he',
                X.trans_lin (Finset.Subset.refl _) D.sub.subset he,perpLin_of_mem (lin_mem_axSub he),
                zero_add] at k7
              have k8 : X.perp τ χ (X.chart χ x) = r • uχ := by rw [← hrχ,huχ,norm_smul_tdir hp0]
              rw [← k8,← k7]; abel
            rwa [k5] at k4
        have k3 := D.cone.cone _ k2 (α*c) hαc.le
        have k4 : (α*c) • (r • uχ+(ε/(α*c)) • (β • uχ+w)) = (α*c*r) • uχ+ε • (β • uχ+w) := by
          rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hαc.ne']
        rwa [k4] at k3
      have e4 : ‖(α*c*r) • uχ+ε • (β • uχ+w)‖ ≤ ρ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,huχ1,mul_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hε.1]
        have : α*c*r ≤ 2*(c*r) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hα2 (by positivity)
        change _+ε*M ≤ ρ
        linarith
      have e5 : (α*c*r) • uχ+ε • (β • uχ+w) ≠ 0 := by
        intro h
        have h1 : ‖(α*c*r) • uχ‖ = ‖ε • (β • uχ+w)‖ := by
          rw [eq_neg_of_add_eq_zero_left h,norm_neg]
        rw [norm_smul,norm_smul,huχ1,mul_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hε.1] at h1
        have h2 : 1/2*(c*r) ≤ α*c*r := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hα1 (by positivity)
        have h3 : 0 < c*r := by positivity
        change _ = ε*M at h1
        linarith
      have hxs : x' ∈ simplex χ.val := by
        refine hent x' ?_ (by rw [← ht,e2]; exact e3) (by rw [← ht,e2]; exact e4)
        rw [← ht,e1]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (sub_axPt_mem D.sub.subset hxχ s))) (Submodule.smul_mem _ _ (Submodule.sub_mem _
          (sector_sub_span hxχ ⟨εu,hεu,husec⟩) (faceSpan_mono D.sub.subset he)))
      have hch : X.chart χ x' = X.chart χ (X.axPt τ s)+((α*c*r) • uχ+ε • (β • uχ+w)) := by
        rw [← e2,X.lin_sub,ht]; abel
      refine ⟨D.isFoot hQχ hsp e3 hxs hch,fun h => ?_,e2⟩
      rw [h,sub_self,map_zero] at e2
      exact e5 e2.symm
    refine ⟨ε₀,hε₀0,hstep,?_⟩
    have hct : X.chart ⟨τ.val,τ.property⟩ t = s := chart_axPt hsp
    have hcr0 : 0 < c*r := by positivity
    -- the unit direction along the curve
    have d1 := unit_curve_deriv (β := β) (w := w) (q₀ := (c*r) • uχ) hcr0 huχ1 rfl huw
    have hO := D.link hb hQχ hsp (D.tdir_mem (D.cone.mem x hxχ)) huχ1
    have d2 : HasFDerivAt D.v (fderiv ℝ D.v (s,uχ))
        (s,‖(c*r) • uχ+(0:ℝ) • (β • uχ+w)‖⁻¹ • ((c*r) • uχ+(0:ℝ) • (β • uχ+w))) := by
      have : ‖(c*r) • uχ+(0:ℝ) • (β • uχ+w)‖⁻¹ • ((c*r) • uχ+(0:ℝ) • (β • uχ+w)) = uχ := by
        rw [zero_smul,add_zero,norm_smul,huχ1,mul_one,Real.norm_of_nonneg hcr0.le,smul_smul,
          inv_mul_cancel₀ hcr0.ne',one_smul]
      rw [this]
      exact ((D.openAt.smooth.contDiffAt (D.openAt.isOpen.mem_nhds hO.1)).differentiableAt (by simp)).hasFDerivAt
    have d3 := d2.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) s).prodMk d1)
    have d4 : fderiv ℝ D.v (s,uχ) (0,(c*r)⁻¹ • w) = (c*r)⁻¹ • fderiv ℝ D.v (s,uχ) (0,w) := by
      rw [← map_smul,Prod.smul_mk,smul_zero]
    rw [d4] at d3
    refine d3.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE hε₀0] with ε hε
      obtain ⟨g1,g2,g3⟩ := hstep ε hε 1 (by norm_num) (by norm_num)
      rw [one_smul] at g1 g2 g3
      have g4 := D.openAt.eq _ _ g1 g2 (by rw [hct]; exact hb)
      rw [hct] at g4
      rw [← g4]
      change D.v (s,_) = D.v (s,_)
      unfold Polyhedron.transverseUnit
      rw [← X.lin_sub,g3,one_mul]
    · obtain ⟨g1,g2,g3⟩ := hstep 0 ⟨le_rfl,hε₀0.le⟩ 1 (by norm_num) (by norm_num)
      rw [one_smul] at g1 g2 g3
      have g4 := D.openAt.eq _ _ g1 g2 (by rw [hct]; exact hb)
      rw [hct] at g4
      rw [← g4]
      change D.v (s,_) = D.v (s,_)
      unfold Polyhedron.transverseUnit
      rw [← X.lin_sub,g3,one_mul]
  obtain ⟨a1,a2,c₁,hc₁,a3⟩ := side A hx rfl rfl hQ hu hu1 hw huw
  obtain ⟨b1,b2,c₂,hc₂,b3⟩ := side B hx' hfc.symm hrc.symm hQ' hv hv1 hw' huw'
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  obtain ⟨ε₁,hε₁,a4,a5⟩ := a3 c hc0 (min_le_left _ _)
  obtain ⟨ε₂,hε₂,b4,b5⟩ := b3 c hc0 (min_le_right _ _)
  have hct : X.chart ⟨τ.val,τ.property⟩ t = s := chart_axPt hsp
  have hne : t+c • (x-t) ≠ t := by
    have := (a4 0 ⟨le_rfl,hε₁.le⟩ 1 (by norm_num) (by norm_num)).2.1
    rwa [one_smul,zero_smul,add_zero] at this
  obtain ⟨a,ha⟩ := P.angle_fan σ θ A.sub B.sub t (t+c • (x-t)) (u-e) (v-e) hne (by rw [hct]; exact hb)
    ⟨ε₁,hε₁,fun ε hε => by
      have := (a4 ε hε 1 (by norm_num) (by norm_num)).1; rwa [one_smul] at this⟩
    ⟨ε₂,hε₂,fun ε hε => by
      have := (b4 ε hε 1 (by norm_num) (by norm_num)).1; rwa [one_smul] at this⟩
    _ (by rw [hct]; exact a5) (by rw [hct,hg]; exact b5)
  rw [add_sub_cancel_left] at ha
  -- the radial difference vanishes
  have hvu : v-e = a • (c • (x-t))+(u-e) := by rw [← ha]; abel
  have ha0 : a = 0 := by
    set e₀ := min (min ε₁ ε₂) (1/(2*(|a|+1))) with he₀
    have he₀0 : 0 < e₀ := by rw [he₀]; positivity
    have h1 : 2*a*(c*r)^2 = 0 := by
      refine quad_zero (B := (a*(c*r)+β)^2+‖w‖^2-β^2-‖w'‖^2) he₀0 fun ε hε hεe => ?_
      have m1 : ε ∈ Icc (0:ℝ) ε₁ := ⟨hε.le,hεe.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
      have m2 : ε ∈ Icc (0:ℝ) ε₂ := ⟨hε.le,hεe.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
      have m3 : |ε*a| ≤ 1/2 := by
        rw [abs_mul,abs_of_pos hε]
        have := mul_le_mul (hεe.trans (min_le_right _ _)) (by linarith : |a| ≤ |a|+1) (abs_nonneg _)
          (by positivity)
        refine this.trans (le_of_eq ?_)
        field_simp
      obtain ⟨m4,m5⟩ := abs_le.mp m3
      obtain ⟨g1,_,g3⟩ := a4 ε m1 (1+ε*a) (by linarith) (by linarith)
      obtain ⟨k1,_,k3⟩ := b4 ε m2 1 (by norm_num) (by norm_num)
      have hpt : t+(1+ε*a) • (c • (x-t))+ε • (u-e) = t+(1:ℝ) • (c • (x-t))+ε • (v-e) := by
        rw [hvu]; module
      rw [hpt] at g1 g3
      set x' := t+(1:ℝ) • (c • (x-t))+ε • (v-e) with hx''
      have hn := perp_norm_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset g1.mem_face k1.mem_face
      rw [(isFoot_data A.sub.subset g1).2.1,(isFoot_data B.sub.subset k1).2.1,← X.lin_sub,← X.lin_sub,g3,k3] at hn
      have hsq := congrArg (fun q : ℝ => q^2) hn
      have expand {u w : PL.𝔼 n} (hu : ‖u‖ = 1) (huw : ⟪u,w⟫ = 0) (A : ℝ) :
          ‖A • u+ε • (β • u+w)‖^2 = (A+ε*β)^2+ε^2*‖w‖^2 := by
        have : A • u+ε • (β • u+w) = (A+ε*β) • u+ε • w := by module
        rw [this,norm_add_sq_real,real_inner_smul_left,inner_smul_right,huw,norm_smul,norm_smul,hu,mul_one,
          Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,mul_pow,sq_abs]
        ring
      simp only [expand (tdir_unit h0) huw,expand (tdir_unit h0') huw'] at hsq
      linear_combination hsq
    have h2 : 0 < (c*r)^2 := by positivity
    have h3 : (2*(c*r)^2)*a = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (by positivity)
  rw [ha0,zero_smul,zero_add] at hvu
  exact (sub_left_injective hvu).symm

end ConicalFaceState

namespace StripSetup
open ConicalFaceState
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {A : P.Cof σ} {B : P.Cof θ}
  {C : StripCoord τ.val.card (X.axSub τ τ)} {S : StripSetup τ.val.card N (P.state.faceMarks τ)}
  {lam T : ℝ} {s : ℕ} {k : Kernel τ.val.card} {f : S.Family lam T s}
  {fr : S.Frame (PL.𝔼 (N-τ.val.card))} {O : Set (PL.𝔼 τ.val.card)} {Λ r₀ r₁ δ : ℝ}
  {Z : Final k f fr O (amp P.gap) Λ r₀ r₁ δ}

theorem Final.Vt_common {x : PL.𝔼 X.m} (h : Z.At A C (X.chart σ x)) (h' : Z.At B C (X.chart θ x))
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) :
    Z.Vt A C (X.chart σ x) = Z.Vt B C (X.chart θ x) := by
  have h1 := foot_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  unfold Final.Vt
  rw [stp_common C A.sub.subset B.sub.subset hx hx',A.ang_common B hx hx' h.base h.inQ (h1 ▸ h'.inQ) h.pos]

theorem Final.Ds_common {x : PL.𝔼 X.m} (h : Z.At A C (X.chart σ x)) (h' : Z.At B C (X.chart θ x))
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) :
    Z.Ds A C (X.chart σ x) = Z.Ds B C (X.chart θ x) ∧ Z.Bs σ C (X.chart σ x) = Z.Bs θ C (X.chart θ x) := by
  have h1 := foot_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  have h2 := stp_common C A.sub.subset B.sub.subset hx hx'
  have hsp : X.foot τ σ (X.chart σ x) ∈ X.axPlane τ := foot_mem_plane A.sub.subset _
  have h3 := A.v_common B hx hx' h.pos h.inQ (h1 ▸ h'.inQ) hsp h.base
  have h4 : A.dirv C (tdir τ σ (X.chart σ x)) =ᶠ[𝓝 (stp C σ (X.chart σ x))] B.dirv C (tdir τ θ (X.chart θ x)) := by
    have hO : IsOpen (C.ft (org X τ) ⁻¹' (A.Q ∩ B.Q ∩ P.base)) :=
      ((A.cone.isOpen.inter B.cone.isOpen).inter P.base_open).preimage C.ft_continuous
    have hm : stp C σ (X.chart σ x) ∈ C.ft (org X τ) ⁻¹' (A.Q ∩ B.Q ∩ P.base) := by
      change C.ft (org X τ) (stp C σ (X.chart σ x)) ∈ A.Q ∩ B.Q ∩ P.base
      have : C.ft (org X τ) (stp C σ (X.chart σ x)) = X.foot τ σ (X.chart σ x) := stp_ft C A.sub.subset _
      rw [this]
      exact ⟨⟨h.inQ,h1 ▸ h'.inQ⟩,h.base⟩
    filter_upwards [hO.mem_nhds hm] with W hW
    exact A.v_common B hx hx' h.pos hW.1.1 hW.1.2 (C.ft_mem W) hW.2
  constructor
  · unfold Final.Ds
    rw [← h2,h4.fderiv_eq,h3,h1]
  · unfold Final.Bs
    rw [h2]

/-- The derivative of the new map in strip and link parts. -/
theorem Final.At.split {y : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν) (hr₁ : 0 < r₁)
    (hlam : 32*lam ≤ 1) (hg : stp C σ y ∈ Z.good) (x : PL.𝔼 n) :
    ∃ z w, x = lftD C σ (tdir τ σ y) z+w ∧ X.perpLin τ σ w = w ∧ ⟪tdir τ σ y,w⟫ = 0 ∧
      fderiv ℝ (Z.Vt A C) y x = Z.Ds A C y z+
        Z.a ⟪S.ν,stp C σ y⟫ • Z.Bs σ C y (fderiv ℝ A.v (X.foot τ σ y,tdir τ σ y) (0,w)) := by
  obtain ⟨z,w,h1,h2,h3,_⟩ := split_tube C A.sub.subset (tdir_perp y) (tdir_unit h.pos) x
  refine ⟨z,w,h1,h2,h3,?_⟩
  conv_lhs => rw [h1]
  rw [map_add,h.deriv_strip hν hr₁ hlam hg,h.deriv_link hν hr₁ hlam hg h2 h3]

/-- **Injectivity of the differential fan at admissible points of the tube.** -/
theorem Final.fan_inj {x : PL.𝔼 X.m} (h : Z.At A C (X.chart σ x)) (h' : Z.At B C (X.chart θ x))
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) (hν : S.ν = C.ν) (hr₁ : 0 < r₁)
    (hlam0 : 0 < lam) (hlam : 32*lam ≤ 1) (ham0 : 0 ≤ amp P.gap) (ham1 : amp P.gap ≤ 1)
    (hok : Z.Ok (stp C σ (X.chart σ x)) (A.ang (X.chart σ x))) {u v : PL.𝔼 X.m}
    (hu : u ∈ tangentSector σ.val x) (hv : v ∈ tangentSector θ.val x)
    (he : fderiv ℝ (Z.Vt A C) (X.chart σ x) (X.lin σ u) =
      fderiv ℝ (Z.Vt B C) (X.chart θ x) (X.lin θ v)) : u = v := by
  have h1 := foot_common (σ := σ) (θ := θ) A.sub.subset B.sub.subset hx hx'
  have h2 := stp_common C A.sub.subset B.sub.subset hx hx'
  have hg := h.good hν hok
  obtain ⟨t,ht,hW,q⟩ := h.out hν ham0 ham1 hok
  obtain ⟨z,w,a1,a2,a3,a4⟩ := h.split hν hr₁ hlam hg (X.lin σ u)
  obtain ⟨z',w',b1,b2,b3,b4⟩ := h'.split hν hr₁ hlam (h2 ▸ hg) (X.lin θ v)
  obtain ⟨d1,d2⟩ := Final.Ds_common h h' hx hx'
  rw [a4,b4,← h2,← d1,← d2] at he
  set g := fderiv ℝ A.v (X.foot τ σ (X.chart σ x),tdir τ σ (X.chart σ x)) (0,w) with hgd
  set g' := fderiv ℝ B.v (X.foot τ θ (X.chart θ x),tdir τ θ (X.chart θ x)) (0,w') with hgd'
  have h3 : Z.Ds A C (X.chart σ x) (z-z')+Z.a ⟪S.ν,stp C σ (X.chart σ x)⟫ • Z.Bs σ C (X.chart σ x) (g-g') = 0 := by
    rw [map_sub,map_sub,smul_sub]
    have := sub_eq_zero.mpr he
    rw [← this]; abel
  obtain ⟨e1,e2⟩ := strip_link_inj (l := 4*lam) (by linarith)
    (Z.α_pos.trans_le (Z.a_ge _)) q.point.near q.point.frame_near q.point.frame_low h3
  have hz : z = z' := sub_eq_zero.mp e1
  have hgg : g = g' := sub_eq_zero.mp e2
  rw [← hz] at b1
  rw [hgd,hgd',← h1] at hgg
  exact A.link_fan B C hx hx' h.pos h.inQ (h1 ▸ h'.inQ) h.base hu hv a1 a2 a3 b1 b2 b3 hgg

/-- A combination of contact vectors at a point of the coface comes from the strip. -/
theorem Final.contactVec {y : PL.𝔼 n} (h : Z.At A C y) {κ : Type*} (I : Finset κ) (p : κ → PL.𝔼 X.m)
    (hI : ∀ i ∈ I, p i ∈ simplex τ.val ∧ ∃ j, Z.S.pts j = C.pt (org X τ) (X.chart τ (p i)) 0 ∧
      ‖Z.Vt A C y-Z.S.vals j‖ = ‖stp C σ y-Z.S.pts j‖) {z' : PL.𝔼 n}
    (hz : z' ∈ Submodule.span ℝ {v | ∃ i ∈ I, v = X.chart σ (p i)-y}) :
    ∃ z v, z' = lftD C σ (tdir τ σ y) z ∧ ContactVec Z.S.pts Z.S.vals (stp C σ y) (Z.Vt A C y) z v := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨h1,j,h2,h3⟩ := hI i hi
    refine ⟨Z.S.pts j-stp C σ y,_,?_,ContactVec.of_active j h3⟩
    rw [h2]; exact lftD_mark C A.sub.subset h.pos h1
  | zero => exact ⟨0,0,(map_zero _).symm,ContactVec.zero⟩
  | add x y' _ _ hx hy =>
    obtain ⟨z,v,h1,h2⟩ := hx
    obtain ⟨z',v',h1',h2'⟩ := hy
    exact ⟨z+z',v+v',by rw [map_add,← h1,← h1'],h2.add h2'⟩
  | smul a x _ hx =>
    obtain ⟨z,v,h1,h2⟩ := hx
    exact ⟨a • z,a • v,by rw [map_smul,← h1],h2.smul a⟩

/-- **Condition (28) at admissible points of the tube.** -/
theorem Final.fan_bound {x : PL.𝔼 X.m} (h : Z.At A C (X.chart σ x)) (h' : Z.At B C (X.chart θ x))
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) (hν : S.ν = C.ν) (hr₁ : 0 < r₁)
    (hT : 0 ≤ T) (hlam0 : 0 < lam) (hlam : 64*lam ≤ 1) (ham0 : 0 ≤ amp P.gap) (ham1 : amp P.gap ≤ 1)
    (hok : Z.Ok (stp C σ (X.chart σ x)) (A.ang (X.chart σ x))) {κ : Type*} (I : Finset κ)
    (p : κ → PL.𝔼 X.m)
    (hI : ∀ i ∈ I, p i ∈ simplex τ.val ∧ ∃ j, Z.S.pts j = C.pt (org X τ) (X.chart τ (p i)) 0 ∧
      ‖Z.Vt A C (X.chart σ x)-Z.S.vals j‖ = ‖stp C σ (X.chart σ x)-Z.S.pts j‖)
    {r : ℕ} (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (hL : LinearMap.range L = Submodule.span ℝ {v | ∃ i ∈ I, v = p i-x})
    (hLn : ∀ z, ‖X.lin σ (L z)‖ = ‖z‖) {u v : PL.𝔼 X.m}
    (hu0 : ∀ z, ⟪X.lin σ (L z),X.lin σ u⟫ = 0) (hv0 : ∀ z, ⟪X.lin θ (L z),X.lin θ v⟫ = 0)
    {η : ℝ} (hη : 2*Real.sqrt (8*lam)+6*T ≤ η) (z s' : PL.𝔼 r) :
    |⟪fderiv ℝ (Z.Vt A C) (X.chart σ x) (X.lin σ (L z)),fderiv ℝ (Z.Vt A C) (X.chart σ x) (X.lin σ u)-
        fderiv ℝ (Z.Vt B C) (X.chart θ x) (X.lin θ v)⟫| ≤
      Real.sqrt (‖z‖^2-‖fderiv ℝ (Z.Vt A C) (X.chart σ x) (X.lin σ (L z))‖^2)*
        (η*‖fderiv ℝ (Z.Vt A C) (X.chart σ x) (X.lin σ u)-fderiv ℝ (Z.Vt B C) (X.chart θ x) (X.lin θ v)-
          fderiv ℝ (Z.Vt A C) (X.chart σ x) (X.lin σ (L s'))‖) := by
  have hlam' : 32*lam ≤ 1 := by linarith
  have h2 := stp_common C A.sub.subset B.sub.subset hx hx'
  have hg := h.good hν hok
  obtain ⟨t,ht,hW,q⟩ := h.out hν ham0 ham1 hok
  obtain ⟨zu,w,a1,a2,a3,a4⟩ := h.split hν hr₁ hlam' hg (X.lin σ u)
  obtain ⟨zv,w',b1,b2,b3,b4⟩ := h'.split hν hr₁ hlam' (h2 ▸ hg) (X.lin θ v)
  obtain ⟨d1,d2⟩ := Final.Ds_common h h' hx hx'
  -- contact vectors in the strip, the same for both cofaces
  have hspan {χ : X.K.faces} {R : P.Cof χ} (hχ : Z.At R C (X.chart χ x)) (z : PL.𝔼 r)
      (hIχ : ∀ i ∈ I, p i ∈ simplex τ.val ∧ ∃ j, Z.S.pts j = C.pt (org X τ) (X.chart τ (p i)) 0 ∧
        ‖Z.Vt R C (X.chart χ x)-Z.S.vals j‖ = ‖stp C χ (X.chart χ x)-Z.S.pts j‖) :
      X.lin χ (L z) ∈ Submodule.span ℝ {v | ∃ i ∈ I, v = X.chart χ (p i)-X.chart χ x} := by
    have k1 : L z ∈ Submodule.span ℝ {v | ∃ i ∈ I, v = p i-x} := by rw [← hL]; exact ⟨z,rfl⟩
    have k2 := Submodule.mem_map_of_mem (f := (X.lin χ).toLinearMap) k1
    rw [Submodule.map_span] at k2
    refine Submodule.span_mono ?_ k2
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,X.lin_sub χ _ _⟩
  have hinner {u₁ w₁ : PL.𝔼 n} {z₁ z₂ : PL.𝔼 τ.val.card} {χ : X.K.faces} (hχ : τ.val ⊆ χ.val)
      (k1 : ‖u₁‖ = 1) (k2 : X.perpLin τ χ u₁ = u₁) (k3 : X.perpLin τ χ w₁ = w₁) (k4 : ⟪u₁,w₁⟫ = 0)
      (k5 : ⟪lftD C χ u₁ z₁,lftD C χ u₁ z₂+w₁⟫ = 0) : ⟪z₁,z₂⟫ = 0 := by
    rw [inner_add_right,lftD_link C hχ k3 k4,add_zero,lftD_inner C hχ k2 k1] at k5
    exact k5
  -- the strip vector of `L z` is the same in both charts
  have hcv (z : PL.𝔼 r) : ∃ ζ' v', X.lin σ (L z) = lftD C σ (tdir τ σ (X.chart σ x)) ζ' ∧
      X.lin θ (L z) = lftD C θ (tdir τ θ (X.chart θ x)) ζ' ∧
      ContactVec Z.S.pts Z.S.vals (stp C σ (X.chart σ x)) (Z.Vt A C (X.chart σ x)) ζ' v' := by
    have k1 : L z ∈ Submodule.span ℝ {v | ∃ i ∈ I, v = p i-x} := by rw [← hL]; exact ⟨z,rfl⟩
    generalize L z = y₀ at k1 ⊢
    induction k1 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,hi,rfl⟩ := hy
      obtain ⟨k2,j,k3,k4⟩ := hI i hi
      refine ⟨Z.S.pts j-stp C σ (X.chart σ x),_,?_,?_,ContactVec.of_active j k4⟩
      · rw [k3,X.lin_sub]; exact lftD_mark C A.sub.subset h.pos k2
      · rw [k3,X.lin_sub,h2]; exact lftD_mark C B.sub.subset h'.pos k2
    | zero => exact ⟨0,0,by rw [map_zero,map_zero],by rw [map_zero,map_zero],ContactVec.zero⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨z₁,v₁,k2,k3,k4⟩ := hy
      obtain ⟨z₂,v₂,k2',k3',k4'⟩ := hy'
      exact ⟨z₁+z₂,v₁+v₂,by rw [map_add,map_add,k2,k2'],by rw [map_add,map_add,k3,k3'],k4.add k4'⟩
    | smul a y _ hy =>
      obtain ⟨z₁,v₁,k2,k3,k4⟩ := hy
      exact ⟨a • z₁,a • v₁,by rw [map_smul,map_smul,k2],by rw [map_smul,map_smul,k3],k4.smul a⟩
  obtain ⟨ζ₁,v₁,c1,c2,c3⟩ := hcv z
  obtain ⟨ζ₂,v₂,c1',c2',c3'⟩ := hcv s'
  have hu1 : ‖tdir τ σ (X.chart σ x)‖ = 1 := tdir_unit h.pos
  have hv1 : ‖tdir τ θ (X.chart θ x)‖ = 1 := tdir_unit h'.pos
  have hort {z : PL.𝔼 r} {ζ' : PL.𝔼 τ.val.card} (k1 : X.lin σ (L z) = lftD C σ (tdir τ σ (X.chart σ x)) ζ')
      (k2 : X.lin θ (L z) = lftD C θ (tdir τ θ (X.chart θ x)) ζ') : ⟪ζ',zu-zv⟫ = 0 := by
    have k3 := hu0 z
    have k4 := hv0 z
    rw [k1,a1] at k3
    rw [k2,b1] at k4
    rw [inner_sub_right,hinner A.sub.subset hu1 (tdir_perp _) a2 a3 k3,
      hinner B.sub.subset hv1 (tdir_perp _) b2 b3 k4,sub_zero]
  have hD (ζ' : PL.𝔼 τ.val.card) : fderiv ℝ (Z.Vt A C) (X.chart σ x) (lftD C σ (tdir τ σ (X.chart σ x)) ζ') =
      Z.Ds A C (X.chart σ x) ζ' := h.deriv_strip hν hr₁ hlam' hg ζ'
  set am' := Z.a ⟪S.ν,stp C σ (X.chart σ x)⟫ with ham'
  set g := fderiv ℝ A.v (X.foot τ σ (X.chart σ x),tdir τ σ (X.chart σ x)) (0,w)
  set g' := fderiv ℝ B.v (X.foot τ θ (X.chart θ x),tdir τ θ (X.chart θ x)) (0,w')
  have hw : fderiv ℝ (Z.Vt A C) (X.chart σ x) (X.lin σ u)-fderiv ℝ (Z.Vt B C) (X.chart θ x) (X.lin θ v) =
      Z.Ds A C (X.chart σ x) (zu-zv)+Z.Bs σ C (X.chart σ x) (am' • (g-g')) := by
    rw [a4,b4,← h2,← d1,← d2,map_sub,map_smul,map_sub,smul_sub]
    abel
  have hn : ‖z‖ = ‖ζ₁‖ := by
    rw [← hLn z,c1,lftD_norm C A.sub.subset (tdir_perp _) hu1]
  rw [hw,c1,c1',hD,hD,hn]
  refine q.point.fan_bound (by linarith) (by linarith) (by linarith) c3 (hort c1 c2) (hort c1' c2') ?_
  have e1 : 2*(4*lam) = 8*lam := by ring
  rw [e1]; linarith

/-- **Condition (27) at admissible points of the tube.** -/
theorem Final.contact {y : PL.𝔼 n} (h : Z.At A C y) (hν : S.ν = C.ν) (hr₁ : 0 < r₁)
    (hT : 0 ≤ T) (hlam : 32*lam ≤ 1) (ham0 : 0 ≤ amp P.gap) (ham1 : amp P.gap ≤ 1)
    (hok : Z.Ok (stp C σ y) (A.ang y)) {κ : Type*} (I : Finset κ) (p : κ → PL.𝔼 X.m) (q : κ → PL.𝔼 N)
    (hI : ∀ i ∈ I, p i ∈ simplex τ.val ∧ ∃ j, Z.S.pts j = C.pt (org X τ) (X.chart τ (p i)) 0 ∧
      Z.S.vals j = q i ∧ ‖Z.Vt A C y-Z.S.vals j‖ = ‖stp C σ y-Z.S.pts j‖)
    {r : ℕ} (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (V : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N)
    (hL : LinearMap.range L.toLinearMap = Submodule.span ℝ {v | ∃ i ∈ I, v = X.chart σ (p i)-y})
    (hV : ∀ i ∈ I, ∀ u, L u = X.chart σ (p i)-y → V u = q i-Z.Vt A C y) {η : ℝ}
    (hη : 2*Real.sqrt (2*T) ≤ η) : DiffContactCond η (fderiv ℝ (Z.Vt A C) y) L V := by
  have hg := h.good hν hok
  obtain ⟨t,ht,hW,q'⟩ := h.out hν ham0 ham1 hok
  refine q'.point.diffContact (by linarith) (Lf := lftD C σ (tdir τ σ y))
    (lftD_norm C A.sub.subset (tdir_perp y) (tdir_unit h.pos)) (h.deriv_strip hν hr₁ hlam hg) I
    (fun i => X.chart σ (p i)-y) (fun i => q i-Z.Vt A C y) (fun i hi => ?_) L V hL hV hη
  obtain ⟨h1,j,h2,h3,h4⟩ := hI i hi
  refine ⟨j,h4,?_,by rw [h3]⟩
  rw [h2]; exact lftD_mark C A.sub.subset h.pos h1

end StripSetup
end PL

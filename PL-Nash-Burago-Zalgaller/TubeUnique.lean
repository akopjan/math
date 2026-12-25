module

public import TubeRep

@[expose] public section

/-! Two points of the tube with the same new value near one point of the prepared face are
equal (§12), for one fixed step. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

/-- Points of the hull of a subfamily have weights supported there. -/
theorem hull_weights {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ] (p : κ → V) (I : Set κ) {z : V}
    (hz : z ∈ convexHull ℝ (p '' I)) : ∃ b : κ → ℝ, (∀ l, 0 ≤ b l) ∧ ∑ l, b l = 1 ∧ (∀ l, 0 < b l → l ∈ I) ∧
      ∑ l, b l • p l = z := by
  classical
  refine convexHull_min (t := {z | ∃ b : κ → ℝ, (∀ l, 0 ≤ b l) ∧ ∑ l, b l = 1 ∧ (∀ l, 0 < b l → l ∈ I) ∧
      ∑ l, b l • p l = z}) ?_ ?_ hz
  · rintro _ ⟨l,hl,rfl⟩
    refine ⟨fun k => if k = l then 1 else 0,fun k => ?_,?_,fun k hk => ?_,?_⟩
    · dsimp only; split_ifs
      · exact zero_le_one
      · exact le_rfl
    · rw [Finset.sum_ite_eq']; simp
    · dsimp only at hk
      split_ifs at hk with h
      · rw [h]; exact hl
      · exact absurd hk (lt_irrefl _)
    · simp only [ite_smul,one_smul,zero_smul]
      rw [Finset.sum_ite_eq']; simp
  · rintro z ⟨b,b1,b2,b3,rfl⟩ z' ⟨b',b1',b2',b3',rfl⟩ a a' ha ha' haa
    refine ⟨fun l => a*b l+a'*b' l,fun l => add_nonneg (mul_nonneg ha (b1 l)) (mul_nonneg ha' (b1' l)),?_,
      fun l hl => ?_,?_⟩
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,b2,b2',mul_one,mul_one,haa]
    · by_contra hn
      have h1 : b l = 0 := le_antisymm (not_lt.mp fun h => hn (b3 l h)) (b1 l)
      have h2 : b' l = 0 := le_antisymm (not_lt.mp fun h => hn (b3' l h)) (b1' l)
      simp only [h1,h2,mul_zero,add_zero] at hl
      exact lt_irrefl _ hl
    · rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [add_smul,mul_smul,mul_smul]

open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

private theorem ray_le {σ θ : X.K.faces} (h : τ.val ⊆ σ.val) (h' : τ.val ⊆ θ.val) {t p p' : PL.𝔼 X.m}
    (ht : t ∈ simplex τ.val) (hp : p ∈ simplex σ.val) (hp' : p' ∈ simplex θ.val) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) (he : p'-t = c • (p-t))
    (hn : ‖X.perp τ σ (X.chart σ p)‖ = ‖X.perp τ θ (X.chart θ p')‖) (h0 : X.perp τ σ (X.chart σ p) ≠ 0) :
    p' = p := by
  have h1 : p' = (1-c) • t+c • p := by
    rw [sub_eq_iff_eq_add.mp he,smul_sub,sub_smul,one_smul]; abel
  have h2 : p' ∈ simplex σ.val := by
    rw [h1]
    exact (convex_convexHull ℝ _) (simplex_mono h ht) hp (by linarith) hc.le (by ring)
  have h3 := perp_norm_common (σ := σ) (θ := θ) h h' h2 hp'
  have h4 : X.perp τ σ (X.chart σ p') = c • X.perp τ σ (X.chart σ p) := by
    have a1 (q : PL.𝔼 X.m) : X.perp τ σ (X.chart σ q) = X.perpLin τ σ (X.lin σ (q-t)) := by
      have a2 : X.perp τ σ (X.chart σ t) = 0 := perp_axis ht
      calc X.perp τ σ (X.chart σ q) = X.perp τ σ (X.chart σ q)-X.perp τ σ (X.chart σ t) := by rw [a2,sub_zero]
        _ = X.perpLin τ σ (X.lin σ (q-t)) := by
          unfold Polyhedron.perp
          rw [← map_sub,sub_sub_sub_cancel_right,X.lin_sub]
    rw [a1,a1,he,map_smul,map_smul]
  rw [h4,norm_smul,Real.norm_of_nonneg hc.le] at h3
  have h5 : c = 1 := by
    have h6 := norm_pos_iff.mpr h0
    have h7 : c*‖X.perp τ σ (X.chart σ p)‖ = 1*‖X.perp τ σ (X.chart σ p)‖ := by
      rw [one_mul]; exact h3.trans hn.symm
    exact mul_right_cancel₀ h6.ne' h7
  rw [h5,one_smul] at he
  exact sub_left_injective he

/-- Points on one ray over the face, at the same distance from it, are equal. -/
theorem ray_eq {σ θ : X.K.faces} (h : τ.val ⊆ σ.val) (h' : τ.val ⊆ θ.val) {t p p' : PL.𝔼 X.m}
    (ht : t ∈ simplex τ.val) (hp : p ∈ simplex σ.val) (hp' : p' ∈ simplex θ.val) {c : ℝ} (hc : 0 < c)
    (he : p'-t = c • (p-t))
    (hn : ‖X.perp τ σ (X.chart σ p)‖ = ‖X.perp τ θ (X.chart θ p')‖) (h0 : X.perp τ σ (X.chart σ p) ≠ 0) :
    p' = p := by
  rcases le_total c 1 with hc1 | hc1
  · exact ray_le h h' ht hp hp' hc hc1 he hn h0
  · refine (ray_le h' h ht hp' hp (inv_pos.mpr hc) (inv_le_one_of_one_le₀ hc1) ?_ hn.symm ?_).symm
    · rw [he,inv_smul_smul₀ hc.ne']
    · rw [← norm_pos_iff,← hn,norm_pos_iff]; exact h0

namespace Tube
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ} (D : Tube P lam T s)

/-- Strip points with feet in the closed base lie in the closed slab. -/
theorem mem_closure_O {W : PL.𝔼 τ.val.card} (h : D.C.ft (org X τ) W ∈ closure D.B₀)
    (h1 : |⟪D.C.ν,W⟫| < D.h₀) : W ∈ closure D.O₀ := by
  have h2 := D.ax₀ _ h (D.C.ft_mem W)
  have h3 : Continuous fun s => D.C.pt (org X τ) s ⟪D.C.ν,W⟫ :=
    D.C.pt_continuous.comp (continuous_id.prodMk continuous_const)
  have h4 : D.C.pt (org X τ) (D.C.ft (org X τ) W) ⟪D.C.ν,W⟫ ∈ closure D.O₀ := by
    refine map_mem_closure (f := fun s => D.C.pt (org X τ) s ⟪D.C.ν,W⟫) h3 h2 ?_
    rintro s ⟨hs,hsp⟩
    constructor
    · change D.C.ft (org X τ) (D.C.pt (org X τ) s ⟪D.C.ν,W⟫) ∈ D.B₀
      rw [D.C.ft_pt (o := org X τ) hsp]; exact hs
    · change |⟪D.C.ν,D.C.pt (org X τ) s ⟪D.C.ν,W⟫⟫| < D.h₀
      rw [D.C.height_pt]; exact h1
  rwa [D.C.pt_ft] at h4

namespace Step
variable {D} (E : D.Step)

theorem pts_short (i j) : ‖E.Z.S.vals i-E.Z.S.vals j‖ ≤ ‖E.Z.S.pts i-E.Z.S.pts j‖ := by
  have := E.Z.S.lipP.dist_le_mul (E.Z.S.pts i) (E.Z.S.pts j)
  rwa [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,E.Z.S.P_vals,E.Z.S.P_vals] at this

theorem notS' {σ : X.K.faces} (h : τ.val ⊂ σ.val) : σ.val ∉ E.S' := by
  intro h1
  rcases Finset.mem_insert.mp h1 with h1 | h1
  · exact h.ne h1.symm
  · exact D.coface_notS h h1

variable {E}
variable {x x' : PL.𝔼 X.m} {R R' : PL.𝔼 N} {sx sx' : PL.𝔼 τ.val.card}

/-- The angle at the exterior point. -/
def TubeKind.ang (k : E.TubeKind x R sx) : PL.𝔼 (N-τ.val.card) :=
  (D.cof k.σ k.h).v (X.foot τ k.σ (X.chart k.σ k.p),tdir τ k.σ (X.chart k.σ k.p))

theorem TubeKind.ang_le (k : E.TubeKind x R sx) : ‖k.ang‖ ≤ amp P.gap := (E.T_at k.h k.T).link.2.1

theorem TubeKind.height_pos (k : E.TubeKind x R sx) : 0 < ⟪D.S.ν,sx⟫ := by
  rw [D.hν,k.hsx,stp_height]; exact norm_pos_iff.mpr k.str.2.2

theorem AxKind.height_zero (k : E.AxKind x R sx) : ⟪D.S.ν,sx⟫ = 0 := by
  rw [D.hν,k.hsx]; exact D.ax_height _

/-- The point is on a join of the strip map with constant angle. -/
theorem TubeKind.join (k : E.TubeKind x R sx) : ∃ J : MarkedJoin E.Z.S.pts E.Z.S.vals (E.Z.Ψ fun _ => k.ang),
    J.y = stp D.C k.σ (X.chart k.σ k.p) ∧ J.y ∈ E.Z.adm (fun _ => k.ang) ∧ 0 < J.weight none ∧
      J.point = sx ∧ J.image = R := by
  obtain ⟨y,hy⟩ : ∃ y, y = stp D.C k.σ (X.chart k.σ k.p) := ⟨_,rfl⟩
  have hA := E.T_at k.h k.T
  have hv : E.Z.Ψ (fun _ => k.ang) y = E.Z.Vt (D.cof k.σ k.h) D.C (X.chart k.σ k.p) := by
    change E.Z.Φ y (⟪D.S.ν,y⟫ • k.ang) = E.Z.Φ (stp D.C k.σ (X.chart k.σ k.p)) ((D.cof k.σ k.h).ang (X.chart k.σ k.p))
    rw [hA.ang_eq D.hν,hy]; rfl
  have hhe : ⟪D.S.ν,y⟫ = ‖X.perp τ k.σ (X.chart k.σ k.p)‖ := by rw [D.hν,hy]; exact stp_height D.C _
  have hft : D.C.ft (org X τ) y = X.foot τ k.σ (X.chart k.σ k.p) := by rw [hy]; exact stp_ft D.C k.h.subset _
  have hcon (l) (hl : 0 < k.w l) : ‖E.V k.σ (X.chart k.σ k.p)-E.val (E.ixs l)‖ =
      ‖X.chart k.σ k.p-X.chart k.σ (E.pnt (E.ixs l))‖ := by
    obtain ⟨a1,a2,a3⟩ := E.ixs_spec l
    rw [E.T_val k.h k.T,stp_mark_dist D.C k.h.subset hA.pos a1,← a3]
    have := k.contact l hl
    rw [a2] at this
    exact this
  have hrig : ∀ i j, 0 < k.w i → 0 < k.w j → ‖E.Z.S.pts i-E.Z.S.pts j‖ = ‖E.Z.S.vals i-E.Z.S.vals j‖ := by
    intro i j hi hj
    obtain ⟨a1,a2,a3⟩ := E.ixs_spec i
    obtain ⟨b1,b2,b3⟩ := E.ixs_spec j
    have h1 := E.rigid (E.notS' k.h) ((E.mem_Adm k.h).mpr (Or.inr k.T)) (E.ixs i) (E.ixs j)
      (simplex_mono k.h.subset a1) (simplex_mono k.h.subset b1) (hcon i hi) (hcon j hj)
    rw [a2,b2,a3,b3,D.C.pt_dist (o := org X τ) (chart_mem_plane a1) (chart_mem_plane b1),X.chart_dist_sub k.h.subset a1 b1]
    exact h1
  have hok : ∀ l, ‖E.Z.Ψ (fun _ => k.ang) y-E.Z.S.vals l‖ ≤ ‖y-E.Z.S.pts l‖ := fun l => by
    rw [hv,hy]; exact k.T.2.2.2.2 l
  let J : MarkedJoin E.Z.S.pts E.Z.S.vals (E.Z.Ψ fun _ => k.ang) :=
    { y := y
      weight := fun l => l.elim k.w₀ k.w
      nonneg := fun l => by cases l with
        | none => exact k.pos.le
        | some l => exact k.nonneg l
      total := by rw [Fintype.sum_option]; exact k.total
      admissible := hok
      contact := fun l hl => by rw [hv,hy]; exact k.contact l hl
      rigid := hrig }
  refine ⟨J,hy,⟨⟨⟨?_,?_⟩,?_,?_⟩,hok⟩,k.pos,?_,?_⟩
  · change y ∈ D.f.core; rw [hy]; exact hA.core
  · refine D.mem_closure_O (W := y) (by rw [hft]; exact k.T.2.1) ?_
    rw [← D.hν,hhe,abs_of_nonneg (norm_nonneg _)]
    exact k.T.2.2.2.1.trans_lt D.r₀_h
  · change 17/20*E.Z.R ≤ ⟪D.S.ν,y⟫; rw [hhe]; exact hA.low
  · change ⟪D.S.ν,y⟫ ≤ D.r₀; rw [hhe]; exact hA.high
  · rw [MarkedJoin.point_eq]
    change k.w₀ • y+∑ l, k.w l • E.Z.S.pts l = sx
    rw [hy]; exact k.str.1
  · rw [MarkedJoin.image_eq]
    change k.w₀ • E.Z.Ψ (fun _ => k.ang) y+∑ l, k.w l • E.Z.S.vals l = R
    rw [hv]; exact k.tgt

theorem am_gap (D : Tube P lam T s) : amp P.gap ≤ D.S.gap/8 := by rw [D.hgap]; exact D.am8

/-- Equal strip points with equal angles come from equal points. -/
theorem TubeKind.eq_of (k : E.TubeKind x R sx) (k' : E.TubeKind x' R' sx') (hs : sx = sx')
    (hv : k.ang = k'.ang) : x = x' := by
  obtain ⟨J,j1,j2,j3,j4,_⟩ := k.join
  obtain ⟨J',i1,i2,i3,i4,_⟩ := k'.join
  have hA := E.T_at k.h k.T
  have hA' := E.T_at k'.h k'.T
  have hy := (E.Z.image_unique (am_gap D) hv k.ang_le J j2 J' i2).2 (by rw [j4,i4,hs]) j3 i3
  rw [j1,i1] at hy
  have hf : X.foot τ k'.σ (X.chart k'.σ k'.p) = X.foot τ k.σ (X.chart k.σ k.p) := by
    rw [← stp_ft D.C k.h.subset,← stp_ft D.C k'.h.subset,hy]
  have hn : ‖X.perp τ k.σ (X.chart k.σ k.p)‖ = ‖X.perp τ k'.σ (X.chart k'.σ k'.p)‖ := by
    rw [← stp_height D.C,← stp_height D.C,hy]
  have a1 := (D.cof k.σ k.h).ang_point k.hp hA.base hA.inQ hA.pos
  have a2 := (D.cof k'.σ k'.h).ang_point k'.hp hA'.base hA'.inQ hA'.pos
  have hb := D.c₀_cl k.T.2.1
  have hb' := D.c₀_cl k'.T.2.1
  have hsp := foot_mem_plane (X := X) k.h.subset (X.chart k.σ k.p)
  have f1 := D.isFoot k.h k.hp hb
  have f2 := D.isFoot k'.h k'.hp hb'
  have hv' : (D.cof k.σ k.h).v (X.foot τ k.σ (X.chart k.σ k.p),tdir τ k.σ (X.chart k.σ k.p)) =
      (D.cof k'.σ k'.h).v (X.foot τ k'.σ (X.chart k'.σ k'.p),tdir τ k'.σ (X.chart k'.σ k'.p)) := hv
  rw [a1,a2,hf] at hv'
  rw [hf] at f2
  have ht := (D.off₁ _ hb hsp).1
  have hct : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ (X.foot τ k.σ (X.chart k.σ k.p))) =
      X.foot τ k.σ (X.chart k.σ k.p) := chart_axPt hsp
  have n1 : k.p ≠ X.axPt τ (X.foot τ k.σ (X.chart k.σ k.p)) := fun e =>
    hA.pos ((congrArg (fun z => X.perp τ k.σ (X.chart k.σ z)) e).trans (perp_axis ht))
  have n2 : k'.p ≠ X.axPt τ (X.foot τ k.σ (X.chart k.σ k.p)) := fun e =>
    hA'.pos ((congrArg (fun z => X.perp τ k'.σ (X.chart k'.σ z)) e).trans (perp_axis ht))
  obtain ⟨c,hc,he⟩ := P.angle_injective k.σ k'.σ k.h k'.h _ k.p k'.p f1 f2 n1 n2
    (by rw [hct]; exact D.base₁ hb) (by rw [hct]; exact hv')
  have hpp : k'.p = k.p := ray_eq k.h.subset k'.h.subset ht k.hp k'.hp hc he hn hA.pos
  have e : k'.w₀ • k.p+∑ l, k'.w l • E.pnt (E.ixs l) = x' := by rw [← hpp]; exact k'.src'
  have hx' : x' ∈ simplex k.σ.val := by
    rw [← e]
    exact X.sum_mem k.σ k'.pos.le k'.nonneg k'.total k.hp fun l => simplex_mono k.h.subset (ixs_face l)
  have hst : stp D.C k.σ (X.chart k.σ x) = stp D.C k.σ (X.chart k.σ x') := by
    have h1 : stp D.C k.σ (X.chart k.σ x') = stp D.C k'.σ (X.chart k'.σ x') := by
      unfold stp
      rw [foot_common k.h.subset k'.h.subset hx' k'.hx,perp_norm_common k.h.subset k'.h.subset hx' k'.hx]
    rw [h1,← k'.hsx,← k.hsx,hs]
  have ht1 := k.str.2
  have ht2 := (stp_comb D.C k.h.subset k'.pos k'.total hA.pos (a := fun l => E.pnt (E.ixs l))
    fun l _ => ixs_face l).2
  rw [← X.chart_sum k.σ k'.total k.p (fun l => E.pnt (E.ixs l)),e] at ht2
  refine X.faithful k.σ k.hx hx' ?_
  calc X.chart k.σ x = lft D.C k.σ (tdir τ k.σ (X.chart k.σ x)) (stp D.C k.σ (X.chart k.σ x)) :=
        (lft_stp D.C k.h.subset ht1.2).symm
    _ = lft D.C k.σ (tdir τ k.σ (X.chart k.σ x')) (stp D.C k.σ (X.chart k.σ x')) := by
        rw [ht1.1,ht2.1,hst]
    _ = X.chart k.σ x' := lft_stp D.C k.h.subset ht2.2

theorem TubeKind.valAt (k : E.TubeKind x R sx) : E.Z.ValAt k.ang sx R := by
  intro J hJ
  obtain ⟨J₀,_,j2,_,j4,j5⟩ := k.join
  have := (E.Z.image_unique (am_gap D) rfl k.ang_le J hJ J₀ j2).1
  rwa [j4,j5] at this

/-- The fold gives a value on the axis for every angle. -/
theorem AxKind.valAt (k : E.AxKind x R sx) (v : PL.𝔼 (N-τ.val.card)) : E.Z.ValAt v sx R := by
  classical
  intro J _
  obtain ⟨I,hI,hh⟩ := E.fold_strip k.hx
  obtain ⟨b,b0,b1,bI,bz⟩ := hull_weights E.Z.S.pts I hh
  have hr : ∀ i j, 0 < b i → 0 < b j → ‖E.Z.S.pts i-E.Z.S.pts j‖ = ‖E.Z.S.vals i-E.Z.S.vals j‖ :=
    fun i j hi hj => (hI i (bI i hi) j (bI j hj)).symm
  have h1 := J.marks_dist E.pts_short id b0 b1 hr
  have hne : Nonempty (P.state.faceMarks τ ⊕ E.Z.S.V) := by
    by_contra hn
    haveI : IsEmpty (P.state.faceMarks τ ⊕ E.Z.S.V) := not_nonempty_iff.mp hn
    rw [Finset.univ_eq_empty,Finset.sum_empty] at b1
    exact zero_ne_one b1
  have h2 := defect_point (p := E.Z.S.pts) (q := E.Z.S.vals) b1 b0 hr (z := sx) (v := R) fun i _ => by
    have h3 := E.Z.S.lipP.dist_le_mul (E.Z.S.pts i) sx
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,E.Z.S.P_vals] at h3
    have h4 : R = E.Z.S.P sx := by rw [k.val,k.hsx]; rfl
    rw [h4]; exact h3
  have hz : ∑ l, b l • E.Z.S.pts l = sx := by rw [bz,k.hsx]; rfl
  rw [hz,sub_self,norm_zero] at h2
  have h5 : ∑ l, b l • E.Z.S.vals l = R := sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  change ‖J.image-∑ j, b j • E.Z.S.vals j‖ ≤ ‖J.point-∑ j, b j • E.Z.S.pts j‖ at h1
  rwa [hz,h5] at h1

/-- The two kinds of points near the face. -/
abbrev Kd (E : D.Step) (x : PL.𝔼 X.m) (R : PL.𝔼 N) (sx : PL.𝔼 τ.val.card) := E.TubeKind x R sx ⊕ E.AxKind x R sx

/-- The height of the exterior point. -/
def hgt : E.Kd x R sx → ℝ := Sum.elim (fun k => ‖X.perp τ k.σ (X.chart k.σ k.p)‖) fun _ => 0

theorem hgt_nonneg (k : E.Kd x R sx) : 0 ≤ hgt k := by
  rcases k with k | k
  · exact norm_nonneg _
  · exact le_rfl

theorem Kd.rep (hcf : ∃ σ : X.K.faces, τ.val ⊂ σ.val) {Cx : ℝ} (hCx : ∀ σ : X.K.faces, ∀ x ∈ simplex σ.val,
    ∀ y ∈ simplex σ.val, ‖x-y‖ ≤ Cx*‖X.chart σ x-X.chart σ y‖) (k : E.Kd x R sx) :
    ∃ r : E.Rep Cx x R sx, ⟪D.C.ν,r.W⟫ = hgt k := by
  rcases k with k | k
  · exact k.rep hCx
  · exact k.rep hcf Cx

end Step

set_option maxHeartbeats 1000000 in
/-- **Uniqueness near a point of the face.** -/
theorem exists_radius (κm : ℝ) {s₀ : PL.𝔼 n} (hs : s₀ ∈ P.state.extAdm τ) (hb : s₀ ∈ closure D.B₁)
    (hsp : s₀ ∈ X.axPlane τ) : ∃ ρ > 0, ∀ E : D.Step, E.δ ≤ ρ → E.κb ≤ κm →
      ∀ (x x' : PL.𝔼 X.m) (R : PL.𝔼 N) (sx sx' : PL.𝔼 τ.val.card), E.Kd x R sx → E.Kd x' R sx' →
        Nonempty (Grp D.S (D.ax s₀) ρ sx) → Nonempty (Grp D.S (D.ax s₀) ρ sx') → x = x' := by
  have hp0 : ∀ i j, 0 ≤ D.β i (D.S.p j) := fun i j => by
    rw [D.p_ax]; exact D.β_mark i _ (P.state.faceMarks_mem τ j)
  have hA : D.ax s₀ ∈ D.S.A := by
    rw [D.hA]; exact ⟨D.ax_height s₀,by rw [D.ax_ft hsp]; exact hs⟩
  have hβ0 : ∀ i, 0 < D.β i (D.ax s₀) := fun i =>
    D.m₀_pos.trans_le (D.β_low i _ (by rw [D.ax_ft hsp]; exact hb))
  have hg := Step.am_gap D
  obtain ⟨ρ₁,hρ₁,H₁⟩ := D.f.unique_near D.k D.fr D.am0 D.am1 hg D.lam_pos D.lam_le D.T_pos.le D.T_small
    D.β hp0 D.β_face hA hβ0 κm
  obtain ⟨ρ₂,hρ₂,H₂⟩ := D.f.unique_axis D.k D.fr D.am0 D.am1 hg D.lam_pos D.lam_le D.T_pos.le D.T_small
    D.β hp0 D.β_face hA hβ0 κm
  refine ⟨min ρ₁ ρ₂,lt_min hρ₁ hρ₂,fun E hδ hκ x x' R sx sx' k k' => ?_⟩
  rintro ⟨g⟩ ⟨g'⟩
  have hc : E.Z.Covers D.β E.κb := fun v hv x h0 hb => by
    rw [D.hν] at h0
    refine E.cover v hv x h0 fun i => ?_
    rw [← D.hν]; exact hb i
  have hU := H₂ _ _ _ _ _ E.Z (hδ.trans (min_le_right _ _)) E.r₁_pos E.κb E.κb0 hκ hc sx sx'
    ⟨g.mono (min_le_right _ _)⟩ ⟨g'.mono (min_le_right _ _)⟩
  have hzero (v : PL.𝔼 (N-τ.val.card)) (hv : ‖v‖ ≤ amp P.gap) (h0 : 0 ≤ ⟪D.S.ν,sx⟫) (h0' : 0 ≤ ⟪D.S.ν,sx'⟫)
      (h1 : E.Z.ValAt v sx R) (h2 : E.Z.ValAt v sx' R) : sx = sx' := by
    have h3 := hU h0 h0' v hv R R h1 h2
    rw [sub_self,norm_zero] at h3
    have h4 : ‖sx'-sx‖ ≤ 0 := by linarith
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h4)).symm
  rcases k with k | k <;> rcases k' with k' | k'
  · obtain ⟨J,_,j2,_,j4,j5⟩ := k.join
    obtain ⟨J',_,i2,_,i4,i5⟩ := k'.join
    obtain ⟨c,hc0,h⟩ := H₁ _ _ _ _ _ E.Z (hδ.trans (min_le_left _ _)) E.r₁_pos E.κb E.κb0 hκ hc sx sx'
      ⟨g.mono (min_le_left _ _)⟩ ⟨g'.mono (min_le_left _ _)⟩ k.height_pos k'.height_pos k.ang k'.ang
      k.ang_le k'.ang_le J j2 j4 J' i2 i4
    rw [j5,i5,sub_self,norm_zero] at h
    have a1 := norm_nonneg (sx'-sx)
    have a2 := mul_nonneg hc0.le (norm_nonneg (k'.ang-k.ang))
    have b1 : ‖sx'-sx‖ ≤ 0 := by linarith
    have b2 : c*‖k'.ang-k.ang‖ ≤ 0 := by linarith
    have b3 := nonpos_of_mul_nonpos_right b2 hc0
    exact k.eq_of k' (sub_eq_zero.mp (norm_le_zero_iff.mp b1)).symm (sub_eq_zero.mp (norm_le_zero_iff.mp b3)).symm
  · have h := hzero k.ang k.ang_le k.height_pos.le k'.height_zero.ge k.valAt (k'.valAt _)
    have h1 := k.height_pos
    rw [h,k'.height_zero] at h1
    exact absurd h1 (lt_irrefl _)
  · have h := hzero k'.ang k'.ang_le k.height_zero.ge k'.height_pos.le (k.valAt _) k'.valAt
    have h1 := k'.height_pos
    rw [← h,k.height_zero] at h1
    exact absurd h1 (lt_irrefl _)
  · have h := hzero 0 (by rw [norm_zero]; exact D.am0) k.height_zero.ge k'.height_zero.ge (k.valAt _) (k'.valAt _)
    rw [k.hsx,k'.hsx] at h
    have h1 := congrArg (D.C.ft (org X τ)) h
    rw [D.ax_ft (chart_mem_plane k.hx),D.ax_ft (chart_mem_plane k'.hx)] at h1
    exact X.faithful τ k.hx k'.hx h1

end Tube
end PL

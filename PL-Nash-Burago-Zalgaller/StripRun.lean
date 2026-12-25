module

public import FlatContactSequence
public import ShortExtension

@[expose] public section

/-! The piecewise isometric approximation of the strip map (§8). Its slopes
stay away from every contact isometry on the span of the active marks, with
constants which do not depend on the accuracy, and the number of its affine
formulas along exact chords from one point is bounded by the dimensions. -/

noncomputable section
open Matrix Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace PL

/-- A finite isometric approximation of `F` on `D`, short on the whole space. -/
structure StripRun {d N : ℕ} (F : PL.𝔼 d → PL.𝔼 N) (D : Set (PL.𝔼 d)) (s : ℕ) (e : ℝ) where
  U : PL.𝔼 d → PL.𝔼 N
  num : ℕ
  Q : Fin num → Set (PL.𝔼 d)
  B : Fin num → (PL.𝔼 d →ᵃ[ℝ] PL.𝔼 N)
  closed : ∀ a, IsClosed (Q a)
  convex : ∀ a, Convex ℝ (Q a)
  isom : ∀ a, Isometry (B a)
  formula : ∀ a, ∀ x ∈ Q a, x ∈ D → U x = B a x
  cover : D ⊆ ⋃ a,Q a
  lip : LipschitzWith 1 U
  close : ∀ x ∈ D, ‖U x-F x‖ ≤ e
  forms : ∀ x ∈ D, ∃ ℬ : Finset (PL.𝔼 d →ᵃ[ℝ] PL.𝔼 N), ℬ.card ≤ s ∧ (∀ f ∈ ℬ, Isometry f) ∧
    ∀ y ∈ D, segment ℝ x y ⊆ D → (∀ z ∈ segment ℝ x y, dist (U x) (U z) = dist x z) →
      ∀ᶠ z in 𝓝 y, ∃ f ∈ ℬ, U z = f z

private theorem matrix_apply_near {a b : ℕ} {T : Type*} [TopologicalSpace T]
    {L : T → Matrix (Fin a) (Fin b) ℝ} {t : T} (h : ContinuousAt L t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 t, ∀ u : PL.𝔼 b, ‖(L x).toEuclideanLin u-(L t).toEuclideanLin u‖ ≤ ε*‖u‖ := by
  let Φ : Matrix (Fin a) (Fin b) ℝ →ₗ[ℝ] (PL.𝔼 b →L[ℝ] PL.𝔼 a) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := PL.𝔼 b) (F' := PL.𝔼 a)).toLinearMap ∘ₗ
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin a) (n := Fin b)).toLinearMap
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  have h1 : ContinuousAt (fun x => Φ (L x)) t := ContinuousAt.comp (g := Φ) hΦ.continuousAt h
  filter_upwards [h1.eventually (ball_mem_nhds _ hε)] with x hx u
  have h2 := (Φ (L x)-Φ (L t)).le_opNorm u
  have hx' : ‖Φ (L x)-Φ (L t)‖ < ε := (dist_eq_norm (Φ (L x)) (Φ (L t))).symm.trans_lt hx
  exact h2.trans (mul_le_mul_of_nonneg_right hx'.le (norm_nonneg _))

/-- The adjoint of an isometric inclusion is a contraction. -/
private theorem adjoint_le {j N : ℕ} (V : Matrix (Fin N) (Fin j) ℝ) (hV : Vᵀ*V=1) (w : PL.𝔼 N) :
    ‖Vᵀ.toEuclideanLin w‖ ≤ ‖w‖ := by
  have ha : Vᵀ.toEuclideanLin = V.toEuclideanLin.adjoint := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint V
  set a := Vᵀ.toEuclideanLin w with hadef
  have h1 : ‖a‖^2 = ⟪w,V.toEuclideanLin a⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hadef,ha]
    rw [LinearMap.adjoint_inner_left,← ha]
  have h2 : ‖V.toEuclideanLin a‖ = ‖a‖ := (matrix_isometricLinear V hV).norm_map a
  have h3 := real_inner_le_norm w (V.toEuclideanLin a)
  rw [h2,← h1] at h3
  by_contra hlt
  push_neg at hlt
  nlinarith [norm_nonneg w,norm_nonneg a]

/-- The denominator bound as a bound for the difference of two slopes. -/
private theorem slope_diff_lower {n N j : ℕ} (P : PolarData n N) (R : ConstraintData P j)
    (A : Matrix (Fin N) (Fin n) ℝ) (C h : ℝ) (hC : 0 < C) (hh : 0 < h)
    (hT : ∀ x : PL.𝔼 n, h*‖x‖ ≤ ‖P.T.toEuclideanLin x‖)
    (hD : IsUnit (1-R.Vᵀ*A*R.L))
    (h6D : ∀ v, dotProduct ((R.H*(1-R.Vᵀ*A*R.L)⁻¹*R.H).mulVec v)
      ((R.H*(1-R.Vᵀ*A*R.L)⁻¹*R.H).mulVec v) ≤ C^2*dotProduct v v) (u : PL.𝔼 j) :
    h^2/C*‖u‖ ≤ ‖R.V.toEuclideanLin u-A.toEuclideanLin (R.L.toEuclideanLin u)‖ := by
  have h1 := flat_denominator_lower P R A C h hC.le hh hT hD h6D u
  have h2 : (1-R.Vᵀ*A*R.L).toEuclideanLin u =
      R.Vᵀ.toEuclideanLin (R.V.toEuclideanLin u-A.toEuclideanLin (R.L.toEuclideanLin u)) := by
    have h3 : 1-R.Vᵀ*A*R.L = R.Vᵀ*(R.V-A*R.L) := by
      rw [Matrix.mul_sub,R.hV,Matrix.mul_assoc]
    rw [h3,Matrix.toLpLin_mul_same,LinearMap.comp_apply,map_sub,LinearMap.sub_apply,
      Matrix.toLpLin_mul_same,LinearMap.comp_apply]
  rw [h2] at h1
  have h4 := h1.trans (mul_le_mul_of_nonneg_left (adjoint_le R.V R.hV _) hC.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  linarith

/-- Uniform constants at one contact point of the flat setup. -/
private theorem setup_lower {k N : ℕ} {ι : Type} [Fintype ι] {X : FlatContactData k N ι} {θ : ℝ}
    (S : X.Setup θ) {C : ℝ} (hC : 0 < C) (t : PL.𝔼 k) (ht : t ∈ X.A) :
    ∃ κ > 0, ∃ ρ > 0, ∀ x ∈ ball t ρ, x ∈ S.O → ∀ A : Matrix (Fin N) (Fin k) ℝ,
      (∀ v : PL.𝔼 k, ‖A.toEuclideanLin v‖ = ‖v‖) →
      (∀ α : X.Index, x ∈ S.dom α → IsUnit (1-(S.constr α x).Vᵀ*A*(S.constr α x).L) ∧
        ∀ v, dotProduct
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*A*(S.constr α x).L)⁻¹*(S.constr α x).H).mulVec v)
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*A*(S.constr α x).L)⁻¹*(S.constr α x).H).mulVec v)
          ≤ C^2*dotProduct v v) →
      ∀ V : PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N,
        (∀ i, ‖X.F t-X.q i‖ = ‖t-X.p i‖ → V (X.p i-t) = X.q i-X.F t) →
        ∀ z ∈ Submodule.span ℝ {v | ∃ i, ‖X.F t-X.q i‖ = ‖t-X.p i‖ ∧ v = X.p i-t},
          κ*‖z‖ ≤ ‖A.toEuclideanLin z-V z‖ := by
  classical
  let I : Finset ι := Finset.univ.filter fun i => ‖X.F t-X.q i‖ = ‖t-X.p i‖
  have hI (i : ι) : i ∈ I ↔ ‖X.F t-X.q i‖ = ‖t-X.p i‖ := by simp [I]
  rcases I.eq_empty_or_nonempty with hE | hne
  · refine ⟨1,one_pos,1,one_pos,fun x _ _ A _ _ V _ z hz => ?_⟩
    have h1 : {v | ∃ i, ‖X.F t-X.q i‖ = ‖t-X.p i‖ ∧ v = X.p i-t} = (∅ : Set (PL.𝔼 k)) := by
      ext v
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      rintro ⟨i,hi,_⟩
      have := (hI i).mpr hi
      rw [hE] at this
      exact Finset.notMem_empty i this
    rw [h1,Submodule.span_empty,Submodule.mem_bot] at hz
    simp [hz]
  let α : X.Index := ⟨I,hne,⟨t,ht,fun i hi => (hI i).mp hi⟩⟩
  have hloc : t ∈ X.locus α.val := ⟨ht,fun i hi => (hI i).mp hi⟩
  have hout := S.outside α t hloc
  have hFc : ContinuousAt X.F t :=
    X.F_continuousOn.continuousAt (X.isOpen.mem_nhds (S.sub' (S.sub ht)))
  set κ₀ := S.h^2/C with hκ₀
  have hκ : 0 < κ₀ := div_pos (pow_pos S.h_pos 2) hC
  have h1 := matrix_apply_near ((S.frame α).L_continuousAt t hout) (by positivity : 0 < κ₀/4)
  have hVc : ContinuousAt (fun x => (S.frame α).V (X.F x)) t :=
    ContinuousAt.comp (g := (S.frame α).V)
      ((S.frame α).V_continuousAt _ ((S.frame α).target_not_mem t (X.F t) hout hloc.2)) hFc
  have h2 := matrix_apply_near hVc (by positivity : 0 < κ₀/4)
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (h1.and (h2.and (S.near α t hloc)))
  refine ⟨κ₀/2,by positivity,ρ,hρ,fun x hx hxO A hA hc V hV z hz => ?_⟩
  obtain ⟨hL,hW,hdom⟩ := hball x hx
  obtain ⟨v,hv,hv',hspan,hrange⟩ := (S.frame α).coords t (X.F t) hout hloc.2
  have hz' : z ∈ LinearMap.range ((S.frame α).L t).toEuclideanLin := by
    rw [hrange]
    refine Submodule.span_mono ?_ hz
    rintro w ⟨i,hi,rfl⟩
    exact ⟨i,(hI i).mpr hi,rfl⟩
  obtain ⟨u,rfl⟩ := hz'
  have hVL : V.toLinearMap ∘ₗ ((S.frame α).L t).toEuclideanLin =
      ((S.frame α).V (X.F t)).toEuclideanLin := by
    refine LinearMap.ext_on_range hspan fun i => ?_
    rw [LinearMap.comp_apply,hv,hv']
    exact hV _ ((hI _).mp i.property)
  have hVu : V (((S.frame α).L t).toEuclideanLin u) = ((S.frame α).V (X.F t)).toEuclideanLin u :=
    congrArg (fun l => l u) hVL
  have hu : ‖((S.frame α).L t).toEuclideanLin u‖ = ‖u‖ :=
    (matrix_isometricLinear _ ((S.frame α).L_gram t hout)).norm_map u
  obtain ⟨hD,h6D⟩ := hc α hdom
  have h3 := slope_diff_lower (S.P x) (S.constr α x) A C S.h hC S.h_pos (S.T_lower x hxO) hD h6D u
  rw [(S.constr_eq α x hdom).1,(S.constr_eq α x hdom).2.1,← hκ₀] at h3
  rw [hVu,hu]
  have h4 := hL u
  have h5 := hW u
  have h6 : ((S.frame α).V (X.F x)).toEuclideanLin u-
      A.toEuclideanLin (((S.frame α).L x).toEuclideanLin u) =
      (((S.frame α).V (X.F x)).toEuclideanLin u-((S.frame α).V (X.F t)).toEuclideanLin u)-
      A.toEuclideanLin (((S.frame α).L x).toEuclideanLin u-((S.frame α).L t).toEuclideanLin u)-
      (A.toEuclideanLin (((S.frame α).L t).toEuclideanLin u)-
        ((S.frame α).V (X.F t)).toEuclideanLin u) := by
    rw [map_sub]; abel
  rw [h6] at h3
  have h7 := norm_sub_le ((((S.frame α).V (X.F x)).toEuclideanLin u-
    ((S.frame α).V (X.F t)).toEuclideanLin u)-
      A.toEuclideanLin (((S.frame α).L x).toEuclideanLin u-((S.frame α).L t).toEuclideanLin u))
    (A.toEuclideanLin (((S.frame α).L t).toEuclideanLin u)-
        ((S.frame α).V (X.F t)).toEuclideanLin u)
  have h8 := norm_sub_le (((S.frame α).V (X.F x)).toEuclideanLin u-
    ((S.frame α).V (X.F t)).toEuclideanLin u)
    (A.toEuclideanLin (((S.frame α).L x).toEuclideanLin u-((S.frame α).L t).toEuclideanLin u))
  rw [hA] at h8
  linarith

/-- Near `t₀` every exact list of marks extends the piece to an affine map
close to one fixed isometry. -/
def StripRun.ControlledNear {d N : ℕ} {F : PL.𝔼 d → PL.𝔼 N} {D : Set (PL.𝔼 d)} {s : ℕ} {e : ℝ}
    (u : StripRun F D s e) {ι : Type} (p : ι → PL.𝔼 d) (q : ι → PL.𝔼 N)
    (t₀ : PL.𝔼 d) (J₀ : PL.𝔼 d →ₗᵢ[ℝ] PL.𝔼 N) (ρ lam : ℝ) : Prop :=
  ∀ a, ∀ y ∈ u.Q a ∩ D, dist y t₀ < ρ → ∀ I : Finset ι,
    (∀ i ∈ I, ‖u.U y-q i‖ = ‖y-p i‖) →
    ∃ B : PL.𝔼 d →ᵃ[ℝ] PL.𝔼 N, (∀ x, ‖B.linear x-J₀ x‖ ≤ lam*‖x‖) ∧
      (∀ i ∈ I, B (p i)=q i) ∧
      ∀ z ∈ u.Q a ∩ D, (∀ i ∈ I, ‖u.U z-q i‖ = ‖z-p i‖) → B z = u.U z

/-- The same approximation in matrix form. -/
def StripRun.toFlat {d N : ℕ} {F : PL.𝔼 d → PL.𝔼 N} {D : Set (PL.𝔼 d)} {s : ℕ} {e : ℝ}
    (u : StripRun F D s e) : FlatRun F D e where
  U := u.U
  num := u.num
  Q := fun a => u.Q a ∩ D
  M := fun a r c => ((u.B a).linear (EuclideanSpace.single c 1)).ofLp r
  b := fun a => u.B a 0
  gram := fun a => (affine_matrix (u.B a) (u.isom a)).1
  formula := fun a x hx => (u.formula a x hx.1 hx.2).trans ((affine_matrix (u.B a) (u.isom a)).2 x)
  cover := fun x hx => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (u.cover hx)
    exact mem_iUnion.mpr ⟨i,hi,hx⟩
  short := u.lip.lipschitzOnWith
  close := u.close

private theorem linear_matrix {k N : ℕ} (B : PL.𝔼 k →ᵃ[ℝ] PL.𝔼 N) :
    (Matrix.of fun (r : Fin N) (c : Fin k) =>
      (B.linear (EuclideanSpace.single c 1)).ofLp r).toEuclideanLin = B.linear := by
  apply (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.ext
  intro c
  ext r
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rw [Matrix.toLpLin_apply]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]
private theorem AffineMap.norm_linear_of_isometry' {n N : ℕ} {B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N}
    (hB : Isometry B) (v : PL.𝔼 n) : ‖B.linear v‖ = ‖v‖ := by
  have h := hB.dist_eq v 0
  rw [dist_eq_norm,dist_eq_norm,sub_zero,← vsub_eq_sub (B v),← AffineMap.linear_apply_vsub] at h
  simpa using h

set_option maxHeartbeats 4000000 in
/-- Approximations of the strip map of every accuracy, with constants at each
admissible point which do not depend on the accuracy. -/
theorem exists_strip_run (d N m : ℕ) (hd : 0 < d) (hcodim : d < N) :
    ∃ s : ℕ, ∀ {lam : ℝ}, 0 < lam → ∃ θ : ℝ, 0 < θ ∧ ∀ {ι : Type} [Fintype ι] (X : FlatContactData d N ι),
      X.m = m → X.ζ < θ → X.η < θ →
      ∃ O : Set (PL.𝔼 d), IsOpen O ∧ X.A ⊆ O ∧ O ⊆ X.Ω ∧
      ∃ κ ρ : PL.𝔼 d → ℝ, (∀ t, 0 < κ t) ∧ (∀ t, 0 < ρ t) ∧
        ∀ D : Set (PL.𝔼 d), IsCompact D → D ⊆ O → ∀ e : ℕ → ℝ, (∀ j, 0 < e j) →
        Tendsto e atTop (𝓝 0) → ∃ u : ∀ j, StripRun X.F D s (e j),
          (∀ j, ∀ t ∈ X.A, ∀ V : PL.𝔼 d →ₗᵢ[ℝ] PL.𝔼 N,
            (∀ i, ‖X.F t-X.q i‖ = ‖t-X.p i‖ → V (X.p i-t) = X.q i-X.F t) →
            ∀ a, ((u j).Q a ∩ ball t (ρ t) ∩ D).Nonempty →
              ∀ z ∈ Submodule.span ℝ {v | ∃ i, ‖X.F t-X.q i‖ = ‖t-X.p i‖ ∧ v = X.p i-t},
                κ t*‖z‖ ≤ ‖((u j).B a).linear z-V z‖) ∧
          ∀ t ∈ X.A, ∃ J₀ : PL.𝔼 d →ₗᵢ[ℝ] PL.𝔼 N, (∀ v, ‖fderiv ℝ X.F t v-J₀ v‖ ≤ lam*‖v‖) ∧ ∃ ρ' > 0,
            ∀ᶠ j in atTop, (u j).ControlledNear X.p X.q t J₀ ρ' lam := by
  classical
  obtain ⟨sP,τ₀,γ₀,C,hτ,hγ,hC,hflat⟩ := lemma1_flat_with_export d N (2^m) hcodim
  refine ⟨sP,fun {lam} hlam => ?_⟩
  obtain ⟨θ,hθ,hθ1,hθτ,hθγ,hθs⟩ := flat_constants τ₀ γ₀ C lam hτ hγ hlam
  refine ⟨θ,hθ,?_⟩
  intro ι _ X hm hζ hη
  obtain ⟨S⟩ := X.exists_setup hcodim.le θ hθ hθ1 hζ hη
  refine ⟨S.O,S.isOpen,S.sub,S.sub',?_⟩
  have hconst (t : PL.𝔼 d) : ∃ κ > 0, ∃ ρ > 0, t ∈ X.A → ∀ x ∈ ball t ρ, x ∈ S.O →
      ∀ A : Matrix (Fin N) (Fin d) ℝ, (∀ v : PL.𝔼 d, ‖A.toEuclideanLin v‖ = ‖v‖) →
      (∀ α : X.Index, x ∈ S.dom α → IsUnit (1-(S.constr α x).Vᵀ*A*(S.constr α x).L) ∧
        ∀ v, dotProduct
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*A*(S.constr α x).L)⁻¹*(S.constr α x).H).mulVec v)
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*A*(S.constr α x).L)⁻¹*(S.constr α x).H).mulVec v)
          ≤ C^2*dotProduct v v) →
      ∀ V : PL.𝔼 d →ₗᵢ[ℝ] PL.𝔼 N,
        (∀ i, ‖X.F t-X.q i‖ = ‖t-X.p i‖ → V (X.p i-t) = X.q i-X.F t) →
        ∀ z ∈ Submodule.span ℝ {v | ∃ i, ‖X.F t-X.q i‖ = ‖t-X.p i‖ ∧ v = X.p i-t},
          κ*‖z‖ ≤ ‖A.toEuclideanLin z-V z‖ := by
    by_cases ht : t ∈ X.A
    · obtain ⟨κ,hκ,ρ,hρ,h⟩ := setup_lower S hC t ht
      exact ⟨κ,hκ,ρ,hρ,fun _ => h⟩
    · exact ⟨1,one_pos,1,one_pos,fun h => (ht h).elim⟩
  choose κ hκ ρ hρ hlow using hconst
  refine ⟨κ,ρ,hκ,hρ,?_⟩
  intro D hD hDO
  have hvecT (x : PL.𝔼 d) (v : Fin d → ℝ) :
      dotProduct ((S.P x).T.mulVec v) ((S.P x).T.mulVec v) ≤ (2*θ)^2*dotProduct v v := by
    have hv := pow_le_pow_left₀ (norm_nonneg _) (S.T_le x (WithLp.toLp 2 v)) 2
    rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hv
    simpa [dotProduct,pow_two] using hv
  let eqv := Fintype.equivFin X.Index
  obtain ⟨s,hs,hsO⟩ := hD.exists_cthickening_subset_open S.isOpen hDO
  let K := cthickening s D
  let D' := cthickening (s/2) D
  have hs2 : 0 < s/2 := by positivity
  have hK : IsCompact K := hD.cthickening
  have hD'K : D' ⊆ K := cthickening_mono (by linarith) D
  have hball (x) (hx : x ∈ D') : closedBall x (s/2) ⊆ K := by
    refine (closedBall_subset_cthickening hx (s/2)).trans ?_
    refine (cthickening_cthickening_subset hs2.le hs2.le D).trans (cthickening_mono (by linarith) D)
  have hDD' : D ⊆ D' := self_subset_cthickening _
  have hnhds (x) (hx : x ∈ D) : D' ∈ 𝓝 x :=
    mem_of_superset (closedBall_mem_nhds x hs2) (closedBall_subset_cthickening hx (s/2))
  have hrun (e : ℝ) (he : 0 < e) : ∃ u : StripRun X.F D sP e, ∀ a, ∀ x ∈ u.Q a ∩ D,
      (∀ v : Fin d → ℝ,
        Real.sqrt (dotProduct (((u.toFlat.M a-(S.P x).J)*(S.P x).T⁻¹).mulVec v)
          (((u.toFlat.M a-(S.P x).J)*(S.P x).T⁻¹).mulVec v)) +
        Real.sqrt (dotProduct (((S.P x).T⁻¹*(1-(S.P x).Jᵀ*u.toFlat.M a)*(S.P x).T⁻¹).mulVec v)
          (((S.P x).T⁻¹*(1-(S.P x).Jᵀ*u.toFlat.M a)*(S.P x).T⁻¹).mulVec v)) ≤
          C*Real.sqrt (dotProduct v v)) ∧
      ∀ α : X.Index, x ∈ S.dom α →
        IsUnit (1-(S.constr α x).Vᵀ*u.toFlat.M a*(S.constr α x).L) ∧
        ∀ v, dotProduct
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*u.toFlat.M a*(S.constr α x).L)⁻¹*
            (S.constr α x).H).mulVec v)
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*u.toFlat.M a*(S.constr α x).L)⁻¹*
            (S.constr α x).H).mulVec v)
          ≤ C^2*dotProduct v v := by
    let ε := min e ((1-X.c)*(s/2)/2)
    have hε : 0 < ε := lt_min he (half_pos (mul_pos (sub_pos.mpr X.c_lt) hs2))
    obtain ⟨U₀,pieces,aff,hexp,hUc,hcov,hpiece,hclose,hslope⟩ :=
      hflat K S.O hK S.isOpen hsO X.F (X.smooth.mono S.sub') S.P
        (fun x hx v => by
          rw [S.derivative x hx]
          change ((S.P x).J.mulVec ((S.P x).S.mulVec v)) = _
          rw [Matrix.mulVec_mulVec])
        (fun x _ v => (hvecT x v).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hθτ 2)
          (by unfold dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))
        (Fintype.card X.Index) (fun a => (S.frame (eqv.symm a)).rank) (fun a => S.dom (eqv.symm a))
        (fun a x => S.constr (eqv.symm a) x)
        (fun a => S.closed _)
        (fun a => ⟨(S.continuous _).1.congr fun x hx => (S.constr_eq _ x hx).1,
          (S.continuous _).2.congr fun x hx => (S.constr_eq _ x hx).2.1⟩)
        (fun a => S.rank_le _)
        (fun x hx => by
          have h := S.overlap x hx
          rw [hm] at h
          have hi : {a : Fin (Fintype.card X.Index) | x ∈ S.dom (eqv.symm a)} =
              eqv '' {a | x ∈ S.dom a} := by
            ext a
            constructor
            · intro ha; exact ⟨eqv.symm a,ha,by simp⟩
            · rintro ⟨b,hb,rfl⟩; simpa using hb
          rw [hi,ncard_image_of_injective _ eqv.injective]
          exact h)
        (fun a x hx => (S.constr_eq _ x hx).2.2.trans hθγ) hε
    let E := Fintype.equivFin pieces
    let Q (i : Fin (Fintype.card pieces)) : Set (PL.𝔼 d) := (E.symm i).val
    have hq (i) : Q i ∈ pieces := (E.symm i).property
    have hcovQ : K ⊆ ⋃ i,Q i := by
      intro x hx
      obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨E ⟨q,hq⟩,by simpa [Q] using hxq⟩
    have hshort : LipschitzOnWith 1 U₀ D' :=
      short_on_reserve_of_local_rigid D' K (s/2) X.c ε hs2 X.c_lt
        (by have := min_le_right e ((1-X.c)*(s/2)/2); dsimp only [ε]; linarith) hball U₀ X.F
        (fun x hx y hy => X.short x (S.sub' (hsO (hD'K hx))) y (S.sub' (hsO (hD'K hy))))
        (fun x hx => (hclose x (hD'K hx)).le) hUc Q (fun i => (hpiece _ (hq i)).1) hcovQ
        (fun i x hx y hy => by
          obtain ⟨_,_,hi,he⟩ := hpiece _ (hq i)
          rw [he x hx.1,he y hy.1,← dist_eq_norm,← dist_eq_norm,hi.dist_eq])
    obtain ⟨U,hU,hUe⟩ := extend_short_on_subset hd hcodim.le D' U₀ hshort
    let u : StripRun X.F D sP e :=
      { U := U
        num := _
        Q := Q
        B := fun i => aff (Q i)
        closed := fun i => (hpiece _ (hq i)).1
        convex := fun i => (hpiece _ (hq i)).2.1
        isom := fun i => (hpiece _ (hq i)).2.2.1
        formula := fun i x hx hxD => (hUe (hDD' hxD)).trans ((hpiece _ (hq i)).2.2.2 x hx)
        cover := fun x hx => hcovQ (hD'K (hDD' hx))
        lip := hU
        close := fun x hx => by
          rw [← dist_eq_norm,hUe (hDD' hx)]
          exact (hclose x (hD'K (hDD' hx))).le.trans (min_le_left _ _)
        forms := fun x hx => by
          obtain ⟨ℬ,h1,h2,h3⟩ := hexp x (hD'K (hDD' hx))
          refine ⟨ℬ,h1,h2,fun y hy hxy hd => ?_⟩
          have h4 := h3 y (hD'K (hDD' hy)) (hxy.trans (hDD'.trans hD'K)) (fun z hz => by
            rw [← hUe (hDD' hx),← hUe (hDD' (hxy hz))]
            exact hd z hz)
          filter_upwards [h4,hnhds y hy] with z hz hz'
          obtain ⟨f,hf,he⟩ := hz
          exact ⟨f,hf,(hUe hz').trans he⟩ }
    refine ⟨u,?_⟩
    intro i x hx
    obtain ⟨h1,h2⟩ := hslope _ (hq i) x ⟨hx.1,hD'K (hDD' hx.2)⟩
    refine ⟨h1,fun α hα => ?_⟩
    have hh := h2 (eqv α) (by simpa using hα)
    let Mi : Matrix (Fin N) (Fin d) ℝ :=
      fun r c => ((aff (Q i)).linear (EuclideanSpace.single c 1)).ofLp r
    have hcast : ∀ β : X.Index, β = α →
        (let D := 1-(S.constr β x).Vᵀ*Mi*(S.constr β x).L
        IsUnit D ∧ ∀ v, dotProduct (((S.constr β x).H*D⁻¹*(S.constr β x).H).mulVec v)
          (((S.constr β x).H*D⁻¹*(S.constr β x).H).mulVec v) ≤ C^2*dotProduct v v) →
        (let D := 1-(S.constr α x).Vᵀ*Mi*(S.constr α x).L
        IsUnit D ∧ ∀ v, dotProduct (((S.constr α x).H*D⁻¹*(S.constr α x).H).mulVec v)
          (((S.constr α x).H*D⁻¹*(S.constr α x).H).mulVec v) ≤ C^2*dotProduct v v) := by
      rintro β rfl h
      exact h
    exact hcast _ (eqv.symm_apply_apply α) hh
  intro e he helim
  choose u hu using fun j => hrun (e j) (he j)
  refine ⟨u,?_,?_⟩
  · rintro j t ht V hV i ⟨x,⟨hxQ,hxb⟩,hxD⟩ z hz
    have hMi : ((u j).toFlat.M i).toEuclideanLin = ((u j).B i).linear := linear_matrix _
    have hres := hlow t ht x hxb (hDO hxD) ((u j).toFlat.M i)
      (fun v => by rw [hMi]; exact AffineMap.norm_linear_of_isometry' ((u j).isom i) v)
      (hu j i x ⟨hxQ,hxD⟩).2 V hV z hz
    rw [hMi] at hres
    exact hres
  · intro t ht
    obtain ⟨J₀,hJ₀,ρ',hρ',h⟩ := S.controlled hθ hθ1 hC hθs hDO helim (fun j => (u j).toFlat)
      (fun j a x hx => hu j a x ⟨hx.1.1,hx.2⟩) t ht
    refine ⟨J₀,hJ₀,ρ',hρ',h.mono fun j hj a y hy hd I hI => ?_⟩
    exact hj a y ⟨hy,hy.2⟩ hd I hI

end PL

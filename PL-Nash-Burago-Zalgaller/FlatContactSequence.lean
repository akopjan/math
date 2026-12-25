module

public import FlatContactSetup
public import ActiveListExtraction
public import ReserveShortControl

@[expose] public section

/-! Flat approximations with uniformly controlled joined extensions at
every limiting exact contact (the slope part of §13). -/

noncomputable section
open Matrix Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace PL

/-- A finite rigid approximation on one compact set, in intrinsic
coordinates. -/
structure FlatRun {k N : ℕ} (F : PL.𝔼 k → PL.𝔼 N) (D : Set (PL.𝔼 k)) (e : ℝ) where
  U : PL.𝔼 k → PL.𝔼 N
  num : ℕ
  Q : Fin num → Set (PL.𝔼 k)
  M : Fin num → Matrix (Fin N) (Fin k) ℝ
  b : Fin num → PL.𝔼 N
  gram : ∀ a, (M a)ᵀ*M a=1
  formula : ∀ a, ∀ x ∈ Q a, U x = (M a).toEuclideanLin x+b a
  cover : D ⊆ ⋃ a,Q a
  short : LipschitzOnWith 1 U D
  close : ∀ x ∈ D, ‖U x-F x‖ ≤ e

/-- The part of the conclusion used in the secant argument: near `y₀`
every exact contact list of the approximation extends its own piece to
an affine map close to one fixed isometry. -/
def FlatRun.ControlledNear {k N : ℕ} {F : PL.𝔼 k → PL.𝔼 N} {D : Set (PL.𝔼 k)} {e : ℝ}
    (u : FlatRun F D e) {ι : Type} (p : ι → PL.𝔼 k) (q : ι → PL.𝔼 N)
    (y₀ : PL.𝔼 k) (J₀ : PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N) (ρ : ℝ) : Prop :=
  ∀ a, ∀ y ∈ u.Q a ∩ D, dist y y₀ < ρ → ∀ I : Finset ι,
    (∀ i ∈ I, ‖u.U y-q i‖ = ‖y-p i‖) →
    ∃ B : PL.𝔼 k →ᵃ[ℝ] PL.𝔼 N, (∀ x, ‖B.linear x-J₀ x‖ ≤ 1/2*‖x‖) ∧
      (∀ i ∈ I, B (p i)=q i) ∧
      ∀ z ∈ u.Q a, (∀ i ∈ I, ‖u.U z-q i‖ = ‖z-p i‖) → B z = u.U z

/-- Slope control with a prescribed bound lam. -/
def FlatRun.ControlledBy {k N : ℕ} {F : PL.𝔼 k → PL.𝔼 N} {D : Set (PL.𝔼 k)} {e : ℝ}
    (u : FlatRun F D e) {ι : Type} (p : ι → PL.𝔼 k) (q : ι → PL.𝔼 N)
    (y₀ : PL.𝔼 k) (J₀ : PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N) (ρ lam : ℝ) : Prop :=
  ∀ a, ∀ y ∈ u.Q a ∩ D, dist y y₀ < ρ → ∀ I : Finset ι,
    (∀ i ∈ I, ‖u.U y-q i‖ = ‖y-p i‖) →
    ∃ B : PL.𝔼 k →ᵃ[ℝ] PL.𝔼 N, (∀ x, ‖B.linear x-J₀ x‖ ≤ lam*‖x‖) ∧
      (∀ i ∈ I, B (p i)=q i) ∧
      ∀ z ∈ u.Q a, (∀ i ∈ I, ‖u.U z-q i‖ = ‖z-p i‖) → B z = u.U z

theorem flat_constants (τ₀ γ₀ C lam : ℝ) (hτ : 0 < τ₀) (hγ : 0 < γ₀) (hlam : 0 < lam) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ 2*θ ≤ τ₀ ∧ 4*θ ≤ γ₀ ∧
      (C*(2*θ)+(C+4*θ)*C*(4*θ+C*(2*θ)))+3*θ < lam := by
  have h1 : ∀ᶠ θ : ℝ in 𝓝 0, (C*(2*θ)+(C+4*θ)*C*(4*θ+C*(2*θ)))+3*θ < lam := by
    have hc : Continuous fun θ : ℝ => (C*(2*θ)+(C+4*θ)*C*(4*θ+C*(2*θ)))+3*θ := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hlam)
  have h2 : ∀ᶠ θ : ℝ in 𝓝 0, θ < 1/4 := eventually_lt_nhds (by norm_num)
  have h3 : ∀ᶠ θ : ℝ in 𝓝 0, θ < τ₀/2 := eventually_lt_nhds (by positivity)
  have h4 : ∀ᶠ θ : ℝ in 𝓝 0, θ < γ₀/4 := eventually_lt_nhds (by positivity)
  have h := ((h1.and (h2.and (h3.and h4))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)
  obtain ⟨θ,⟨h1,h2,h3,h4⟩,h0⟩ := h.exists
  exact ⟨θ,h0,h2.le,by linarith,by linarith,h1⟩

theorem affine_matrix {k N : ℕ} (B : PL.𝔼 k →ᵃ[ℝ] PL.𝔼 N) (hB : Isometry B) :
    let M : Matrix (Fin N) (Fin k) ℝ :=
      fun r c => (B.linear (EuclideanSpace.single c 1)).ofLp r
    Mᵀ*M=1 ∧ ∀ x, B x = M.toEuclideanLin x+B 0 := by
  intro M
  have hM : M.toEuclideanLin = B.linear := by
    apply (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.ext
    intro c
    ext r
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    rw [Matrix.toLpLin_apply]
    simp [M,Matrix.mulVec,dotProduct,Pi.single_apply]
  have hn (x : PL.𝔼 k) : ‖B.linear x‖ = ‖x‖ := by
    have h := hB.dist_eq x 0
    rw [dist_eq_norm,dist_eq_norm,sub_zero,← vsub_eq_sub (B x),← AffineMap.linear_apply_vsub] at h
    simpa using h
  let l : PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N := ⟨B.linear,hn⟩
  constructor
  · ext i j
    have h := l.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_single_left,EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply,Matrix.one_apply]
    calc
      _ = (l (EuclideanSpace.single j 1)).ofLp ⬝ᵥ star (l (EuclideanSpace.single i 1)).ofLp := by
        simp only [dotProduct,star_trivial,Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by rw [h]; simp [Pi.single_apply,eq_comm]
  · intro x
    have h := B.map_vadd 0 x
    simp only [vadd_eq_add,add_zero] at h
    rw [h,hM]

/-- The isometric polar factor is close to the derivative. -/
theorem FlatContactData.Setup.polar_close {k N : ℕ} {ι : Type} [Fintype ι]
    {X : FlatContactData k N ι} {θ : ℝ} (S : X.Setup θ) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4)
    (x : PL.𝔼 k) (hx : x ∈ S.O) (v : PL.𝔼 k) :
    ‖(S.P x).J.toEuclideanLin v-fderiv ℝ X.F x v‖ ≤ θ*‖v‖ := by
  have hd := polar_longitudinal_difference (S.P x) (2*θ) (by positivity) (S.T_le x) v
  rw [S.derivative x hx,← map_sub]
  rw [show ‖(S.P x).J.toEuclideanLin (v-(S.P x).S.toEuclideanLin v)‖ = _ from
    (matrix_isometricLinear (S.P x).J (S.P x).hJ).norm_map _]
  calc
    _ ≤ 2*θ*(2*θ*‖v‖) := hd.trans (mul_le_mul_of_nonneg_left (S.T_le x v) (by positivity))
    _ = (4*θ)*(θ*‖v‖) := by ring
    _ ≤ 1*(θ*‖v‖) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := one_mul _

set_option maxHeartbeats 4000000 in
/-- Slope control of joined extensions for any approximations which satisfy the
conclusion of the flat lemma. -/
theorem FlatContactData.Setup.controlled {k N : ℕ} {ι : Type} [Fintype ι]
    {X : FlatContactData k N ι} {θ : ℝ} (S : X.Setup θ) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4) {C lam : ℝ}
    (hC : 0 < C) (hθs : (C*(2*θ)+(C+4*θ)*C*(4*θ+C*(2*θ)))+3*θ < lam) {D : Set (PL.𝔼 k)}
    (hDO : D ⊆ S.O) {e : ℕ → ℝ} (helim : Tendsto e atTop (𝓝 0)) (u : ∀ n, FlatRun X.F D (e n))
    (hu : ∀ n, ∀ a, ∀ x ∈ (u n).Q a ∩ D,
      (∀ v : Fin k → ℝ,
        Real.sqrt (dotProduct ((((u n).M a-(S.P x).J)*(S.P x).T⁻¹).mulVec v)
          ((((u n).M a-(S.P x).J)*(S.P x).T⁻¹).mulVec v)) +
        Real.sqrt (dotProduct (((S.P x).T⁻¹*(1-(S.P x).Jᵀ*(u n).M a)*(S.P x).T⁻¹).mulVec v)
          (((S.P x).T⁻¹*(1-(S.P x).Jᵀ*(u n).M a)*(S.P x).T⁻¹).mulVec v)) ≤
          C*Real.sqrt (dotProduct v v)) ∧
      ∀ α : X.Index, x ∈ S.dom α →
        IsUnit (1-(S.constr α x).Vᵀ*(u n).M a*(S.constr α x).L) ∧
        ∀ v, dotProduct
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*(u n).M a*(S.constr α x).L)⁻¹*
            (S.constr α x).H).mulVec v)
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*(u n).M a*(S.constr α x).L)⁻¹*
            (S.constr α x).H).mulVec v)
          ≤ C^2*dotProduct v v) :
    ∀ y₀ ∈ X.A, ∃ J₀ : PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N, (∀ v, ‖fderiv ℝ X.F y₀ v-J₀ v‖ ≤ lam*‖v‖) ∧ ∃ ρ > 0,
      ∀ᶠ n in atTop, (u n).ControlledBy X.p X.q y₀ J₀ ρ lam := by
  intro y₀ hy₀
  let J₀ := matrix_isometricLinear (S.P y₀).J (S.P y₀).hJ
  refine ⟨J₀,fun v => ?_,?_⟩
  · have h1 := S.polar_close hθ hθ1 y₀ (S.sub hy₀) v
    rw [norm_sub_rev] at h1
    change ‖fderiv ℝ X.F y₀ v-J₀ v‖ ≤ _ at h1
    have h2 : 0 ≤ (C*(2*θ)+(C+4*θ)*C*(4*θ+C*(2*θ))) := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  by_contra hno
  push_neg at hno
  have hsel (j : ℕ) : ∃ n ≥ j, ∃ a, ∃ y ∈ (u n).Q a ∩ D, dist y y₀ < 1/((j:ℝ)+1) ∧
      ∃ I : Finset ι, (∀ i ∈ I, ‖(u n).U y-X.q i‖ = ‖y-X.p i‖) ∧
      ¬ ∃ B : PL.𝔼 k →ᵃ[ℝ] PL.𝔼 N, (∀ x, ‖B.linear x-J₀ x‖ ≤ lam*‖x‖) ∧
        (∀ i ∈ I, B (X.p i)=X.q i) ∧
        ∀ z ∈ (u n).Q a, (∀ i ∈ I, ‖(u n).U z-X.q i‖ = ‖z-X.p i‖) → B z = (u n).U z := by
    have hf := hno (1/((j:ℝ)+1)) (by positivity)
    obtain ⟨n,hn,hh⟩ := (frequently_atTop.mp hf) j
    unfold FlatRun.ControlledBy at hh
    push_neg at hh
    obtain ⟨a,y,hy,hd,I,hI,hB⟩ := hh
    refine ⟨n,hn,a,y,hy,hd,I,hI,?_⟩
    rintro ⟨B,h1,h2,h3⟩
    obtain ⟨z,hz,hzc,hne⟩ := hB B h1 h2
    exact hne (h3 z hz hzc)
  choose n hn a y hyQ hyd I hI hbad using hsel
  obtain ⟨I₀,φ,hφ,hφI⟩ := finite_const_subseq I
  have hφ' := hφ.tendsto_atTop
  have hylim : Tendsto (y ∘ φ) atTop (𝓝 y₀) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun j => (hyd (φ j)).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ'
  have hy₀O := S.sub hy₀
  have hFc : ContinuousAt X.F y₀ := X.F_continuousOn.continuousAt (X.isOpen.mem_nhds (S.sub' hy₀O))
  have hUF : Tendsto (fun j => (u (n (φ j))).U (y (φ j))-X.F (y (φ j))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => (u (n (φ j))).close _ (hyQ _).2)
    exact helim.comp ((tendsto_atTop_mono hn tendsto_id).comp hφ')
  -- polar frames near the limit
  have hder : ∀ᶠ j in atTop, ‖fderiv ℝ X.F (y (φ j))-fderiv ℝ X.F y₀‖ ≤ θ := by
    have hc := X.fderiv_continuousOn.continuousAt (X.isOpen.mem_nhds (S.sub' hy₀O))
    have ht := (hc.tendsto.comp hylim).sub_const (fderiv ℝ X.F y₀)
    rw [sub_self] at ht
    have ht' := ht.norm
    rw [norm_zero] at ht'
    exact (ht'.eventually_lt_const hθ).mono fun _ h => h.le
  have hpolar (x : PL.𝔼 k) (hx : x ∈ S.O) (v : PL.𝔼 k) :
      ‖(S.P x).J.toEuclideanLin v-fderiv ℝ X.F x v‖ ≤ θ*‖v‖ := by
    have hd := polar_longitudinal_difference (S.P x) (2*θ) (by positivity) (S.T_le x) v
    rw [S.derivative x hx,← map_sub]
    rw [show ‖(S.P x).J.toEuclideanLin (v-(S.P x).S.toEuclideanLin v)‖ = _ from
      (matrix_isometricLinear (S.P x).J (S.P x).hJ).norm_map _]
    calc
      _ ≤ 2*θ*(2*θ*‖v‖) := hd.trans (mul_le_mul_of_nonneg_left (S.T_le x v) (by positivity))
      _ = (4*θ)*(θ*‖v‖) := by ring
      _ ≤ 1*(θ*‖v‖) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  have hJ : ∀ᶠ j in atTop, ∀ v, ‖(S.P (y (φ j))).J.toEuclideanLin v-J₀ v‖ ≤ 3*θ*‖v‖ := by
    filter_upwards [hder] with j hj v
    have h1 := hpolar _ (hDO (hyQ (φ j)).2) v
    have h2 := hpolar _ hy₀O v
    have h3 := (fderiv ℝ X.F (y (φ j))-fderiv ℝ X.F y₀).le_opNorm v
    have h4 := h3.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg v))
    rw [norm_sub_rev] at h2
    change ‖fderiv ℝ X.F y₀ v-J₀ v‖ ≤ _ at h2
    change ‖fderiv ℝ X.F (y (φ j)) v-fderiv ℝ X.F y₀ v‖ ≤ _ at h4
    calc
      _ ≤ ‖(S.P (y (φ j))).J.toEuclideanLin v-fderiv ℝ X.F (y (φ j)) v‖+
          ‖fderiv ℝ X.F (y (φ j)) v-J₀ v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ θ*‖v‖+(θ*‖v‖+θ*‖v‖) := add_le_add h1
        ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h4 h2))
      _ = _ := by ring
  rcases I₀.eq_empty_or_nonempty with hE | hne
  · obtain ⟨j,hj⟩ := hJ.exists
    apply hbad (φ j)
    let M := (u (n (φ j))).M (a (φ j))
    let b := (u (n (φ j))).b (a (φ j))
    let B : PL.𝔼 k →ᵃ[ℝ] PL.𝔼 N := M.toEuclideanLin.toAffineMap+AffineMap.const ℝ _ b
    have hB (x) : B x = M.toEuclideanLin x+b := rfl
    refine ⟨B,?_,?_,fun z hz _ => (hB z).trans ((u (n (φ j))).formula _ z hz).symm⟩
    · intro x
      have hl : B.linear x = M.toEuclideanLin x := by simp [B]
      rw [hl]
      have h1 := flat_piece_slope (S.P (y (φ j))) M C (2*θ) hC.le (S.T_le _)
        (hu _ _ _ (hyQ (φ j))).1 x
      have hh : 0 ≤ (C+4*θ)*C*(4*θ+C*(2*θ)) := by positivity
      calc
        _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ ((S.P (y (φ j))).J.toEuclideanLin x) _
        _ ≤ C*(2*θ)*‖x‖+3*θ*‖x‖ := add_le_add h1 (hj x)
        _ = (C*(2*θ)+3*θ)*‖x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · rw [hφI j,hE]
      intro i hi
      exact (Finset.notMem_empty i hi).elim
  · have hUlim : Tendsto (fun j => (u (n (φ j))).U (y (φ j))) atTop (𝓝 (X.F y₀)) := by
      have h := hUF.add (hFc.tendsto.comp hylim)
      simpa using h
    have hc₀ : ∀ i ∈ I₀, ‖X.F y₀-X.q i‖ = ‖y₀-X.p i‖ := by
      intro i hi
      have h1 := (hUlim.sub_const (X.q i)).norm
      have h2 := (hylim.sub_const (X.p i)).norm
      apply tendsto_nhds_unique h1
      apply h2.congr
      intro j
      exact (hI (φ j) i (by rw [hφI j]; exact hi)).symm
    let α : X.Index := ⟨I₀,hne,⟨y₀,hy₀,hc₀⟩⟩
    have hdom : ∀ᶠ j in atTop, y (φ j) ∈ S.dom α :=
      hylim.eventually_mem (S.near α y₀ ⟨hy₀,hc₀⟩)
    obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (hdom.and hJ)
    let ψ (j : ℕ) := φ (j+j₀)
    have hψ : Tendsto (fun j => j+j₀) atTop atTop := tendsto_add_atTop_nat j₀
    have hψp (j : ℕ) := hj₀ (j+j₀) (Nat.le_add_left _ _)
    have hform (j : ℕ) : ((u (n (ψ j))).M (a (ψ j))).toEuclideanLin (y (ψ j))+
        (u (n (ψ j))).b (a (ψ j)) = (u (n (ψ j))).U (y (ψ j)) :=
      ((u (n (ψ j))).formula _ _ (hyQ (ψ j)).1).symm
    obtain ⟨j,B,hB1,hB2,hB3⟩ := (S.frame α).limit_extension X.F (fun j => y (ψ j)) y₀
      (hylim.comp hψ) hFc (S.outside α y₀ ⟨hy₀,hc₀⟩) hc₀
      (fun j => (u (n (ψ j))).M (a (ψ j))) (fun j => (u (n (ψ j))).gram _)
      (fun j => (u (n (ψ j))).b (a (ψ j)))
      (by
        have h := hUF.comp hψ
        apply h.congr
        intro j
        exact congrArg (fun v => v-X.F (y (ψ j))) (hform j).symm)
      (fun j i hi => by
        rw [hform]
        exact hI (ψ j) i (by rw [hφI (j+j₀)]; exact hi))
      (fun j => S.P (y (ψ j))) (fun j => S.constr α (y (ψ j)))
      (fun j => (S.constr_eq α _ (hψp j).1).1) (fun j => (S.constr_eq α _ (hψp j).1).2.1)
      C (2*θ) (4*θ) S.h hC.le (by positivity) S.h_pos
      (fun j => (S.constr_eq α _ (hψp j).1).2.2) (fun j => S.T_le _)
      (fun j => S.T_lower _ (hDO (hyQ (ψ j)).2))
      (fun j => (hu _ _ _ (hyQ (ψ j))).1)
      (fun j => ((hu _ _ _ (hyQ (ψ j))).2 α (hψp j).1).1)
      (fun j => ((hu _ _ _ (hyQ (ψ j))).2 α (hψp j).1).2)
      J₀ (3*θ) lam (by positivity) (fun j => (hψp j).2) hθs
    apply hbad (ψ j)
    have hIψ : I (ψ j) = I₀ := hφI (j+j₀)
    rw [hIψ]
    refine ⟨B,hB1,hB2,?_⟩
    intro z hz hzc
    have hfz := (u (n (ψ j))).formula _ z hz
    rw [hfz]
    apply hB3 z
    intro i hi
    rw [← hfz]
    exact hzc i hi

set_option maxHeartbeats 4000000 in
/-- Slope control uniform along the approximations of accuracy tending
to zero. The constant depends only on dimensions and the active bound. -/
theorem flat_contact_sequence (k N m : ℕ) (hcodim : k < N) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {ι : Type} [Fintype ι] (X : FlatContactData k N ι),
      X.m = m → X.ζ < θ → X.η < θ →
      ∃ O : Set (PL.𝔼 k), IsOpen O ∧ X.A ⊆ O ∧ O ⊆ X.Ω ∧
        ∀ D : Set (PL.𝔼 k), IsCompact D → D ⊆ O →
        ∀ e : ℕ → ℝ, (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) →
        ∃ u : ∀ n, FlatRun X.F D (e n),
          ∀ y₀ ∈ X.A, ∃ J₀ : PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N, ∃ ρ > 0,
            ∀ᶠ n in atTop, (u n).ControlledNear X.p X.q y₀ J₀ ρ := by
  classical
  obtain ⟨τ₀,γ₀,C,hτ,hγ,hC,hflat⟩ := lemma1_flat_with_constraints k N (2^m) hcodim
  obtain ⟨θ,hθ,hθ1,hθτ,hθγ,hθs⟩ := flat_constants τ₀ γ₀ C (1/2) hτ hγ (by norm_num)
  refine ⟨θ,hθ,?_⟩
  intro ι _ X hm hζ hη
  obtain ⟨S⟩ := X.exists_setup hcodim.le θ hθ hθ1 hζ hη
  refine ⟨S.O,S.isOpen,S.sub,S.sub',?_⟩
  intro D hD hDO
  have hvecT (x : PL.𝔼 k) (v : Fin k → ℝ) :
      dotProduct ((S.P x).T.mulVec v) ((S.P x).T.mulVec v) ≤ (2*θ)^2*dotProduct v v := by
    have hv := pow_le_pow_left₀ (norm_nonneg _) (S.T_le x (WithLp.toLp 2 v)) 2
    rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hv
    simpa [dotProduct,pow_two] using hv
  let eqv := Fintype.equivFin X.Index
  obtain ⟨s,hs,hsO⟩ := hD.exists_cthickening_subset_open S.isOpen hDO
  let K := cthickening s D
  have hK : IsCompact K := hD.cthickening
  have hball (x) (hx : x ∈ D) : closedBall x s ⊆ K := closedBall_subset_cthickening hx s
  have hDK : D ⊆ K := self_subset_cthickening _
  -- one controlled approximation
  have hrun (e : ℝ) (he : 0 < e) : ∃ u : FlatRun X.F D e, ∀ a, ∀ x ∈ u.Q a ∩ D,
      (∀ v : Fin k → ℝ,
        Real.sqrt (dotProduct (((u.M a-(S.P x).J)*(S.P x).T⁻¹).mulVec v)
          (((u.M a-(S.P x).J)*(S.P x).T⁻¹).mulVec v)) +
        Real.sqrt (dotProduct (((S.P x).T⁻¹*(1-(S.P x).Jᵀ*u.M a)*(S.P x).T⁻¹).mulVec v)
          (((S.P x).T⁻¹*(1-(S.P x).Jᵀ*u.M a)*(S.P x).T⁻¹).mulVec v)) ≤
          C*Real.sqrt (dotProduct v v)) ∧
      ∀ α : X.Index, x ∈ S.dom α →
        IsUnit (1-(S.constr α x).Vᵀ*u.M a*(S.constr α x).L) ∧
        ∀ v, dotProduct
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*u.M a*(S.constr α x).L)⁻¹*(S.constr α x).H).mulVec v)
          (((S.constr α x).H*(1-(S.constr α x).Vᵀ*u.M a*(S.constr α x).L)⁻¹*(S.constr α x).H).mulVec v)
          ≤ C^2*dotProduct v v := by
    let ε := min e ((1-X.c)*s/2)
    have hε : 0 < ε := lt_min he (half_pos (mul_pos (sub_pos.mpr X.c_lt) hs))
    obtain ⟨U,pieces,aff,hUc,hcov,hpiece,hclose,hslope⟩ :=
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
    let Q (i : Fin (Fintype.card pieces)) : Set (PL.𝔼 k) := (E.symm i).val
    have hq (i) : Q i ∈ pieces := (E.symm i).property
    have hmat (i) := affine_matrix (aff (Q i)) (hpiece _ (hq i)).2.2.1
    have hcovQ : K ⊆ ⋃ i,Q i := by
      intro x hx
      obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨E ⟨q,hq⟩,by simpa [Q] using hxq⟩
    have hshort : LipschitzOnWith 1 U D :=
      short_on_reserve_of_local_rigid D K s X.c ε hs X.c_lt
        (by have := min_le_right e ((1-X.c)*s/2); dsimp only [ε]; linarith) hball U X.F
        (fun x hx y hy => X.short x (S.sub' (hDO hx)) y (S.sub' (hDO hy)))
        (fun x hx => (hclose x (hDK hx)).le) hUc Q (fun i => (hpiece _ (hq i)).1) hcovQ
        (fun i x hx y hy => by
          obtain ⟨_,_,hi,he⟩ := hpiece _ (hq i)
          rw [he x hx.1,he y hy.1,← dist_eq_norm,← dist_eq_norm,hi.dist_eq])
    refine ⟨⟨U,_,Q,fun i r c => ((aff (Q i)).linear (EuclideanSpace.single c 1)).ofLp r,
      fun i => aff (Q i) 0,fun i => (hmat i).1,
      fun i x hx => ((hpiece _ (hq i)).2.2.2 x hx).trans ((hmat i).2 x),hDK.trans hcovQ,hshort,
      fun x hx => by
        rw [← dist_eq_norm]
        exact (hclose x (hDK hx)).le.trans (min_le_left _ _)⟩,?_⟩
    intro i x hx
    obtain ⟨h1,h2⟩ := hslope _ (hq i) x ⟨hx.1,hDK hx.2⟩
    refine ⟨h1,fun α hα => ?_⟩
    have hh := h2 (eqv α) (by simpa using hα)
    let Mi : Matrix (Fin N) (Fin k) ℝ :=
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
  choose u hu using fun n => hrun (e n) (he n)
  refine ⟨u,fun y₀ hy₀ => ?_⟩
  obtain ⟨J₀,_,h⟩ := S.controlled hθ hθ1 hC hθs hDO helim u hu y₀ hy₀
  exact ⟨J₀,h⟩

end PL

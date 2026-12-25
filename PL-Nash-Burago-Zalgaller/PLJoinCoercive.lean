module

public import CompactShort
public import Lemma2Local

@[expose] public section

open Set
open scoped RealInnerProductSpace
namespace PL
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- For a contraction B, invertibility of I-B implies coercivity of its
symmetric part. In particular the PL case of the local join lemma admits
the same strongly monotone VI argument as the smooth case. -/
theorem coercive_id_sub_contraction (B : H →L[ℝ] H) (hB : ‖B‖ ≤ 1)
    (hinj : Function.Injective (ContinuousLinearMap.id ℝ H - B)) :
    ∃ μ > 0, ∀ v : H, μ * ‖v‖^2 ≤ inner ℝ (v-B v) v := by
  let D : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - B
  have hD : Function.Injective D := hinj
  let e : H ≃ₗ[ℝ] H := LinearEquiv.ofBijective D.toLinearMap
    ⟨hD,LinearMap.injective_iff_surjective.mp hD⟩
  let R : H →L[ℝ] H := e.symm.toLinearMap.toContinuousLinearMap
  let c := ‖R‖+1
  have hc : 0 < c := by positivity
  refine ⟨1/(2*c^2),by positivity,?_⟩
  intro v
  have hRv : R (D v) = v := e.symm_apply_apply v
  have hbound := R.le_opNorm (D v)
  rw [hRv] at hbound
  have hnorm : ‖v‖ ≤ c*‖D v‖ := hbound.trans (by dsimp [c]; nlinarith [norm_nonneg (D v)])
  have hsq := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
  have hBv : ‖B v‖ ≤ ‖v‖ :=
    (B.le_opNorm v).trans (by nlinarith [norm_nonneg v])
  have hBs := pow_le_pow_left₀ (norm_nonneg (B v)) hBv 2
  have he : 2*inner ℝ (v-B v) v =
      ‖v‖^2-‖B v‖^2+‖D v‖^2 := by
    change 2*inner ℝ (v-B v) v = ‖v‖^2-‖B v‖^2+‖v-B v‖^2
    rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm (B v) v]
    ring
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2*c^2)).mpr
  have hcoef : 0 ≤ c^2 := sq_nonneg c
  have hlow : ‖D v‖^2 ≤ 2*inner ℝ (v-B v) v := by linarith
  nlinarith only [hsq,mul_le_mul_of_nonneg_left hlow hcoef]

/-- A finite closed cover of a convex domain preserves strong
monotonicity, up to an explicit factor two. Apply the ordinary global
Lipschitz estimate to a suitably scaled forward step. This avoids
differentiation of the piece-selection map and regularization. -/
theorem strongMono_of_finite_closed_cover
    (C : Set H) (hC : Convex ℝ C) (F : H → H) (hF : ContinuousOn F C)
    {k : ℕ} (Q : Fin k → Set H) (hQ : ∀ i, IsClosed (Q i)) (hcov : C ⊆ ⋃ i,Q i)
    (μ M : ℝ) (hμ : 0 < μ) (hM : μ ≤ M)
    (hmono : ∀ i, ∀ a ∈ Q i ∩ C, ∀ b ∈ Q i ∩ C,
      μ*‖a-b‖^2 ≤ inner ℝ (F a-F b) (a-b))
    (hlip : ∀ i, ∀ a ∈ Q i ∩ C, ∀ b ∈ Q i ∩ C, ‖F a-F b‖ ≤ M*‖a-b‖) :
    ∀ a ∈ C, ∀ b ∈ C, (μ/2)*‖a-b‖^2 ≤ inner ℝ (F a-F b) (a-b) := by
  have hMpos : 0 < M := hμ.trans_le hM
  let t := μ/(M^2+μ^2)
  have ht : 0 < t := by positivity
  have htm : t*M^2 ≤ μ := by
    dsimp [t]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hμ.le (sq_nonneg μ)]
  have htμ : t*μ < 1 := by
    dsimp [t]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hMpos]
  let l := Real.sqrt (1-t*μ)
  have hl : 0 < l := Real.sqrt_pos.mpr (sub_pos.mpr htμ)
  have hl2 : l^2 = 1-t*μ := Real.sq_sqrt (sub_nonneg.mpr htμ.le)
  let G : H → H := fun x => x-t • F x
  let T : H → H := fun x => l⁻¹ • G x
  have hT : ContinuousOn T C :=
    continuousOn_const.smul (continuousOn_id.sub (continuousOn_const.smul hF))
  have hpiece : ∀ i, ∀ a ∈ Q i ∩ C, ∀ b ∈ Q i ∩ C, ‖T a-T b‖ ≤ ‖a-b‖ := by
    intro i a ha b hb
    have hm := hmono i a ha b hb
    have hL := pow_le_pow_left₀ (norm_nonneg (F a-F b)) (hlip i a ha b hb) 2
    have he : G a-G b = (a-b)-t • (F a-F b) := by dsimp [G]; module
    have hs : ‖G a-G b‖^2 ≤ (l*‖a-b‖)^2 := by
      rw [he,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg ht.le,
        inner_smul_right,real_inner_comm (F a-F b) (a-b)]
      simp only [mul_pow,hl2]
      have htmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*t by positivity)
      have htmul' := mul_le_mul_of_nonneg_left hL (sq_nonneg t)
      have htmul'' := mul_le_mul_of_nonneg_right htm (show 0 ≤ t*‖a-b‖^2 by positivity)
      nlinarith only [htmul,htmul',htmul'']
    have hg := le_of_sq_le_sq hs (by positivity : 0 ≤ l*‖a-b‖)
    dsimp [T]
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.le),← div_eq_inv_mul]
    exact (div_le_iff₀ hl).mpr (by simpa [mul_comm] using hg)
  have hglob := lipschitzOn_of_finite_closed_cover hC hT hQ hcov hpiece
  intro a ha b hb
  have h := hglob a ha b hb
  change ‖l⁻¹ • G a-l⁻¹ • G b‖ ≤ ‖a-b‖ at h
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.le),← div_eq_inv_mul] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) ((div_le_iff₀ hl).mp h) 2
  have he : G a-G b = (a-b)-t • (F a-F b) := by dsimp [G]; module
  rw [he,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg ht.le,
    inner_smul_right,real_inner_comm (F a-F b) (a-b)] at hh
  simp only [mul_pow,hl2] at hh
  have h' : 0 ≤ t*((2:ℝ)*inner ℝ (F a-F b) (a-b)-μ*‖a-b‖^2) := by
    nlinarith only [hh,sq_nonneg (t*‖F a-F b‖)]
  exact (by linarith [nonneg_of_mul_nonneg_right h' ht])

end PL

namespace PL
open Metric Topology
open scoped BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Local solution of a parameterized finite-piece affine VI whose linear
parts are I-Bᵢ, with Bᵢ contractions and I-Bᵢ injective. All compressed
face-system regularization is unnecessary. The cover may depend on x. -/
theorem local_pl_vi_of_contracting_pieces
    (C : Set H) (hC : Convex ℝ C) (hCclosed : IsClosed C)
    (F : E → H → H) (x₀ : E) (a₀ : H) (ha₀ : a₀ ∈ C) (hF0 : F x₀ a₀ = 0)
    {k : ℕ} (B : Fin k → H →L[ℝ] H) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hBi : ∀ i, Function.Injective (ContinuousLinearMap.id ℝ H - B i))
    (Q : E → Fin k → Set H) (g : E → Fin k → H)
    (r δ L : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hcont : ∀ x ∈ ball x₀ δ, ContinuousOn (F x) (C ∩ closedBall a₀ r))
    (hQ : ∀ x ∈ ball x₀ δ, ∀ i, IsClosed (Q x i))
    (hcov : ∀ x ∈ ball x₀ δ, C ∩ closedBall a₀ r ⊆ ⋃ i, Q x i)
    (hF : ∀ x ∈ ball x₀ δ, ∀ i, ∀ a ∈ Q x i ∩ (C ∩ closedBall a₀ r),
      F x a = a-B i a+g x i)
    (hLipX : ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ, ∀ a ∈ C ∩ closedBall a₀ r,
      ‖F x a-F y a‖ ≤ L*‖x-y‖) :
    ∃ ε > 0, ∃ sol : E → H, sol x₀ = a₀ ∧ ContinuousOn sol (ball x₀ ε) ∧
      ∀ x ∈ ball x₀ ε, sol x ∈ C ∩ ball a₀ r ∧
        ∀ u ∈ C, 0 ≤ inner ℝ (F x (sol x)) (u-sol x) := by
  classical
  choose m hm hmcoer using fun i => coercive_id_sub_contraction (B i) (hB i) (hBi i)
  let M := (∑ i, (m i)⁻¹)+1
  have hM : 0 < M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => inv_nonneg.mpr (hm i).le)]
  let μ := M⁻¹
  have hμ : 0 < μ := inv_pos.mpr hM
  have hμ1 : μ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    dsimp [M]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => inv_nonneg.mpr (hm i).le)]
  have hμm (i : Fin k) : μ ≤ m i := by
    have hh : (m i)⁻¹ ≤ M := by
      dsimp [M]
      linarith [Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hm j).le) (Finset.mem_univ i)]
    simpa using (inv_le_inv₀ hM (inv_pos.mpr (hm i))).mpr hh
  let K := C ∩ closedBall a₀ r
  have hK : Convex ℝ K := hC.inter (convex_closedBall _ _)
  have hpmono (x : E) (hx : x ∈ ball x₀ δ) (i : Fin k)
      (a : H) (ha : a ∈ Q x i ∩ K) (b : H) (hb : b ∈ Q x i ∩ K) :
      μ*‖a-b‖^2 ≤ inner ℝ (F x a-F x b) (a-b) := by
    rw [hF x hx i a ha,hF x hx i b hb]
    have hh : a-B i a+g x i-(b-B i b+g x i) = (a-b)-B i (a-b) := by rw [map_sub]; abel
    rw [hh]
    exact (mul_le_mul_of_nonneg_right (hμm i) (sq_nonneg _)).trans (hmcoer i (a-b))
  have hplip (x : E) (hx : x ∈ ball x₀ δ) (i : Fin k)
      (a : H) (ha : a ∈ Q x i ∩ K) (b : H) (hb : b ∈ Q x i ∩ K) :
      ‖F x a-F x b‖ ≤ 2*‖a-b‖ := by
    rw [hF x hx i a ha,hF x hx i b hb]
    have hh : a-B i a+g x i-(b-B i b+g x i) = (a-b)-B i (a-b) := by rw [map_sub]; abel
    rw [hh]
    exact (norm_sub_le _ _).trans (by nlinarith [(B i).le_opNorm (a-b),hB i,norm_nonneg (a-b)])
  have hglobmono (x : E) (hx : x ∈ ball x₀ δ) :=
    strongMono_of_finite_closed_cover K hK (F x) (hcont x hx)
      (Q x) (hQ x hx) (hcov x hx) μ 2 hμ (by linarith) (hpmono x hx) (hplip x hx)
  have hgloblip (x : E) (hx : x ∈ ball x₀ δ) (a : H) (ha : a ∈ K) (b : H) (hb : b ∈ K) :
      ‖F x a-F x b‖ ≤ 2*‖a-b‖ := by
    let G : H → H := fun u => (1/2:ℝ) • F x u
    have hG : ContinuousOn G K := continuousOn_const.smul (hcont x hx)
    have hh := lipschitzOn_of_finite_closed_cover hK hG (hQ x hx) (hcov x hx) (by
      intro i u hu v hv
      dsimp [G]
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      linarith [hplip x hx i u hu v hv]) a ha b hb
    dsimp [G] at hh
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))] at hh
    linarith
  obtain ⟨hε,sol,hsol₀,hsol,hsolLip⟩ := smooth_local_vi_existence
    C hC hCclosed F x₀ a₀ ha₀ r δ (μ/2) 2 L hr hδ (by positivity)
    (by linarith) hL hF0 hglobmono hgloblip hLipX
  refine ⟨_,hε,sol,hsol₀,?_,?_⟩
  · have h := (show LipschitzOnWith (⟨L/(μ/2),by positivity⟩ : NNReal) sol _ from
      lipschitzOnWith_iff_norm_sub_le.mpr hsolLip)
    exact h.continuousOn
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hsol x hx
    exact ⟨⟨h₁,h₂⟩,h₃⟩

end PL

namespace PL
open Metric Topology
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The actual operator (17) for a finite piecewise-linear exterior.
Invertibility on the span of the whole active cone suffices for the
local existence and continuity of its VI solution. -/
theorem pl_join_model_solver
    (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F) (C : Set H) (hC : Convex ℝ C)
    (hCclosed : IsClosed C) (a₀ : H) (ha₀ : a₀ ∈ C)
    (U : E → F) (hU : LipschitzWith 1 U) (hU₀ : U 0 = 0)
    {k : ℕ} (Q : Fin k → Set E) (A : Fin k → E →L[ℝ] F)
    (hQ : ∀ i, IsClosed (Q i)) (hcov : (univ : Set E) ⊆ ⋃ i,Q i)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hUA : ∀ i, ∀ y ∈ Q i, U y = A i y)
    (hinj : ∀ i, Function.Injective (ContinuousLinearMap.id ℝ H -
      V.toLinearMap.adjoint.toContinuousLinearMap.comp ((A i).comp H.subtypeL)))
    (r : ℝ) (hr : 0 < r) :
    let W := V.toLinearMap.adjoint.toContinuousLinearMap
    ∃ δ > 0, ∃ sol : E → H, sol (a₀:E) = a₀ ∧
      ContinuousOn sol (ball (a₀:E) δ) ∧
      ∀ x ∈ ball (a₀:E) δ, sol x ∈ C ∩ ball a₀ r ∧
        ∀ u ∈ C, 0 ≤ inner ℝ (W (U (x-(sol x:E))) -
          H.orthogonalProjectionOnto (x-(sol x:E))) (u-sol x) := by
  intro W
  let B (i : Fin k) : H →L[ℝ] H := W.comp ((A i).comp H.subtypeL)
  have hW (v : F) : ‖W v‖ ≤ ‖v‖ := by
    have h := real_inner_le_norm v (V (W v))
    have he : inner ℝ (W v) (W v) = inner ℝ v (V (W v)) :=
      LinearMap.adjoint_inner_left V.toLinearMap (W v) v
    rw [← he, V.norm_map] at h
    change inner ℝ (W v) (W v) ≤ ‖v‖ * ‖W v‖ at h
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (W v),norm_nonneg v]
  have hB (i : Fin k) : ‖B i‖ ≤ 1 := by
    apply (B i).opNorm_le_bound zero_le_one
    intro v
    change ‖W (A i (v:E))‖ ≤ 1*‖v‖
    calc
      ‖W (A i (v:E))‖ ≤ ‖A i (v:E)‖ := hW _
      _ ≤ ‖A i‖*‖(v:E)‖ := (A i).le_opNorm _
      _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _)
  let G (x : E) (a : H) : H := W (U (x-(a:E)))-H.orthogonalProjectionOnto (x-(a:E))
  let Q' (x : E) (i : Fin k) : Set H := (fun a : H => x-(a:E)) ⁻¹' Q i
  let g (x : E) (i : Fin k) : H := W (A i x)-H.orthogonalProjectionOnto x
  have hG0 : G (a₀:E) a₀ = 0 := by simp [G,hU₀]
  have hGc (x : E) : Continuous (G x) := by
    have hca : Continuous (fun a : H => x-(a:E)) := continuous_const.sub continuous_subtypeVal
    exact (W.continuous.comp (hU.continuous.comp hca)).sub (H.orthogonalProjectionOnto.continuous.comp hca)
  have hQ' (x : E) (i : Fin k) : IsClosed (Q' x i) :=
    (hQ i).preimage (continuous_const.sub continuous_subtypeVal)
  have hcov' (x : E) : (univ : Set H) ⊆ ⋃ i,Q' x i := by
    intro a _
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (mem_univ (x-(a:E))))
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hGaff (x : E) (i : Fin k) (a : H) (ha : a ∈ Q' x i) :
      G x a = a-B i a+g x i := by
    change x-(a:E) ∈ Q i at ha
    dsimp [G,B,g]
    rw [hUA i _ ha,map_sub,map_sub,map_sub,H.orthogonalProjectionOnto_mem_subspace_eq_self a]
    abel
  have hGx (x y : E) (a : H) : ‖G x a-G y a‖ ≤ 2*‖x-y‖ := by
    have he : G x a-G y a =
        W (U (x-(a:E))-U (y-(a:E)))-H.orthogonalProjectionOnto (x-y) := by
      dsimp [G]
      have he : H.orthogonalProjectionOnto (x-y) =
          H.orthogonalProjectionOnto (x-(a:E))-H.orthogonalProjectionOnto (y-(a:E)) := by
        rw [← show x-(a:E)-(y-(a:E)) = x-y by abel,map_sub]
      rw [map_sub W,he]
      abel
    rw [he]
    have hh := hU.dist_le_mul (x-(a:E)) (y-(a:E))
    simp only [NNReal.coe_one,one_mul,dist_eq_norm,show x-(a:E)-(y-(a:E)) = x-y by abel] at hh
    exact (norm_sub_le _ _).trans (by linarith [hW (U (x-(a:E))-U (y-(a:E))),
      H.norm_orthogonalProjectionOnto_apply_le (x-y)])
  obtain ⟨δ,hδ,sol,hs₀,hscont,hsol⟩ := local_pl_vi_of_contracting_pieces C hC hCclosed
    G (a₀:E) a₀ ha₀ hG0 B hB hinj Q' g r 1 2 hr zero_lt_one (by norm_num)
    (fun x _ => (hGc x).continuousOn) (fun x _ => hQ' x)
    (fun x _ => Set.Subset.trans (Set.subset_univ _) (hcov' x))
    (fun x _ i a ha => hGaff x i a ha.1) (fun x _ y _ a _ => hGx x y a)
  exact ⟨δ,hδ,sol,hs₀,hscont,hsol⟩

end PL

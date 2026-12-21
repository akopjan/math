module

public import Injectivity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap
set_option linter.unusedSectionVars false

namespace PL

section Coercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coercivity estimate gives a quantitative lower singular-value bound,
without any symmetry assumption. -/
theorem coercive_lower (D : E →L[ℝ] E) (c : ℝ)
    (h : ∀ x, c * ‖x‖^2 ≤ ⟪x, D x⟫) :
    ∀ x, c * ‖x‖ ≤ ‖D x‖ := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hh := (h x).trans (real_inner_le_norm x (D x))
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  exact le_of_mul_le_mul_left (show ‖x‖ * (c * ‖x‖) ≤ ‖x‖ * ‖D x‖ by nlinarith only [hh]) hn

/-- In finite dimensions, a positive lower singular-value bound gives
a genuine inverse, with its operator norm bounded by the reciprocal. -/
theorem inverse_of_lower [FiniteDimensional ℝ E] (D : E →L[ℝ] E)
    (c : ℝ) (hc : 0 < c) (hD : ∀ x, c * ‖x‖ ≤ ‖D x‖) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = D ∧
      ‖(e.symm : E →L[ℝ] E)‖ ≤ 1/c := by
  have hi : Function.Injective D := by
    intro x y he
    have h := hD (x-y)
    rw [map_sub, he, sub_self, norm_zero] at h
    have hh : ‖x-y‖ ≤ 0 := nonpos_of_mul_nonpos_right h hc
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  have hs : Function.Surjective D :=
    LinearMap.injective_iff_surjective.mp hi
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = D := by ext x; rfl
  refine ⟨e, he, opNorm_le_bound _ (by positivity) ?_⟩
  intro y
  have h := hD (e.symm y)
  have hh : D (e.symm y) = y := by rw [← he]; exact e.apply_symm_apply y
  rw [hh] at h
  change ‖e.symm y‖ ≤ 1/c * ‖y‖
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  linarith

theorem inverse_of_coercive [FiniteDimensional ℝ E] (D : E →L[ℝ] E)
    (c : ℝ) (hc : 0 < c) (h : ∀ x, c * ‖x‖^2 ≤ ⟪x, D x⟫) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = D ∧
      ‖(e.symm : E →L[ℝ] E)‖ ≤ 1/c :=
  inverse_of_lower D c hc (coercive_lower D c h)

/-- The skew resolvent is a contraction: the unbounded skew part does
not affect the inverse norm, as in (11). -/
theorem skew_resolvent [FiniteDimensional ℝ E] (S : E →L[ℝ] E)
    (hS : ∀ x, ⟪x, S x⟫ = 0) :
    ∃ R : E ≃L[ℝ] E, (R : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + S ∧
      ‖(R.symm : E →L[ℝ] E)‖ ≤ 1 := by
  obtain ⟨e, he, hn⟩ := inverse_of_coercive (ContinuousLinearMap.id ℝ E + S) 1 (by norm_num)
    (fun x => by simp [inner_add_right, hS x])
  exact ⟨e, he, by simpa using hn⟩

/-- Quantitative stability of an invertible normalized matrix. This
form avoids a power series and uses the lower singular value directly. -/
theorem stable_inverse [FiniteDimensional ℝ E] (D Q : E →L[ℝ] E)
    (c δ : ℝ) (hc : 0 < c-δ) (hD : ∀ x, c * ‖x‖ ≤ ‖D x‖)
    (hQ : ‖Q-D‖ ≤ δ) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = Q ∧
      ‖(e.symm : E →L[ℝ] E)‖ ≤ 1/(c-δ) := by
  apply inverse_of_lower Q (c-δ) hc
  intro x
  have h₁ := hD x
  have h₂ := (Q-D).le_of_opNorm_le hQ x
  have h₃ := norm_sub_norm_le (D x) (Q x)
  rw [norm_sub_rev (D x) (Q x)] at h₃
  change ‖Q x-D x‖ ≤ δ*‖x‖ at h₂
  linarith

/-- The Cayley-circle identity of a skew resolvent, expressed in a form
which is closed under limits. -/
theorem skew_resolvent_identity (S : E →L[ℝ] E) (R : E ≃L[ℝ] E)
    (hS : ∀ x, ⟪x, S x⟫ = 0)
    (hR : (R : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + S) :
    ∀ x, ⟪x, R.symm x⟫ = ‖R.symm x‖^2 := by
  intro x
  have he := congrArg (fun f : E →L[ℝ] E => f (R.symm x)) hR
  change R (R.symm x) = R.symm x + S (R.symm x) at he
  rw [R.apply_symm_apply] at he
  nth_rw 1 [he]
  rw [inner_add_left, real_inner_comm (R.symm x) (S (R.symm x)), hS, add_zero, real_inner_self_eq_norm_sq]

/-- This closed identity implies a uniform operator norm bound, even when
the resolvent is singular in a limit. -/
theorem resolvent_contraction (C : E →L[ℝ] E)
    (hC : ∀ x, ⟪x, C x⟫ = ‖C x‖^2) :
    ‖C‖ ≤ 1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  have h := real_inner_le_norm x (C x)
  rw [hC x] at h
  by_cases hz : ‖C x‖ = 0
  · rw [hz, one_mul]; positivity
  · have hp : 0 < ‖C x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [one_mul]
    exact le_of_mul_le_mul_right (by nlinarith only [h]) hp

/-- Range vectors of a limit resolvent are orthogonal to its kernel.
No spectral theorem and no lower eigenvalue bound is needed. -/
theorem resolvent_range_orthogonal (C : E →L[ℝ] E)
    (hC : ∀ x, ⟪x, C x⟫ = ‖C x‖^2) :
    ∀ x, C x ∈ C.kerᗮ := by
  intro x
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hy' : C y = 0 := hy
  have h := hC (x+y)
  rw [map_add, hy', add_zero, inner_add_left, hC x] at h
  linarith

/-- On the orthogonal complement of its kernel, a limit resolvent is
invertible and its inverse minus the identity is skew. This gives the
coordinate-free split used to justify the reduction to (12). -/
theorem resolvent_inverse_on_complement [FiniteDimensional ℝ E]
    (C : E →L[ℝ] E) (hC : ∀ x, ⟪x, C x⟫ = ‖C x‖^2) :
    ∃ e : C.kerᗮ ≃L[ℝ] C.kerᗮ,
      (∀ x : C.kerᗮ, (e x : E) = C x) ∧
      (∀ x : C.kerᗮ, ⟪x, e.symm x-x⟫ = 0) := by
  let D : C.kerᗮ →ₗ[ℝ] C.kerᗮ :=
    C.toLinearMap.restrict (fun x _ => resolvent_range_orthogonal C hC x)
  have hD : ∀ x : C.kerᗮ, (D x : E) = C x := fun _ => rfl
  have hi : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : C (x : E) = 0 := by
      have he : D x = 0 := hx
      rw [← hD, he]
      rfl
    have hmem : (x : E) ∈ C.ker ⊓ C.kerᗮ := ⟨hx',x.property⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  let e := (LinearEquiv.ofBijective D
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have he : ∀ x : C.kerᗮ, (e x : E) = C x := hD
  refine ⟨e,he,?_⟩
  intro x
  have hh := hC (e.symm x : E)
  have hr : C (e.symm x : E) = (x : E) := by
    rw [← he, e.apply_symm_apply]
  rw [hr] at hh
  change ⟪(x : E), (e.symm x : E)-(x : E)⟫ = 0
  rw [inner_sub_right, real_inner_comm (e.symm x : E) (x : E), hh, real_inner_self_eq_norm_sq, sub_self]


/-- A compact set containing every skew resolvent and every limit of
such resolvents. This is the closed condition used in the uniform choice. -/
theorem compact_resolvent_space [FiniteDimensional ℝ E] :
    IsCompact {C : E →L[ℝ] E | ∀ x : E, ⟪x, C x⟫ = ‖C x‖^2} := by
  let s : Set (E →L[ℝ] E) := {C | ∀ x : E, ⟪x, C x⟫ = ‖C x‖^2}
  have hs : IsClosed s := by
    have he : s = ⋂ x : E, {C : E →L[ℝ] E | ⟪x, C x⟫ = ‖C x‖^2} := by
      ext C
      simp [s]
    rw [he]
    apply isClosed_iInter
    intro x
    have hc : Continuous (fun C : E →L[ℝ] E => C x) :=
      (ContinuousLinearMap.apply ℝ E x).continuous
    exact isClosed_eq (continuous_const.inner hc) (hc.norm.pow 2)
  apply (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset hs
  intro C hc
  rw [Metric.mem_closedBall, dist_zero_right]
  exact resolvent_contraction C hc


end Coercivity

section Contact

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The exact symmetric contact identity behind (24). -/
theorem contact_quadratic (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (hL : ∀ x, ‖L x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖) (x : G) :
    2 * ⟪x, (ContinuousLinearMap.id ℝ G - V†.comp (A.comp L)) x⟫ =
      ‖L x‖^2-‖A (L x)‖^2+‖(V-A.comp L) x‖^2 := by
  simp only [sub_apply, id_apply, comp_apply, inner_sub_right,
    real_inner_self_eq_norm_sq, adjoint_inner_right, hL x]
  have h := norm_add_sq_real (V x) (-A (L x))
  rw [norm_neg, inner_neg_right, hV x] at h
  rw [← sub_eq_add_neg] at h
  linarith

/-- The normalized matrix in (24) is coercive with constant one half,
independently of the smallest eigenvalue of the metric defect. -/
theorem normalized_contact_coercive
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (H : G ≃L[ℝ] G)
    (hL : ∀ x, ‖L x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hH : ∀ x, ‖H x‖^2 = ‖L x‖^2-‖A (L x)‖^2)
    (hself : ∀ x y, ⟪x, H.symm y⟫ = ⟪H.symm x, y⟫)
    (x : G) :
    (1/2 : ℝ) * ‖x‖^2 ≤
      ⟪x, ((H.symm : G →L[ℝ] G).comp
        ((ContinuousLinearMap.id ℝ G - V†.comp (A.comp L)).comp (H.symm : G →L[ℝ] G))) x⟫ := by
  have hc := contact_quadratic A L V hL hV (H.symm x)
  have hm := hH (H.symm x)
  rw [H.apply_symm_apply] at hm
  change (1/2 : ℝ) * ‖x‖^2 ≤
    ⟪x, H.symm ((ContinuousLinearMap.id ℝ G - V†.comp (A.comp L)) (H.symm x))⟫
  rw [hself]
  nlinarith [sq_nonneg ‖(V-A.comp L) (H.symm x)‖]

/-- A normalized inverse in (24), with norm at most two. Its
existence is established, not assumed. -/
theorem normalized_contact_inverse [FiniteDimensional ℝ G]
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (H : G ≃L[ℝ] G)
    (hL : ∀ x, ‖L x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hH : ∀ x, ‖H x‖^2 = ‖L x‖^2-‖A (L x)‖^2)
    (hself : ∀ x y, ⟪x, H.symm y⟫ = ⟪H.symm x, y⟫) :
    ∃ e : G ≃L[ℝ] G, (e : G →L[ℝ] G) =
      (H.symm : G →L[ℝ] G).comp
        ((ContinuousLinearMap.id ℝ G - V†.comp (A.comp L)).comp (H.symm : G →L[ℝ] G)) ∧
      ‖(e.symm : G →L[ℝ] G)‖ ≤ 2 := by
  obtain ⟨e, he, hn⟩ := inverse_of_coercive _ (1/2) (by norm_num)
    (normalized_contact_coercive A L V H hL hV hH hself)
  exact ⟨e, he, by norm_num at hn ⊢; exact hn⟩

/-- Recover the unnormalized contact inverse and its exact normalized norm
bound from the coercive normalized matrix. -/
theorem contact_inverse_bound [FiniteDimensional ℝ G]
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (H : G ≃L[ℝ] G)
    (hL : ∀ x, ‖L x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hH : ∀ x, ‖H x‖^2 = ‖L x‖^2-‖A (L x)‖^2)
    (hself : ∀ x y, ⟪x, H.symm y⟫ = ⟪H.symm x, y⟫) :
    ∃ D : G ≃L[ℝ] G, (D : G →L[ℝ] G) =
      ContinuousLinearMap.id ℝ G - V†.comp (A.comp L) ∧
      ‖(H : G →L[ℝ] G).comp ((D.symm : G →L[ℝ] G).comp (H : G →L[ℝ] G))‖ ≤ 2 := by
  obtain ⟨e, he, hnorm⟩ := normalized_contact_inverse A L V H hL hV hH hself
  let D := (H.trans e).trans H
  have hD : (D : G →L[ℝ] G) = ContinuousLinearMap.id ℝ G - V†.comp (A.comp L) := by
    ext x
    change H (e (H x)) = _
    have hh := congrArg (fun f : G →L[ℝ] G => f (H x)) he
    change e (H x) = H.symm ((ContinuousLinearMap.id ℝ G - V†.comp (A.comp L)) (H.symm (H x))) at hh
    rw [H.symm_apply_apply] at hh
    rw [hh, H.apply_symm_apply]
  refine ⟨D, hD, ?_⟩
  have hEq : (H : G →L[ℝ] G).comp ((D.symm : G →L[ℝ] G).comp (H : G →L[ℝ] G))
      = (e.symm : G →L[ℝ] G) := by
    ext x
    change H (H.symm (e.symm (H.symm (H x)))) = e.symm x
    simp
  rw [hEq]
  exact hnorm

/-- Eliminate the weight derivative from the linearized contact equations,
giving both derivatives in (23) in one identity. The parameter direction
is denoted by u (including its scalar differential). -/
theorem contact_derivative_elimination
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (D : G ≃L[ℝ] G)
    (hD : (D : G →L[ℝ] G) = ContinuousLinearMap.id ℝ G - V†.comp (A.comp L))
    (hL : ∀ x, (L†) (L x) = x)
    (ρ : ℝ) (dx dy : E) (ζ : G) (u dp : F)
    (hx : dx = ρ • dy + L ζ) (hp : dp = ρ • (A dy + u) + V ζ)
    (hc : (L†) dy - (V†) (A dy) = (V†) u) :
    dp = A dx + (V-A.comp L) (D.symm ((L†) dx - (V†) (A dx))) +
      ρ • (u-(V-A.comp L) (D.symm ((V†) u))) := by
  have he : (L†) dx - (V†) (A dx) = D ζ + ρ • (V†) u := by
    rw [hx]
    have hd := congrArg (fun f : G →L[ℝ] G => f ζ) hD
    change D ζ = ζ - (V†) (A (L ζ)) at hd
    simp only [map_add, map_smul, hL, hd]
    rw [← hc, smul_sub]
    abel
  rw [he, map_add, map_smul, D.symm_apply_apply, hp, hx]
  simp only [map_add, map_smul, sub_apply, comp_apply, smul_add, smul_sub]
  abel

/-- The two contact correction factors in the normalized derivative (24). -/
theorem contact_normalized_factors
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (M : E →L[ℝ] E) (R : G →L[ℝ] G)
    (hR : R† = R) (hM : M†.comp M = ContinuousLinearMap.id ℝ E - A†.comp A) :
    R.comp (L† - V†.comp A) =
      (M.comp (L.comp R))†.comp M - ((V-A.comp L).comp R)†.comp A := by
  simp only [adjoint_comp, map_sub, hR]
  ext x
  have hm := congrArg (fun f : E →L[ℝ] E => f x) hM
  change (M†) (M x) = x - (A†) (A x) at hm
  simp only [comp_apply, sub_apply, hm, map_sub]
  abel

/-- The meridional factor in (24) has size at most the metric defect
plus the normalized contact error. -/
theorem contact_meridional_factor_bound
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (M : E →L[ℝ] E) (R : G →L[ℝ] G) (η : ℝ)
    (hR : R† = R) (hM : M†.comp M = ContinuousLinearMap.id ℝ E - A†.comp A)
    (hA : ‖A‖ ≤ 1) (hMLR : ‖M.comp (L.comp R)‖ ≤ 1)
    (hK : ‖(V-A.comp L).comp R‖ ≤ η) :
    ‖R.comp (L†-V†.comp A)‖ ≤ ‖M‖+η := by
  rw [contact_normalized_factors A L V M R hR hM]
  apply (norm_sub_le _ _).trans
  have h₁ := (M.comp (L.comp R))†.opNorm_comp_le M
  have h₂ := ((V-A.comp L).comp R)†.opNorm_comp_le A
  rw [LinearIsometryEquiv.norm_map] at h₁ h₂
  have hh₁ := mul_le_mul_of_nonneg_right hMLR (norm_nonneg M)
  have hh₂ := mul_le_mul hK hA (norm_nonneg A) ((norm_nonneg _).trans hK)
  linarith

/-- The factor for the independent height simplifies by orthogonality. -/
theorem contact_height_factor
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (R : G →L[ℝ] G) (u : F)
    (hR : R† = R) (hu : (A†) u = 0) :
    R ((V†) u) = (((V-A.comp L).comp R)†) u := by
  simp only [adjoint_comp, map_sub, hR, sub_apply, comp_apply, hu, map_zero, sub_zero]

/-- Normalizing a product on both sides of the inverse is an exact
factorization, not a loss depending on the smallest eigenvalue. -/
theorem normalized_product
    (K : G →L[ℝ] F) (W : E →L[ℝ] G) (D H : G ≃L[ℝ] G) :
    K.comp ((D.symm : G →L[ℝ] G).comp W) =
      (K.comp (H.symm : G →L[ℝ] G)).comp
        (((H : G →L[ℝ] G).comp ((D.symm : G →L[ℝ] G).comp (H : G →L[ℝ] G))).comp
          ((H.symm : G →L[ℝ] G).comp W)) := by
  ext x
  change K (D.symm (W x)) = K (H.symm (H (D.symm (H (H.symm (W x))))))
  simp

/-- The normalized operator estimate used for the first line of (24). -/
theorem normalized_product_bound
    (K : G →L[ℝ] F) (W : E →L[ℝ] G) (D H : G ≃L[ℝ] G)
    (a b c : ℝ)
    (ha : ‖K.comp (H.symm : G →L[ℝ] G)‖ ≤ a)
    (hb : ‖(H : G →L[ℝ] G).comp ((D.symm : G →L[ℝ] G).comp (H : G →L[ℝ] G))‖ ≤ b)
    (hc : ‖(H.symm : G →L[ℝ] G).comp W‖ ≤ c) :
    ‖K.comp ((D.symm : G →L[ℝ] G).comp W)‖ ≤ a*b*c := by
  rw [normalized_product K W D H]
  let P := K.comp (H.symm : G →L[ℝ] G)
  let Q := (H : G →L[ℝ] G).comp ((D.symm : G →L[ℝ] G).comp (H : G →L[ℝ] G))
  let R := (H.symm : G →L[ℝ] G).comp W
  change ‖P.comp (Q.comp R)‖ ≤ _
  calc
    _ ≤ ‖P‖ * ‖Q.comp R‖ := P.opNorm_comp_le _
    _ ≤ ‖P‖ * (‖Q‖ * ‖R‖) :=
      mul_le_mul_of_nonneg_left (Q.opNorm_comp_le _) (norm_nonneg _)
    _ ≤ a * (b*c) := mul_le_mul ha (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb))
       (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans ha)
    _ = _ := by ring


/-- The first quantitative derivative estimate of (24), for the genuine
contact derivative and a normalized inverse supplied by the preceding lemma. -/
theorem contact_meridional_bound
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (M : E →L[ℝ] E) (D H : G ≃L[ℝ] G) (η : ℝ)
    (hR : (H.symm : G →L[ℝ] G)† = (H.symm : G →L[ℝ] G))
    (hM : M†.comp M = ContinuousLinearMap.id ℝ E - A†.comp A)
    (hA : ‖A‖ ≤ 1) (hMLR : ‖M.comp (L.comp (H.symm : G →L[ℝ] G))‖ ≤ 1)
    (hK : ‖(V-A.comp L).comp (H.symm : G →L[ℝ] G)‖ ≤ η)
    (hD : ‖(H : G →L[ℝ] G).comp ((D.symm : G →L[ℝ] G).comp (H : G →L[ℝ] G))‖ ≤ 2) :
    ‖(V-A.comp L).comp ((D.symm : G →L[ℝ] G).comp (L†-V†.comp A))‖ ≤
      2*η*(‖M‖+η) := by
  have hw := contact_meridional_factor_bound A L V M (H.symm : G →L[ℝ] G)
    η hR hM hA hMLR hK
  have hb := normalized_product_bound (V-A.comp L) (L†-V†.comp A) D H η 2 (‖M‖+η)
    hK hD hw
  linarith

/-- The normalized inverse cancels the possibly small eigenvalues of H
also in the independent-height derivative estimate (24). -/
theorem contact_height_bound
    (A : E →L[ℝ] F) (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (D H : G ≃L[ℝ] G) (η ρ : ℝ) (u : F) (hρ : 0 ≤ ρ)
    (hR : (H.symm : G →L[ℝ] G)† = (H.symm : G →L[ℝ] G))
    (hu : (A†) u = 0)
    (hK : ‖(V-A.comp L).comp (H.symm : G →L[ℝ] G)‖ ≤ η)
    (hD : ‖(H : G →L[ℝ] G).comp ((D.symm : G →L[ℝ] G).comp (H : G →L[ℝ] G))‖ ≤ 2) :
    ‖ρ • (u-(V-A.comp L) (D.symm ((V†) u)))-ρ • u‖ ≤ 2*ρ*η^2*‖u‖ := by
  let K := V-A.comp L
  let B := K.comp (H.symm : G →L[ℝ] G)
  let Q := (H : G →L[ℝ] G).comp ((D.symm : G →L[ℝ] G).comp (H : G →L[ℝ] G))
  have hnorm : ‖B.comp (Q.comp (B†))‖ ≤ η*2*η := by
    have hB : ‖B‖ ≤ η := hK
    have hQ : ‖Q‖ ≤ 2 := hD
    have hB' : ‖B†‖ ≤ η := by rwa [LinearIsometryEquiv.norm_map]
    calc
      _ ≤ ‖B‖ * ‖Q.comp (B†)‖ := B.opNorm_comp_le _
      _ ≤ ‖B‖ * (‖Q‖ * ‖B†‖) :=
        mul_le_mul_of_nonneg_left (Q.opNorm_comp_le _) (norm_nonneg _)
      _ ≤ η*(2*η) := mul_le_mul hB (mul_le_mul hQ hB' (norm_nonneg _) (by norm_num))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hB)
      _ = _ := by ring
  have he : (B.comp (Q.comp (B†))) u = K (D.symm ((V†) u)) := by
    have hf := contact_height_factor A L V (H.symm : G →L[ℝ] G) u hR hu
    have hf' : (B†) u = H.symm ((V†) u) := hf.symm
    change K (H.symm (H (D.symm (H ((B†) u))))) = _
    rw [hf']
    simp
  have hh := (B.comp (Q.comp (B†))).le_of_opNorm_le hnorm u
  rw [he] at hh
  have herr : ρ • (u-K (D.symm ((V†) u)))-ρ • u = -(ρ • K (D.symm ((V†) u))) := by
    rw [smul_sub]
    abel
  change ‖ρ • (u-K (D.symm ((V†) u)))-ρ • u‖ ≤ _
  rw [herr, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
  calc
    _ ≤ ρ*(η*2*η*‖u‖) := mul_le_mul_of_nonneg_left hh hρ
    _ = _ := by ring


end Contact


end PL

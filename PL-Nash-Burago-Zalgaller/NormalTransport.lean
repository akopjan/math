module

public import MathlibImports

@[expose] public section

open Set Metric Topology
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {K E G : Type*} [MetricSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- One projection step preserves independence. Orthogonality is not
needed for this step; it suffices that P and Q are close projections. -/
theorem projection_transport_injective
    (P Q : E →L[ℝ] E) (B : G →L[ℝ] E)
    (hB : Function.Injective B) (hPB : ∀ v, P (B v) = B v)
    (hclose : ‖P-Q‖ < 1) : Function.Injective (Q.comp B) := by
  intro u v he
  have hzero : Q (B (u-v)) = 0 := by
    simpa [map_sub] using sub_eq_zero.mpr he
  have h := (P-Q).le_opNorm (B (u-v))
  change ‖P (B (u-v)) - Q (B (u-v))‖ ≤ ‖P-Q‖ * ‖B (u-v)‖ at h
  rw [hPB,hzero,sub_zero] at h
  have hz : ‖B (u-v)‖ = 0 := by
    by_contra hn
    have hp : 0 < ‖B (u-v)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    nlinarith [mul_lt_mul_of_pos_right hclose hp]
  exact sub_eq_zero.mp (hB (by rw [map_zero]; exact norm_eq_zero.mp hz))

/-- Transport a fixed independent frame along an entire compact family
of projection paths, uniformly in the parameter. This constructs a
continuous frame at the endpoint, rather than making independent
pointwise choices of a frame. -/
theorem continuous_projection_transport
    (Q : ℝ × K → (E →L[ℝ] E))
    (hQ : Continuous Q)
    (hidem : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ∀ v, Q (t,x) (Q (t,x) v) = Q (t,x) v)
    (B₀ : G →L[ℝ] E) (hB₀ : Function.Injective B₀)
    (hstart : ∀ x v, Q (0,x) (B₀ v) = B₀ v) :
    ∃ B : K → (G →L[ℝ] E), Continuous B ∧
      (∀ x, Function.Injective (B x)) ∧
      ∀ x v, Q (1,x) (B x v) = B x v := by
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ (Set.univ : Set K)) :=
    isCompact_Icc.prod isCompact_univ
  have huc := hc.uniformContinuousOn_of_continuous hQ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ,hδ,hclose⟩ := huc 1 zero_lt_one
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (δ⁻¹))
  have hk0 : 0 < (k:ℝ) := by linarith [le_max_left (1:ℝ) δ⁻¹]
  have hstep : 1/(k:ℝ) < δ := by
    apply (div_lt_iff₀ hk0).mpr
    have h := (le_max_right (1:ℝ) δ⁻¹).trans_lt hk
    have h' := mul_lt_mul_of_pos_left h hδ
    rwa [mul_inv_cancel₀ hδ.ne'] at h'
  let t : ℕ → ℝ := fun j => j/(k:ℝ)
  have ht (j : ℕ) (hj : j ≤ k) : t j ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    exact (div_le_one hk0).mpr (by exact_mod_cast hj)
  let B : ℕ → K → (G →L[ℝ] E) := Nat.rec (fun _ => B₀)
    (fun j Bprev x => (Q (t (j+1),x)).comp (Bprev x))
  have hB (j : ℕ) : Continuous (B j) := by
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      change Continuous (fun x => (Q (t (j+1),x)).comp (B j x))
      exact (hQ.comp (continuous_const.prodMk continuous_id)).clm_comp ih
  have hstate (j : ℕ) (hj : j ≤ k) :
      (∀ x, Function.Injective (B j x)) ∧
        (∀ x v, Q (t j,x) (B j x v) = B j x v) := by
    induction j with
    | zero =>
      refine ⟨fun _ => hB₀,fun x v => ?_⟩
      simpa [t,B] using hstart x v
    | succ j ih =>
      obtain ⟨hi,hfix⟩ := ih (Nat.le_of_succ_le hj)
      have hq : ∀ x : K, ‖Q (t j,x)-Q (t (j+1),x)‖ < 1 := by
        intro x
        have hdist : dist (t j,x) (t (j+1),x) < δ := by
          rw [Prod.dist_eq,dist_self,Real.dist_eq]
          have he : t j-t (j+1) = -(1/(k:ℝ)) := by dsimp [t]; push_cast; ring
          rw [he,abs_neg,abs_of_pos (div_pos one_pos hk0),max_eq_left (by positivity)]
          exact hstep
        rw [← dist_eq_norm]
        exact hclose _ ⟨ht j (Nat.le_of_succ_le hj),Set.mem_univ x⟩
          _ ⟨ht (j+1) hj,Set.mem_univ x⟩ hdist
      refine ⟨fun x => projection_transport_injective _ _ _ (hi x) (hfix x) (hq x),fun x v => ?_⟩
      change Q (t (j+1),x) (Q (t (j+1),x) (B j x v)) = _
      exact hidem _ (ht _ hj) x _
  have htk : t k = 1 := div_self hk0.ne'
  refine ⟨B k,hB k,(hstate k le_rfl).1,?_⟩
  simpa [htk] using (hstate k le_rfl).2

end PL

namespace PL
open InnerProductSpace
variable {K E : Type*} [TopologicalSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Continuous Gram–Schmidt on the space of independent finite frames.
This is the missing parameterwise orthonormalization after transporting
projections on a compact family. -/
theorem continuous_gramSchmidtNormed {r : ℕ}
    (f : K → Fin r → E) (hf : ∀ i, Continuous (fun x => f x i))
    (hind : ∀ x, LinearIndependent ℝ (f x)) :
    ∀ i, Continuous (fun x => gramSchmidtNormed ℝ (f x) i) := by
  have hc : ∀ i, Continuous (fun x => gramSchmidt ℝ (f x) i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he (x : K) : gramSchmidt ℝ (f x) i =
          f x i - ∑ j ∈ Finset.Iio i,
            (inner ℝ (gramSchmidt ℝ (f x) j) (f x i) /
              ‖gramSchmidt ℝ (f x) j‖^2) • gramSchmidt ℝ (f x) j := by
        exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ (f x) i).symm
      simp_rw [he]
      refine (hf i).sub (continuous_finsetSum _ fun j hj => ?_)
      have hj' : j < i := Finset.mem_Iio.mp hj
      exact (Continuous.div ((ih j hj').inner (hf i))
        ((ih j hj').norm.pow 2)
        (fun x => pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (hind x))))).smul
        (ih j hj')
  intro i
  unfold gramSchmidtNormed
  exact ((hc i).norm.inv₀ (fun x => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hind x)))).smul (hc i)

end PL

namespace PL
open InnerProductSpace
variable {K E G : Type*} [MetricSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A transported orthonormal frame in the ranges of the endpoint projections.
In particular, if the projections are normal projections along a contraction,
this produces one continuous normal frame on the entire compact set. -/
theorem continuous_orthonormal_projection_transport {r : ℕ}
    (Q : ℝ × K → (E →L[ℝ] E)) (hQ : Continuous Q)
    (hidem : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ∀ v, Q (t,x) (Q (t,x) v) = Q (t,x) v)
    (B₀ : G →L[ℝ] E) (hB₀ : Function.Injective B₀)
    (hstart : ∀ x v, Q (0,x) (B₀ v) = B₀ v)
    (e : Fin r → G) (he : LinearIndependent ℝ e) :
    ∃ f : K → Fin r → E, (∀ i, Continuous (fun x => f x i)) ∧
      (∀ x, Orthonormal ℝ (f x)) ∧
      ∀ x i, Q (1,x) (f x i) = f x i := by
  obtain ⟨B,hB,hBi,hBf⟩ := continuous_projection_transport Q hQ hidem B₀ hB₀ hstart
  let b : K → Fin r → E := fun x i => B x (e i)
  have hb : ∀ i, Continuous (fun x => b x i) := fun i => hB.clm_apply continuous_const
  have hbi (x : K) : LinearIndependent ℝ (b x) :=
    he.map' (B x).toLinearMap (LinearMap.ker_eq_bot.mpr (hBi x))
  let f : K → Fin r → E := fun x => gramSchmidtNormed ℝ (b x)
  refine ⟨f,continuous_gramSchmidtNormed b hb hbi,
    fun x => gramSchmidtNormed_orthonormal (hbi x),?_⟩
  intro x i
  let S : Submodule ℝ E := LinearMap.ker ((Q (1,x)).toLinearMap - LinearMap.id)
  have hs : Submodule.span ℝ (range (b x)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (Q (1,x)) (b x j) - b x j = 0
    exact sub_eq_zero.mpr (hBf x (e j))
  have hmem : f x i ∈ Submodule.span ℝ (range (b x)) := by
    rw [← span_gramSchmidt ℝ (b x),← span_gramSchmidtNormed_range (𝕜 := ℝ) (b x)]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hfix := hs hmem
  change (Q (1,x)) (f x i) - f x i = 0 at hfix
  exact sub_eq_zero.mp hfix

end PL

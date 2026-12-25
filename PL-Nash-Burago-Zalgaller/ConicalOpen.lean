module

public import FaceTube

@[expose] public section

/-! The conical form (34) on a full neighbourhood. `ConicalFaceState` records
(34) at the points of the cofaces. The derivatives of the new exterior maps are
computed on open sets of the charts, so the step also needs (34) near these
points, and the angular map has to be an immersion of the link. Both are
recorded here. The existence proofs are in `VertexConical.lean` and
`ConicalAxis.lean`. -/

noncomputable section
open Set Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

variable {n N : ℕ} {X : Polyhedron n} {st : SkeletonState X N} {τ : Finset (PL.𝔼 X.m)}
  {hτ : τ ∈ X.K.faces} {ζ : ℝ} {amp : ℝ → ℝ} {tol : ℝ}

/-- The angular map in the chart of the coface `σ`, on the open set `O`. -/
structure ConicalFaceState.OpenAt (P : ConicalFaceState X st τ hτ ζ amp tol) (σ : X.K.faces)
    (O : Set (PL.𝔼 n × PL.𝔼 n)) (v : PL.𝔼 n × PL.𝔼 n → PL.𝔼 (N-τ.card)) : Prop where
  isOpen : IsOpen O
  smooth : ContDiffOn ℝ ∞ v O
  mem : ∀ t x, X.IsFoot σ τ t x → x ≠ t → X.chart ⟨τ,hτ⟩ t ∈ P.base →
    (X.chart ⟨τ,hτ⟩ t,X.transverseUnit σ t x) ∈ O
  eq : ∀ t x, X.IsFoot σ τ t x → x ≠ t → X.chart ⟨τ,hτ⟩ t ∈ P.base →
    v (X.chart ⟨τ,hτ⟩ t,X.transverseUnit σ t x) = P.angle (X.chart ⟨τ,hτ⟩ t) (x-t)
  norm_le : ∀ t x, X.IsFoot σ τ t x → x ≠ t → X.chart ⟨τ,hτ⟩ t ∈ P.base →
    ‖v (X.chart ⟨τ,hτ⟩ t,X.transverseUnit σ t x)‖ ≤ amp P.gap
  deriv_le : ∀ t x, X.IsFoot σ τ t x → x ≠ t → X.chart ⟨τ,hτ⟩ t ∈ P.base →
    ‖fderiv ℝ v (X.chart ⟨τ,hτ⟩ t,X.transverseUnit σ t x)‖ ≤ amp P.gap
  /-- The angular map is an immersion of the link. -/
  imm : ∀ t x, X.IsFoot σ τ t x → x ≠ t → X.chart ⟨τ,hτ⟩ t ∈ P.base → ∀ w,
    (∀ d ∈ X.axisDir σ τ, ⟪w,d⟫ = 0) → ⟪X.transverseUnit σ t x,w⟫ = 0 →
    fderiv ℝ v (X.chart ⟨τ,hτ⟩ t,X.transverseUnit σ t x) (0,w) = 0 → w = 0
  /-- Formula (34) in tube coordinates. -/
  form : ∀ y, X.foot ⟨τ,hτ⟩ σ y ∈ P.base → X.perp ⟨τ,hτ⟩ σ y ≠ 0 →
    ‖X.perp ⟨τ,hτ⟩ σ y‖ < P.radius →
    (X.foot ⟨τ,hτ⟩ σ y,‖X.perp ⟨τ,hτ⟩ σ y‖⁻¹ • X.perp ⟨τ,hτ⟩ σ y) ∈ O →
      y ∈ P.state.extDom σ ∧
      P.state.extMap σ y = P.state.extMap ⟨τ,hτ⟩ (X.foot ⟨τ,hτ⟩ σ y)+
        (P.lam*‖X.perp ⟨τ,hτ⟩ σ y‖) • P.normal (X.foot ⟨τ,hτ⟩ σ y)+
        ‖X.perp ⟨τ,hτ⟩ σ y‖ • P.frame (X.foot ⟨τ,hτ⟩ σ y) ‖X.perp ⟨τ,hτ⟩ σ y‖
          (v (X.foot ⟨τ,hτ⟩ σ y,‖X.perp ⟨τ,hτ⟩ σ y‖⁻¹ • X.perp ⟨τ,hτ⟩ σ y))

/-- The conical form holds near all points of the cofaces. -/
def ConicalFaceState.OpenForm (P : ConicalFaceState X st τ hτ ζ amp tol) : Prop :=
  ∀ σ : X.K.faces, τ ⊂ σ.val → ∃ O v, P.OpenAt σ O v

/-! ### Directions -/

section Directions
open Filter

theorem deriv_zero_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E} {f : ℝ → F} {g' : E} {M : ℝ}
    (hg : HasDerivWithinAt g g' (Ici 0) 0) (hf : HasDerivWithinAt f 0 (Ici 0) 0)
    (hg0 : g 0 = 0) (hf0 : f 0 = 0) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖g t‖ ≤ M*‖f t‖) : g' = 0 := by
  have h1 := ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hg.Ioi_of_Ici).norm
  have h2 := (((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hf.Ioi_of_Ici).norm).const_mul M
  rw [norm_zero,mul_zero] at h2
  have h3 : ‖g'‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0:ℝ) < t := ht0
    rw [slope_def_module,slope_def_module,hg0,hf0,sub_zero,sub_zero,sub_zero,norm_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht0')]
    have := mul_le_mul_of_nonneg_left ht (inv_pos.mpr ht0').le
    calc t⁻¹*‖g t‖ ≤ t⁻¹*(M*‖f t‖) := this
      _ = M*(t⁻¹*‖f t‖) := by ring
  exact norm_eq_zero.mp (le_antisymm h3 (norm_nonneg _))

/-- A map of unit directions which controls the rays from below is an immersion. -/
theorem dir_deriv_inj {S E H : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {v : S × E → H} {s : S} {u w : E} (hu : ‖u‖ = 1) (huw : ⟪u,w⟫ = 0)
    {v' : S × E →L[ℝ] H} (hv : HasFDerivAt v v' (s,u)) (h0 : v' (0,w) = 0) {C K : ℝ}
    {h : E → ℝ} (hlow : ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < h (‖u+t • w‖⁻¹ • (u+t • w)) ∧ h (‖u+t • w‖⁻¹ • (u+t • w)) ≤ K ∧
      ‖(h u)⁻¹ • u-(h (‖u+t • w‖⁻¹ • (u+t • w)))⁻¹ • (‖u+t • w‖⁻¹ • (u+t • w))‖ ≤
        C*‖v (s,u)-v (s,‖u+t • w‖⁻¹ • (u+t • w))‖) : w = 0 := by
  by_contra hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hline : HasDerivAt (fun t : ℝ => u+t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add u
  have hsq : HasDerivAt (fun t : ℝ => ‖u+t • w‖) 0 0 := by
    have h1 := hline.norm_sq
    have h2 : HasDerivAt (fun t : ℝ => √(‖u+t • w‖^2)) _ 0 := h1.sqrt (by simp [hu])
    have e1 : (fun t : ℝ => √(‖u+t • w‖^2)) = fun t : ℝ => ‖u+t • w‖ :=
      funext fun t => Real.sqrt_sq (norm_nonneg _)
    rw [e1] at h2
    simpa [huw] using h2
  have hdir : HasDerivAt (fun t : ℝ => ‖u+t • w‖⁻¹ • (u+t • w)) w 0 := by
    have h1 := (hsq.fun_inv (by simp [hu])).fun_smul hline
    simpa [hu] using h1
  have hcurve : HasDerivAt (fun t : ℝ => (s,‖u+t • w‖⁻¹ • (u+t • w))) ((0:S),w) 0 :=
    (hasDerivAt_const (0:ℝ) s).prodMk hdir
  have hg : HasDerivAt (fun t : ℝ => v (s,u)-v (s,‖u+t • w‖⁻¹ • (u+t • w))) 0 0 := by
    have h1 := (hv.comp_hasDerivAt_of_eq (0:ℝ) hcurve (by simp [hu])).const_sub (v (s,u))
    rw [h0,neg_zero] at h1
    exact h1
  have hf : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const w
  refine hw (deriv_zero_of_norm_le (M := |K| *(1+‖w‖)*C) hf.hasDerivWithinAt hg.hasDerivWithinAt (by simp)
    (by simp [hu]) ?_)
  filter_upwards [hlow,Ioo_mem_nhdsGT one_pos] with t ht ht1
  obtain ⟨a1,a2,a3⟩ := ht
  set ρ := ‖u+t • w‖ with hρ
  set H := h (ρ⁻¹ • (u+t • w)) with hH
  have hρ1 : ρ ≤ 1+‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [hu,norm_smul,Real.norm_of_nonneg ht1.1.le]
    have := mul_le_of_le_one_left hw0.le ht1.2.le
    linarith
  have hρ0 : 0 < ρ := by
    have h1 := real_inner_le_norm u (u+t • w)
    rw [inner_add_right,inner_smul_right,huw,mul_zero,add_zero,real_inner_self_eq_norm_sq,hu,
      one_mul,one_pow] at h1
    linarith
  have b1 : |⟪(h u)⁻¹ • u-H⁻¹ • (ρ⁻¹ • (u+t • w)),w⟫| = t*‖w‖^2/(H*ρ) := by
    rw [inner_sub_left,inner_smul_left,huw,inner_smul_left,inner_smul_left,inner_add_left,huw,
      inner_smul_left,real_inner_self_eq_norm_sq]
    simp only [conj_trivial,mul_zero,zero_add,zero_sub,abs_neg]
    rw [abs_of_nonneg (by have := ht1.1.le; positivity)]
    field_simp
  have b2 := (abs_real_inner_le_norm ((h u)⁻¹ • u-H⁻¹ • (ρ⁻¹ • (u+t • w))) w).trans
    (mul_le_mul_of_nonneg_right a3 hw0.le)
  rw [b1,div_le_iff₀ (mul_pos a1 hρ0)] at b2
  set D := ‖v (s,u)-v (s,ρ⁻¹ • (u+t • w))‖
  have hCD : 0 ≤ C*D := (norm_nonneg _).trans a3
  have b3 : t*‖w‖ ≤ C*D*(H*ρ) := by
    refine le_of_mul_le_mul_right ?_ hw0
    calc t*‖w‖*‖w‖ = t*‖w‖^2 := by ring
      _ ≤ _ := b2
      _ = _ := by ring
  have b4 : H*ρ ≤ |K| *(1+‖w‖) :=
    mul_le_mul (a2.trans (le_abs_self K)) hρ1 hρ0.le (abs_nonneg K)
  rw [norm_smul,Real.norm_of_nonneg ht1.1.le]
  calc _ ≤ C*D*(H*ρ) := b3
    _ ≤ C*D*(|K| *(1+‖w‖)) := mul_le_mul_of_nonneg_left b4 hCD
    _ = _ := by ring

end Directions
end PL

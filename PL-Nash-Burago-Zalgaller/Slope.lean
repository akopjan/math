module

public import Contact
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

open scoped BigOperators Matrix
open Set

namespace PL

noncomputable section

/-- A finite list of nonzero multivariate polynomials is simultaneously
nonzero somewhere in any box with infinite sides. -/
theorem simultaneous_polynomial_choice {ι κ : Type*} [Fintype κ]
    (p : κ → MvPolynomial ι ℝ) (hp : ∀ k, p k ≠ 0)
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite) :
    ∃ r : ι → ℝ, (∀ i, r i ∈ s i) ∧ ∀ k, MvPolynomial.eval r (p k) ≠ 0 := by
  classical
  let q := ∏ k, p k
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hp k)
  by_contra! h
  apply hq
  apply MvPolynomial.funext_set s hs (q := 0)
  intro r hr
  obtain ⟨k, hk⟩ := h r (fun i => hr i (mem_univ i))
  change MvPolynomial.eval r q = MvPolynomial.eval r 0
  simp only [q, map_prod, map_zero]
  exact Finset.prod_eq_zero (f := fun k => MvPolynomial.eval r (p k)) (Finset.mem_univ k) hk

/-- Compactness turns pointwise positive reserves into finitely many
choices and a single positive reserve. -/
theorem compact_uniform_choice {X I : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : I → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (h : ∀ x ∈ K, ∃ i, 0 < f i x) :
    ∃ choices : Finset I, ∃ δ > 0, ∀ x ∈ K, ∃ i ∈ choices, δ < f i x := by
  classical
  let U : I × ℝ → Set X := fun p => {x | p.2 < f p.1 x ∧ 0 < p.2}
  have hUo : ∀ p, IsOpen (U p) := fun p =>
    (isOpen_lt continuous_const (hf p.1)).inter (isOpen_const)
  have hc : K ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨i, hi⟩ := h x hx
    exact mem_iUnion.mpr ⟨(i,f i x/2), by exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hc
  -- Discard empty members of the cover (their thresholds are not positive).
  let t' := t.filter (fun p => 0 < p.2)
  let δ := ∏ p ∈ t', min (1:ℝ) p.2
  have hpos : ∀ p ∈ t', 0 < min (1:ℝ) p.2 := by
    intro p hp
    exact lt_min (by norm_num) (Finset.mem_filter.mp hp).2
  have hδ : 0 < δ := Finset.prod_pos hpos
  refine ⟨t'.image Prod.fst, δ, hδ, ?_⟩
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hpt, hxU⟩ := mem_iUnion.mp hp
  have hpx : p.2 < f p.1 x ∧ 0 < p.2 := hxU
  have hpt' : p ∈ t' := Finset.mem_filter.mpr ⟨hpt, hpx.2⟩
  have hd : δ ≤ min (1:ℝ) p.2 := by
    have hd' := Finset.prod_le_prod_of_subset_of_le_one₀
      (f := fun q : I × ℝ => min (1:ℝ) q.2)
      (Finset.singleton_subset_iff.mpr hpt') (fun q hq => (hpos q hq).le)
      (fun q _ _ => min_le_left (1:ℝ) q.2)
    simpa [δ] using hd' 
  exact ⟨p.1, Finset.mem_image.mpr ⟨p,hpt',rfl⟩, (hd.trans (min_le_right _ _)).trans_lt hpx.1⟩

/-- Matrix polynomial for the determinant in (12), prior to
specializing the slope parameters. -/
def slopePolynomial {n j : ℕ} (X : Matrix (Fin n) (Fin j) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (E : Matrix (Fin j) (Fin j) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ((E.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ)) + (X.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ))ᵀ *
    Matrix.diagonal (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) * (B.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ)) *
    Matrix.diagonal (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) * (X.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ))).det

theorem slopePolynomial_eval {n j : ℕ} (X : Matrix (Fin n) (Fin j) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (E : Matrix (Fin j) (Fin j) ℝ)
    (r : Fin n → ℝ) :
    MvPolynomial.eval r (slopePolynomial X B E) =
      (E + Xᵀ * Matrix.diagonal r * B * Matrix.diagonal r * X).det := by
  unfold slopePolynomial
  rw [RingHom.map_det]
  congr 1
  change Matrix.map _ (MvPolynomial.eval r) = _
  ext i l
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.map_apply, Finset.sum_mul]

/-- A full-column-rank matrix has a nonzero square row minor, with the
row indices in their original order. -/
theorem ordered_nonzero_minor {n j : ℕ} (X : Matrix (Fin n) (Fin j) ℝ)
    (hX : Function.Injective X.mulVec) :
    ∃ e : Fin j ↪o Fin n, (X.submatrix e id).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℝ X.row
  let _ : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hr : X.rank = j := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj (f := X.mulVecLin) hX]
    simp
  have hk : Fintype.card κ = j := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hind, Set.finrank, hspan, Matrix.finrank_span_range_row, hr]
  let s := Finset.univ.image a
  have hs : s.card = j := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hk]
  let e := s.orderEmbOfFin hs
  have hex : ∀ i, ∃ k, a k = e i := by
    intro i
    have h := s.orderEmbOfFin_mem hs i
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    exact ⟨k, hk⟩
  choose f hf using hex
  have hfi : Function.Injective f := by
    intro i l h
    apply e.injective
    rw [← hf i, ← hf l, h]
  have hli : LinearIndependent ℝ (X.submatrix e id).row := by
    have heq : (X.submatrix e id).row = (X.row ∘ a) ∘ f := by
      ext i l
      change X (e i) l = X (a (f i)) l
      rw [hf i]
    rw [heq]
    exact hind.comp f hfi
  refine ⟨e, ?_⟩
  exact isUnit_iff_ne_zero.mp ((X.submatrix e id).isUnit_iff_isUnit_det.mp
    (Matrix.vecMul_injective_iff_isUnit.mp (Matrix.vecMul_injective_iff.mpr hli)))


/-- Selecting a set of rows with a diagonal mask gives an invertible
compression of a triangular matrix if the chosen row minor is invertible. -/
theorem masked_compression_det {n j : ℕ} (X : Matrix (Fin n) (Fin j) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsLowerTriangular)
    (hd : ∀ i, B i i ≠ 0) (e : Fin j ↪o Fin n) (he : (X.submatrix e id).det ≠ 0) :
    ∃ r : Fin n → ℝ, (Xᵀ * Matrix.diagonal r * B * Matrix.diagonal r * X).det ≠ 0 := by
  classical
  let P : Matrix (Fin n) (Fin j) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id e
  let r : Fin n → ℝ := fun i => if i ∈ range e then 1 else 0
  have hPt : Pᵀ = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id := by
    ext i l
    simp [P, Matrix.one_apply, eq_comm]
  have hmask : P * Pᵀ = Matrix.diagonal r := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hkl : k = l
    · subst l
      rw [Matrix.diagonal_apply_eq]
      by_cases hk : k ∈ range e
      · obtain ⟨i, rfl⟩ := hk
        simp [P, r, Matrix.one_apply, e.injective.eq_iff]
      · have hh : ∀ i, k ≠ e i := fun i hi => hk ⟨i, hi.symm⟩
        simp [P, r, hh, fun i => (hh i).symm]
    · rw [Matrix.diagonal_apply_ne _ hkl]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hk : k = e i
      · have hl : l ≠ e i := fun hl => hkl (hk.trans hl.symm)
        simp [P, Matrix.one_apply, hl]
      · simp [P, Matrix.one_apply, hk]
  let Y := X.submatrix e id
  let T := B.submatrix e e
  have hpX : Pᵀ * X = Y := by
    rw [hPt]
    simpa [Y] using Matrix.one_submatrix_mul (α := ℝ) e (Equiv.refl (Fin n)) X
  have hXp : Xᵀ * P = Yᵀ := by
    rw [← hpX, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hBp : Pᵀ * B * P = T := by
    rw [hPt]
    have hh := Matrix.one_submatrix_mul (α := ℝ) e (Equiv.refl (Fin n)) B
    have hh' : ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id) * B = B.submatrix e id := hh
    rw [hh']
    simpa [P, T] using Matrix.mul_submatrix_one (α := ℝ)
      (Equiv.refl (Fin n)) e (B.submatrix e id)
  have htri : T.IsLowerTriangular := by
    intro i l hil
    exact hB (e.strictMono hil)
  have ht : T.det ≠ 0 := (Matrix.IsLowerTriangular.det_ne_zero_iff htri).mpr (fun i => hd (e i))
  refine ⟨r, ?_⟩
  rw [← hmask]
  have hprod : Xᵀ * (P * Pᵀ) * B * (P * Pᵀ) * X = Yᵀ * T * Y := by
    rw [← hpX, ← hBp]
    simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero he ht) he


/-- The determinant polynomial in (12) is nonzero. Instead of extracting a
coefficient via Cauchy--Binet, specialize to a row mask, then rescale it
so that the invertible compression dominates the constant matrix E. -/
theorem slopePolynomial_nonzero {n j : ℕ} (X : Matrix (Fin n) (Fin j) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (E : Matrix (Fin j) (Fin j) ℝ)
    (hX : Function.Injective X.mulVec) (hB : B.IsLowerTriangular)
    (hd : ∀ i, B i i ≠ 0) : slopePolynomial X B E ≠ 0 := by
  obtain ⟨e, he⟩ := ordered_nonzero_minor X hX
  obtain ⟨r, hr⟩ := masked_compression_det X B hB hd e he
  let C := Xᵀ * Matrix.diagonal r * B * Matrix.diagonal r * X
  let f := fun t : ℝ => (t^2 • E + C).det
  have hf : Continuous f := by
    exact (((continuous_id.pow 2).smul continuous_const).add continuous_const).matrix_det
  have hopen : IsOpen {t | f t ≠ 0} := isOpen_ne.preimage hf
  have h0 : (0:ℝ) ∈ {t | f t ≠ 0} := by
    change ((0:ℝ)^2 • E+C).det ≠ 0
    simpa using hr
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hn : f t ≠ 0 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith)
  intro hz
  have hzero := congrArg (MvPolynomial.eval (fun i => t⁻¹*r i)) hz
  rw [slopePolynomial_eval, map_zero] at hzero
  have hdiag : Matrix.diagonal (fun i => t⁻¹*r i) = t⁻¹ • Matrix.diagonal r := by
    ext i l
    by_cases he : i = l <;> simp [he]
  rw [hdiag] at hzero
  have hscale : t^2 • (E + Xᵀ * (t⁻¹ • Matrix.diagonal r) * B *
      (t⁻¹ • Matrix.diagonal r) * X) = t^2 • E + C := by
    simp only [smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have ht' : t^2*(t⁻¹*(t⁻¹)) = 1 := by field_simp [ne_of_gt ht]
    rw [ht', one_smul]
  apply hn
  change (t^2 • E + C).det = 0
  rw [← hscale, Matrix.det_smul, hzero, mul_zero]


/-- Branches choose either a_i or 2/a_i independently. -/
def branchSlopes {n : ℕ} (b : Fin n → Bool) (a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if b i then 2/a i else a i

theorem branchSlopes_continuousOn {n : ℕ} (b : Fin n → Bool) (U : Set (Fin n → ℝ))
    (hU : ∀ x ∈ U, ∀ i, x i ≠ 0) : ContinuousOn (branchSlopes b) U := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : b i = true
  · simp only [branchSlopes, hi, ite_true]
    change ContinuousOn ((fun _ : Fin n → ℝ => (2:ℝ)) / fun x => x i) U
    exact continuousOn_const.div (continuous_apply i).continuousOn (fun x hx => hU x hx i)
  · simpa [branchSlopes, hi] using (continuous_apply i).continuousOn (s := U)

/-- A nonzero polynomial after branch substitution is nonzero in every
nonempty open box (indeed, every nonempty open set). -/
theorem branch_polynomial_choice {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p ≠ 0) (b : Fin n → Bool) (U : Set (Fin n → ℝ))
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, MvPolynomial.eval (branchSlopes b a) p ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.mp ho x hx
  let g := fun i (y : ℝ) => if b i then 2/y else y
  have hgi : ∀ i, Function.Injective (g i) := by
    intro i y z hyz
    by_cases hi : b i = true
    · have he : (2:ℝ)/y = 2/z := by simpa [g,hi] using hyz
      apply inv_injective
      simp only [div_eq_mul_inv] at he
      linarith
    · simpa [g,hi] using hyz
  have hinf : ∀ i, (g i '' u i).Infinite := by
    intro i
    apply Set.Infinite.image (hgi i).injOn
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hu i).1 (x i) (hu i).2
    apply (Set.Ioo_infinite (show x i-ε < x i+ε by linarith)).mono
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  by_contra! hh
  apply hp
  apply MvPolynomial.funext_set (fun i => g i '' u i) hinf (q := 0)
  intro r hr
  have hex : ∀ i, ∃ a ∈ u i, g i a = r i := fun i => hr i (mem_univ i)
  choose a ha he using hex
  have hmem : a ∈ U := hsub (fun i _ => ha i)
  have heq : branchSlopes b a = r := funext he
  simpa [heq] using hh a hmem

/-- Simultaneous branch choices for any finite list of nonzero polynomials,
as required when all branches of (8) are considered at once. -/
theorem simultaneous_branch_choice {n : ℕ} {κ : Type*}
    (p : κ → MvPolynomial (Fin n) ℝ) (hp : ∀ k, p k ≠ 0)
    (b : κ → Fin n → Bool) (t : Finset κ) :
    ∃ a : Fin n → ℝ, (∀ i, a i ∈ Ioo (1:ℝ) 2) ∧
      ∀ k ∈ t, MvPolynomial.eval (branchSlopes (b k) a) (p k) ≠ 0 := by
  classical
  let U : Set (Fin n → ℝ) := univ.pi (fun _ => Ioo (1:ℝ) 2)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hU' : U.Nonempty := ⟨fun _ => 3/2, fun _ _ => by norm_num⟩
  have claim : ∀ s : Finset κ, ∃ W : Set (Fin n → ℝ),
      IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧
      ∀ a ∈ W, ∀ k ∈ s, MvPolynomial.eval (branchSlopes (b k) a) (p k) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨U,hU,hU',Subset.rfl,by simp⟩
    | @insert k s hks ih =>
      obtain ⟨W,hWo,hWne,hWU,hW⟩ := ih
      obtain ⟨a,ha,han⟩ := branch_polynomial_choice (p k) (hp k) (b k) W hWo hWne
      let f := fun x => MvPolynomial.eval (branchSlopes (b k) x) (p k)
      have hc : ContinuousOn f W :=
        (MvPolynomial.continuous_eval (p k)).comp_continuousOn
          (branchSlopes_continuousOn (b k) W (fun x hx i => by
            have hi : x i ∈ Ioo (1:ℝ) 2 := hWU hx i (mem_univ i)
            linarith [hi.1]))
      refine ⟨W ∩ f ⁻¹' {z | z ≠ 0}, hc.isOpen_inter_preimage hWo isOpen_ne,
        ⟨a,ha,han⟩, (inter_subset_left.trans hWU), ?_⟩
      intro x hx l hl
      rcases Finset.mem_insert.mp hl with rfl | hls
      · exact hx.2
      · exact hW x hx.1 l hls
  obtain ⟨W,_,⟨a,ha⟩,hWU,hW⟩ := claim t
  exact ⟨a,fun i => hWU ha i (mem_univ i),hW a ha⟩


/-- Existence of simultaneous initial slopes for all finite contact
lists and all branches, with no bound on the finite skew matrices E. -/
theorem choose_initial_slopes {n : ℕ} {κ : Type*}
    (j : κ → ℕ)
    (X : (k : κ) → Matrix (Fin n) (Fin (j k)) ℝ)
    (B : κ → Matrix (Fin n) (Fin n) ℝ)
    (E : (k : κ) → Matrix (Fin (j k)) (Fin (j k)) ℝ)
    (b : κ → Fin n → Bool) (t : Finset κ)
    (hX : ∀ k, Function.Injective (X k).mulVec)
    (hB : ∀ k, (B k).IsLowerTriangular) (hd : ∀ k i, B k i i ≠ 0) :
    ∃ a : Fin n → ℝ, (∀ i, a i ∈ Ioo (1:ℝ) 2) ∧
      ∀ k ∈ t, let R := Matrix.diagonal (branchSlopes (b k) a)
        (E k + (X k)ᵀ * R * B k * R * X k).det ≠ 0 := by
  obtain ⟨a,ha,h⟩ := simultaneous_branch_choice (fun k => slopePolynomial (X k) (B k) (E k))
    (fun k => slopePolynomial_nonzero (X k) (B k) (E k) (hX k) (hB k) (hd k)) b t
  exact ⟨a,ha,fun k hk => by simpa only [slopePolynomial_eval] using h k hk⟩


/-- For a split limit resolvent, the columns on its kernel are precisely
identity columns in (11). The determinant reduces to the nonzero block. -/
theorem normalized_block_det {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι ι ℝ) (K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    let Z := Matrix.fromBlocks C (0 : Matrix ι κ ℝ) 0 (0 : Matrix κ κ ℝ)
    (1-Z+K*Z).det = (1-C+K.submatrix Sum.inl Sum.inl*C).det := by
  dsimp only
  have h : (1-Matrix.fromBlocks C (0 : Matrix ι κ ℝ) 0 (0 : Matrix κ κ ℝ) +
      K * Matrix.fromBlocks C (0 : Matrix ι κ ℝ) 0 (0 : Matrix κ κ ℝ)) =
      Matrix.fromBlocks (1-C+K.submatrix Sum.inl Sum.inl*C) 0
        (K.submatrix Sum.inr Sum.inl*C) (1 : Matrix κ κ ℝ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- On the invertible block the resolvent multiplication simply turns
(12) into (11), and does not introduce any zero determinant. -/
theorem normalized_resolvent_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C E K : Matrix ι ι ℝ) (hC : (1+E)*C = 1) :
    (1-C+K*C).det = (E+K).det * C.det := by
  have h : 1-C+K*C = (E+K)*C := by
    rw [Matrix.add_mul]
    rw [Matrix.add_mul, Matrix.one_mul] at hC
    rw [← hC]
    abel
  rw [h, Matrix.det_mul]

/-- The right-preconditioned matrix (11) on a split resolvent is nonzero
exactly when the corresponding finite skew-block determinant is nonzero. -/
theorem normalized_split_nonzero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C E : Matrix ι ι ℝ) (K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (hC : (1+E)*C = 1)
    (h : (E+K.submatrix Sum.inl Sum.inl).det ≠ 0) :
    let Z := Matrix.fromBlocks C (0 : Matrix ι κ ℝ) 0 (0 : Matrix κ κ ℝ)
    (1-Z+K*Z).det ≠ 0 := by
  dsimp only
  rw [normalized_block_det, normalized_resolvent_det C E _ hC]
  have hd := congrArg Matrix.det hC
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact mul_ne_zero h (by intro hn; rw [hn,mul_zero] at hd; norm_num at hd)


/-- Nonvanishing of (11) for a split limit resolvent, including a
zero-dimensional nonzero block. -/
theorem normalized_split_slope_nonzero {n j k : ℕ}
    (X : Matrix (Fin n) (Fin j ⊕ Fin k) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (C E : Matrix (Fin j) (Fin j) ℝ)
    (hX : Function.Injective X.mulVec) (hB : B.IsLowerTriangular) (hd : ∀ i, B i i ≠ 0)
    (hC : (1+E)*C = 1) :
    ∃ r : Fin n → ℝ,
      let Z := Matrix.fromBlocks C (0 : Matrix (Fin j) (Fin k) ℝ) 0 (0 : Matrix (Fin k) (Fin k) ℝ)
      let R := Matrix.diagonal r
      (1-Z+(Xᵀ*R*B*R*X)*Z).det ≠ 0 := by
  let X₀ := X.submatrix id Sum.inl
  have hX₀ : Function.Injective X₀.mulVec := by
    intro u v he
    have hh : X.mulVec (Sum.elim u (fun _ => 0)) =
        X.mulVec (Sum.elim v (fun _ => 0)) := by
      ext i
      have he' := congrFun he i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, X₀] at he' ⊢
      exact he'
    funext i
    exact congrFun (hX hh) (Sum.inl i)
  have hp := slopePolynomial_nonzero X₀ B E hX₀ hB hd
  have hex : ∃ r, MvPolynomial.eval r (slopePolynomial X₀ B E) ≠ 0 := by
    by_contra! hh
    apply hp
    exact MvPolynomial.funext (q := 0) (fun r => by simpa using hh r)
  obtain ⟨r,hr⟩ := hex
  rw [slopePolynomial_eval] at hr
  let R := Matrix.diagonal r
  have hsub : (Xᵀ*R*B*R*X).submatrix Sum.inl Sum.inl = X₀ᵀ*R*B*R*X₀ := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl
  refine ⟨r,?_⟩
  apply normalized_split_nonzero C E _ hC
  rw [hsub]
  exact hr


/-- The normalized determinant (11) is itself a polynomial in the
slope variables, even at a singular limit resolvent. -/
def normalizedSlopePolynomial {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Fin n) ι ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix ι ι ℝ) :
    MvPolynomial (Fin n) ℝ :=
  let c : ℝ →+* MvPolynomial (Fin n) ℝ := MvPolynomial.C
  let R := Matrix.diagonal (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)
  (1-Z.map c+((X.map c)ᵀ*R*B.map c*R*X.map c)*Z.map c).det

theorem normalizedSlopePolynomial_eval {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Fin n) ι ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix ι ι ℝ)
    (r : Fin n → ℝ) :
    MvPolynomial.eval r (normalizedSlopePolynomial X B Z) =
      (1-Z+(Xᵀ*Matrix.diagonal r*B*Matrix.diagonal r*X)*Z).det := by
  unfold normalizedSlopePolynomial
  rw [RingHom.map_det]
  congr 1
  change Matrix.map _ (MvPolynomial.eval r) = _
  ext i l
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.map_apply, Finset.sum_mul]

/-- A simultaneous choice for any finite family of split normalized
matrices, including singular Z. -/
theorem choose_split_normalized_slopes {n : ℕ} {κ : Type*}
    (j k : κ → ℕ)
    (X : (i : κ) → Matrix (Fin n) (Fin (j i) ⊕ Fin (k i)) ℝ)
    (B : κ → Matrix (Fin n) (Fin n) ℝ)
    (C E : (i : κ) → Matrix (Fin (j i)) (Fin (j i)) ℝ)
    (b : κ → Fin n → Bool) (t : Finset κ)
    (hX : ∀ i, Function.Injective (X i).mulVec)
    (hB : ∀ i, (B i).IsLowerTriangular) (hd : ∀ i l, B i l l ≠ 0)
    (hC : ∀ i, (1+E i)*C i = 1) :
    ∃ a : Fin n → ℝ, (∀ l, a l ∈ Ioo (1:ℝ) 2) ∧
      ∀ i ∈ t,
        let Z := Matrix.fromBlocks (C i) (0 : Matrix (Fin (j i)) (Fin (k i)) ℝ) 0
          (0 : Matrix (Fin (k i)) (Fin (k i)) ℝ)
        let R := Matrix.diagonal (branchSlopes (b i) a)
        (1-Z+((X i)ᵀ*R*B i*R*X i)*Z).det ≠ 0 := by
  let Z := fun i => Matrix.fromBlocks (C i) (0 : Matrix (Fin (j i)) (Fin (k i)) ℝ) 0
    (0 : Matrix (Fin (k i)) (Fin (k i)) ℝ)
  have hp : ∀ i, normalizedSlopePolynomial (X i) (B i) (Z i) ≠ 0 := by
    intro i h
    obtain ⟨r,hr⟩ := normalized_split_slope_nonzero (X i) (B i) (C i) (E i)
      (hX i) (hB i) (hd i) (hC i)
    have he := congrArg (MvPolynomial.eval r) h
    rw [normalizedSlopePolynomial_eval, map_zero] at he
    exact hr he
  obtain ⟨a,ha,h⟩ := simultaneous_branch_choice
    (fun i => normalizedSlopePolynomial (X i) (B i) (Z i)) hp b t
  exact ⟨a,ha,fun i hi => by simpa only [normalizedSlopePolynomial_eval] using h i hi⟩


/-- Uniform finite simultaneous branch choices on any compact parameter
family of nonzero polynomials, with a positive determinant-product reserve.
Continuity is required only for evaluation at fixed slopes. -/
theorem uniform_branch_choice {n : ℕ} {κ Y : Type*} [TopologicalSpace Y]
    (K : Set Y) (hK : IsCompact K)
    (p : κ → Y → MvPolynomial (Fin n) ℝ) (b : κ → Fin n → Bool)
    (t : Finset κ) (hp : ∀ y ∈ K, ∀ k, p k y ≠ 0)
    (hc : ∀ k r, Continuous (fun y => MvPolynomial.eval r (p k y))) :
    ∃ choices : Finset {a : Fin n → ℝ // ∀ i, a i ∈ Ioo (1:ℝ) 2},
      ∃ δ > 0, ∀ y ∈ K, ∃ a ∈ choices,
        δ < ∏ k ∈ t, |MvPolynomial.eval (branchSlopes (b k) a.val) (p k y)| := by
  classical
  let I := {a : Fin n → ℝ // ∀ i, a i ∈ Ioo (1:ℝ) 2}
  let f : I → Y → ℝ := fun a y =>
    ∏ k ∈ t, |MvPolynomial.eval (branchSlopes (b k) a.val) (p k y)|
  have hf : ∀ a, Continuous (f a) := by
    intro a
    exact continuous_finsetProd _ (fun k _ => (hc k _).abs)
  have hex : ∀ y ∈ K, ∃ a : I, 0 < f a y := by
    intro y hy
    obtain ⟨a,ha,h⟩ := simultaneous_branch_choice (fun k => p k y) (hp y hy) b t
    refine ⟨⟨a,ha⟩,Finset.prod_pos ?_⟩
    intro k hk
    exact abs_pos.mpr (h k hk)
  exact compact_uniform_choice K hK f hf hex


end
end PL

module

public import PolarContactBridge
public import ReserveShortControl
public import ExteriorReserveInside

@[expose] public section

noncomputable section
open Matrix Set Metric
namespace PL

/-- The precise local output needed in D. The chosen global short
extension agrees on the reserve with every controlled flat piece. -/
structure DFlatOutput {n N : ℕ} {X : Polyhedron n} {σ : X.K.faces}
    {axis : Option (Finset (PL.𝔼 X.m))} {st : SkeletonState X N axis}
    (f : MaximalExteriorFamily σ st) (δ C : ℝ)
    (P : PL.𝔼 n → PolarData n N) (numC : ℕ) (rankC : Fin numC → ℕ)
    (domC : Fin numC → Set (PL.𝔼 n))
    (constr : (α : Fin numC) → (x : PL.𝔼 n) → ConstraintData (P x) (rankC α)) where
  a : f.Approx δ
  pieces : Finset (Set (PL.𝔼 n))
  aff : Set (PL.𝔼 n) → (PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N)
  cover : f.D ⊆ ⋃ Q ∈ pieces,Q
  rigid : ∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧ Isometry (aff Q) ∧
    ∀ x ∈ Q ∩ f.D, a.U x = aff Q x
  slope : ∀ Q ∈ pieces, ∀ x ∈ Q ∩ f.D,
    let B : Matrix (Fin N) (Fin n) ℝ :=
      fun r c ↦ ((aff Q).linear (EuclideanSpace.single c 1)).ofLp r
    (∀ v : Fin n → ℝ,
      Real.sqrt (dotProduct (((B-(P x).J)*(P x).T⁻¹).mulVec v)
        (((B-(P x).J)*(P x).T⁻¹).mulVec v)) +
      Real.sqrt (dotProduct (((P x).T⁻¹*(1-(P x).Jᵀ*B)*(P x).T⁻¹).mulVec v)
        (((P x).T⁻¹*(1-(P x).Jᵀ*B)*(P x).T⁻¹).mulVec v)) ≤
          C*Real.sqrt (dotProduct v v)) ∧
    ∀ α : Fin numC, x ∈ domC α →
      let D := 1-(constr α x).Vᵀ*B*(constr α x).L
      IsUnit D ∧ ∀ v : Fin (rankC α) → ℝ,
        dotProduct (((constr α x).H*D⁻¹*(constr α x).H).mulVec v)
          (((constr α x).H*D⁻¹*(constr α x).H).mulVec v) ≤ C^2*dotProduct v v

/-- D's controlled approximants actually exist whenever the flat data are
provided on a fixed neighborhood of the reserve. The small tolerance
for comparison with the strictly short reserve is chosen independently
of the derivative tolerance. -/
theorem exists_DFlatOutput {n N : ℕ} (hn : 0 < n) (hcodim : n < N) (m : ℕ) :
    ∃ (τ₀ γ₀ C : ℝ), 0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C ∧
      ∀ {X : Polyhedron n} {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
        {st : SkeletonState X N axis} (f : MaximalExteriorFamily σ st)
        (K Ω : Set (PL.𝔼 n)) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
        (r : ℝ), 0 < r → (∀ x ∈ f.D, closedBall x r ⊆ K) →
        ContDiffOn ℝ 2 (st.extMap σ) Ω →
        ∀ (P : PL.𝔼 n → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ (st.extMap σ) x (WithLp.toLp 2 v)).ofLp = ((P x).J*(P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀^2*dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ) (domC : Fin numC → Set (PL.𝔼 n))
          (constr : (α : Fin numC) → (x : PL.𝔼 n) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
          ∀ δ > 0, Nonempty (DFlatOutput f δ C P numC rankC domC constr) := by
  classical
  obtain ⟨τ₀,γ₀,C,hτ,hγ,hC,hflat⟩ := lemma1_flat_with_constraints n N m hcodim
  refine ⟨τ₀,γ₀,C,hτ,hγ,hC,?_⟩
  intro X σ axis st f K Ω hK hΩ hKΩ r hr hball hF P hPF hPT numC rankC domC constr
    hclosed hcont hrank hm hγ' δ hδ
  have hs : 0 < 1-f.c^2 := by nlinarith [f.c_nonneg,f.c_lt]
  let e := min ((1-f.c)*r/2) (min (f.κ/2) (δ/2*Real.sqrt (1-f.c^2)))
  have he : 0 < e := lt_min (half_pos (mul_pos (sub_pos.mpr f.c_lt) hr)) (lt_min (half_pos f.κ_pos)
    (mul_pos (half_pos hδ) (Real.sqrt_pos.mpr hs)))
  have he₁ : 2*e ≤ (1-f.c)*r := by have h := min_le_left ((1-f.c)*r/2) (min (f.κ/2) (δ/2*Real.sqrt (1-f.c^2))); dsimp [e]; linarith
  have he₂ : e < f.κ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self f.κ_pos)
  have he₃ : e ≤ δ/2*Real.sqrt (1-f.c^2) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W,pieces,aff,hWcont,hcov,hpiece,hclose,hslope⟩ :=
    hflat K Ω hK hΩ hKΩ (st.extMap σ) hF P hPF hPT numC rankC domC constr hclosed hcont hrank hm hγ' he
  let eqv := Fintype.equivFin pieces
  let Q (i : Fin (Fintype.card pieces)) : Set (PL.𝔼 n) := (eqv.symm i).val
  have hq (i) : Q i ∈ pieces := (eqv.symm i).property
  have hcovQ : K ⊆ ⋃ i,Q i := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨eqv ⟨q,hq⟩,by simpa [Q] using hxq⟩
  have hDK : f.D ⊆ K := fun x hx => hball x hx (mem_closedBall_self hr.le)
  obtain ⟨a,ha,_⟩ := f.approx_of_rigid_neighborhood hn hcodim.le δ r e hr he₁ K hball W hWcont Q
    (fun i => (hpiece _ (hq i)).1) hcovQ
    (fun i x hx y hy => by
      obtain ⟨_,_,hi,he⟩ := hpiece _ (hq i)
      rw [he x hx.1,he y hy.1,← dist_eq_norm,← dist_eq_norm,hi.dist_eq])
    (fun x hx => by rw [← dist_eq_norm]; exact (hclose x (hDK hx)).le) he₂ he₃
  refine ⟨⟨a,pieces,aff,hDK.trans hcov,?_,?_⟩⟩
  · intro q hq
    obtain ⟨hc,hconv,hi,he⟩ := hpiece q hq
    exact ⟨hc,hconv,hi,fun x hx => (ha hx.2).trans (he x hx.1)⟩
  · intro q hq x hx
    exact hslope q hq x ⟨hx.1,hDK hx.2⟩

/-- Once the flat problem has been posed on an open neighborhood of the
admissible set, both the fixed reserve and the controlled approximants
for all positive accuracies can be selected in that neighborhood. -/
theorem exists_DFlatOutput_inside {n N : ℕ} (hn : 0 < n) (hcodim : n < N) (m : ℕ) :
    ∃ (τ₀ γ₀ C : ℝ), 0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C ∧
      ∀ {X : Polyhedron n} {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
        {st : SkeletonState X N axis} (hσ : σ.val ∉ st.S)
        (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
        (Ω : Set (PL.𝔼 n)), IsOpen Ω → st.extAdm σ ⊆ Ω →
        ContDiffOn ℝ 2 (st.extMap σ) Ω →
        ∀ (P : PL.𝔼 n → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ (st.extMap σ) x (WithLp.toLp 2 v)).ofLp = ((P x).J*(P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀^2*dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ) (domC : Fin numC → Set (PL.𝔼 n))
          (constr : (α : Fin numC) → (x : PL.𝔼 n) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
          ∃ f : MaximalExteriorFamily σ st, f.D ⊆ Ω ∧
            ∀ δ > 0, Nonempty (DFlatOutput f δ C P numC rankC domC constr) := by
  obtain ⟨τ₀,γ₀,C,hτ,hγ,hC,hflat⟩ := exists_DFlatOutput hn hcodim m
  refine ⟨τ₀,γ₀,C,hτ,hγ,hC,?_⟩
  intro X σ axis st hσ hbdry Ω hΩ hA hF P hPF hPT numC rankC domC constr
    hcl hcont hrank hm hγ'
  obtain ⟨f,hf⟩ := exists_maximal_exterior_family_inside st σ hσ hbdry Ω hΩ hA
  obtain ⟨r,hr,hrΩ⟩ := f.compact.exists_cthickening_subset_open hΩ hf
  let K := cthickening r f.D
  have hK : IsCompact K := f.compact.cthickening
  have hball (x) (hx : x ∈ f.D) : closedBall x r ⊆ K := by
    intro y hy
    exact mem_cthickening_of_dist_le y x r f.D hx (mem_closedBall.mp hy)
  refine ⟨f,hf,?_⟩
  intro δ hδ
  exact hflat f K Ω hK hΩ hrΩ r hr hball hF P hPF hPT numC rankC domC constr
    hcl hcont hrank hm hγ' δ hδ


end PL

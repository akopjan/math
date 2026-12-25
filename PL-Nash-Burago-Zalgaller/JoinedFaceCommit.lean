module

public import PolyhedralBridge
public import BrehmExtension
public import MaximalCommit
public import JoinCoverage
public import Globalization

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped BigOperators Classical
namespace PL

/-- Two joins carried by the same rigid mark list and exterior isometric piece
are exactly equidistant. No inverse of the contact operator is needed. -/
theorem MarkedJoin.same_support_distance {n N : ℕ} {ι : Type*} [Fintype ι]
    {p : ι → PL.𝔼 n} {q : ι → PL.𝔼 N} {U : PL.𝔼 n → PL.𝔼 N}
    (J L : MarkedJoin p q U)
    (hs : ∀ i, 0 < J.weight (some i) ↔ 0 < L.weight (some i))
    (he : ‖U J.y-U L.y‖ = ‖J.y-L.y‖) :
    ‖J.image-L.image‖ = ‖J.point-L.point‖ := by
  have hcross : ∀ i j, 0 < J.weight i → 0 < L.weight j →
      ‖J.source i-L.source j‖ = ‖J.target i-L.target j‖ := by
    intro i j hi hj
    cases i with
    | none =>
      cases j with
      | none => exact he.symm
      | some j => exact (J.contact j ((hs j).mpr hj)).symm
    | some i =>
      cases j with
      | none => simpa [MarkedJoin.source,MarkedJoin.target,norm_sub_rev] using
          (L.contact i ((hs i).mp hi)).symm
      | some j => exact J.rigid i j hi ((hs j).mpr hj)
  have h := supported_join_identity J.weight L.weight J.source L.source
    J.target L.target J.total L.total J.nonneg L.nonneg J.internal_exact L.internal_exact
  have hzero : (∑ i, ∑ j, J.weight i*L.weight j*
      (‖J.source i-L.source j‖^2-‖J.target i-L.target j‖^2)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    by_cases h₁ : 0 < J.weight i
    · by_cases h₂ : 0 < L.weight j
      · rw [hcross i j h₁ h₂,sub_self,mul_zero]
      · have hz : L.weight j = 0 := le_antisymm (le_of_not_gt h₂) (L.nonneg j)
        simp [hz]
    · have hz : J.weight i = 0 := le_antisymm (le_of_not_gt h₁) (J.nonneg i)
      simp [hz]
  rw [hzero] at h
  change ‖J.point-L.point‖^2-‖J.image-L.image‖^2 = 0 at h
  nlinarith [norm_nonneg (J.point-L.point),norm_nonneg (J.image-L.image)]

/-- A covered simultaneous join of a finite piecewise-isometric exterior
is itself finite piecewise isometric, including the zero-mass boundary.
It is not necessary to triangulate an active cone or invert a matrix on
any of the joined pieces. -/
theorem covered_join_finite_affine {n N : ℕ} (hle : n ≤ N)
    {ι α : Type*} [Fintype ι] [Fintype α]
    (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N)
    (U P : PL.𝔼 n → PL.𝔼 N) (K : Set (PL.𝔼 n))
    (hK : IsClosed K) (hconv : Convex ℝ K) (hP : LipschitzOnWith 1 P K)
    (Q : α → Set (PL.𝔼 n))
    (hQ : ∀ a, ∀ y ∈ Q a, ∀ z ∈ Q a, ‖U y-U z‖ = ‖y-z‖)
    (hrep : ∀ x ∈ K, ∃ J : MarkedJoin p q U,
      J.y ∈ ⋃ a, Q a ∧ J.point = x ∧ J.image = P x) :
    ∃ (C : (α × Finset ι) → Set (PL.𝔼 n))
      (A : (α × Finset ι) → PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N),
        K ⊆ ⋃ a, C a ∧ ∀ a, IsClosed (C a) ∧ Convex ℝ (C a) ∧
          Isometry (A a) ∧ ∀ x ∈ C a, P x = A a x := by
  classical
  let support (J : MarkedJoin p q U) : Finset ι :=
    Finset.univ.filter (fun i => 0 < J.weight (some i))
  let D (a : α × Finset ι) : Set (PL.𝔼 n) :=
    {x ∈ K | ∃ J : MarkedJoin p q U,
      J.y ∈ Q a.1 ∧ support J = a.2 ∧ J.point = x ∧ J.image = P x}
  have hdist (a : α × Finset ι) :
      ∀ x ∈ D a, ∀ y ∈ D a, ‖P x-P y‖ = ‖x-y‖ := by
    rintro x ⟨hx,J,hJ,hsJ,rfl,hPx⟩ y ⟨hy,L,hL,hsL,rfl,hPy⟩
    rw [← hPx, ← hPy]
    apply J.same_support_distance L _ (hQ a.1 J.y hJ L.y hL)
    intro i
    have hh : support J = support L := hsJ.trans hsL.symm
    have hmem : i ∈ support J ↔ i ∈ support L := by rw [hh]
    simpa [support] using hmem
  choose A hA hAeq using fun a => affine_isometry_of_isometric_set hle P (D a) (hdist a)
  let C (a : α × Finset ι) : Set (PL.𝔼 n) := {x ∈ K | P x = A a x}
  refine ⟨C,A,?_,?_⟩
  · intro x hx
    obtain ⟨J,hJ,hpt,him⟩ := hrep x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hJ
    exact mem_iUnion.mpr ⟨(a,support J),hx,hAeq _ x ⟨hx,J,ha,rfl,hpt,him⟩⟩
  · intro a
    refine ⟨hK.isClosed_eq hP.continuousOn (A a).continuous_of_finiteDimensional.continuousOn,?_,
      hA a,fun x hx => hx.2⟩
    apply convexHull_eq_self.mp
    apply Subset.antisymm _ (subset_convexHull ℝ _)
    intro x hx
    obtain ⟨κ,_,w,v,hn,ht,hv,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    exact ⟨hconv.sum_mem (fun j _ => hn j) ht (fun j _ => (hv j).1),
      short_eq_affine_on_combination K hconv P hP (A a) (hA a) w v ht hn
        (fun j => (hv j).1) (fun j => (hv j).2)⟩

/-- Construct the short fold on a covered compact domain directly by
choosing a marked representation. Its value is independent of the choice,
including on the boundary where the exterior mass is zero. -/
theorem covered_join_map {n N : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N) (U : PL.𝔼 n → PL.𝔼 N)
    (K D : Set (PL.𝔼 n))
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hU : LipschitzOnWith 1 U D)
    (hrep : ∀ x ∈ K, ∃ J : MarkedJoin p q U, J.y ∈ D ∧ J.point = x) :
    ∃ W : PL.𝔼 n → PL.𝔼 N, LipschitzOnWith 1 W K ∧
      ∀ J : MarkedJoin p q U, J.y ∈ D → J.point ∈ K → W J.point = J.image := by
  classical
  let W (x : PL.𝔼 n) := if hx : x ∈ K then ((hrep x hx).choose).image else 0
  have hW (x : PL.𝔼 n) (hx : x ∈ K) : W x = ((hrep x hx).choose).image := dif_pos hx
  have hshort (J L : MarkedJoin p q U) (hJ : J.y ∈ D) (hL : L.y ∈ D) :
      ‖J.image-L.image‖ ≤ ‖J.point-L.point‖ :=
    J.short L hmarks (by simpa [dist_eq_norm] using hU.dist_le_mul J.y hJ L.y hL)
  refine ⟨W, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have he := hshort (hrep x hx).choose (hrep y hy).choose
      (hrep x hx).choose_spec.1 (hrep y hy).choose_spec.1
    rw [(hrep x hx).choose_spec.2,(hrep y hy).choose_spec.2,← hW x hx,← hW y hy] at he
    simpa [dist_eq_norm] using he
  · intro J hJ hx
    have h := hshort (hrep J.point hx).choose J (hrep J.point hx).choose_spec.1 hJ
    rw [(hrep J.point hx).choose_spec.2,sub_self,norm_zero,← hW J.point hx] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- The exact conclusion of the hyperplane part of the maximal face step,
derived from coverage and exterior affine pieces, without contact inverses. -/
theorem joined_face_hyperplanes {n N : ℕ} (hle : n ≤ N)
    (X : Polyhedron n) (σ : X.K.faces) (P : C(X, PL.𝔼 N))
    {ι α : Type*} [Fintype ι] [Fintype α]
    (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N)
    (U W : PL.𝔼 n → PL.𝔼 N)
    (hW : LipschitzOnWith 1 W (X.chart σ '' simplex σ.val))
    (hPW : ∀ x : X, x.val ∈ simplex σ.val → P x = W (X.chart σ x.val))
    (Q : α → Set (PL.𝔼 n))
    (hQ : ∀ a, ∀ y ∈ Q a, ∀ z ∈ Q a, ‖U y-U z‖ = ‖y-z‖)
    (hrep : ∀ x ∈ X.chart σ '' simplex σ.val, ∃ J : MarkedJoin p q U,
      J.y ∈ ⋃ a, Q a ∧ J.point = x ∧ J.image = W x) :
    ∃ H : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ),
      ∀ s : H → Bool,
        let C := {x ∈ simplex σ.val | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
        C.Nonempty → ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧
          ∀ x : X, x.val ∈ C → P x = A (X.chart σ x.val) := by
  classical
  have hK := (σ.val.finite_toSet.isCompact_convexHull ℝ).image
    (X.chart σ).continuous_of_finiteDimensional
  have hc := (convex_convexHull ℝ (σ.val : Set (PL.𝔼 X.m))).affine_image (X.chart σ)
  obtain ⟨C,A,hcov,hC⟩ := covered_join_finite_affine hle p q U W _ hK.isClosed hc hW Q hQ hrep
  exact hyperplanes_for_simplex_isom X σ P W hW.continuousOn hPW C A hcov hC

/-- Replace the map on a maximal face only. This is defined before proving
continuity, so the geometric separation can be formulated on this map. -/
def faceReplacement {n N : ℕ} {X : Polyhedron n}
    (P : C(X, PL.𝔼 N)) (σ : X.K.faces) (W : PL.𝔼 n → PL.𝔼 N) (x : X) : PL.𝔼 N :=
  if x.val ∈ simplex σ.val then W (X.chart σ x.val) else P x

/-- Glue the new face to all other faces using only equality on their
intersection. No extension theorem or change on the exterior is required. -/
theorem faceReplacement_continuous {n N : ℕ} {X : Polyhedron n}
    (P : C(X, PL.𝔼 N)) (σ : X.K.faces) (W : PL.𝔼 n → PL.𝔼 N)
    (hW : ContinuousOn W (X.chart σ '' simplex σ.val))
    (hfix : ∀ θ : X.K.faces, θ.val ≠ σ.val → ∀ x : X,
      x.val ∈ simplex σ.val → x.val ∈ simplex θ.val → W (X.chart σ x.val) = P x) :
    Continuous (faceReplacement P σ W) := by
  classical
  let T : Set X := {x | x.val ∈ simplex σ.val}
  let D : Set X := ⋃ θ ∈ {θ ∈ X.K.faces | θ ≠ σ.val}, {x : X | x.val ∈ simplex θ}
  have hT : IsClosed T := (σ.val.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  have hD : IsClosed D := (X.finite.subset (fun _ h => h.1) : {θ ∈ X.K.faces | θ ≠ σ.val}.Finite).isClosed_biUnion
    (fun θ _ => (θ.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val)
  have hTD : T ∪ D = univ := by
    apply Subset.antisymm (subset_univ _)
    intro x _
    obtain ⟨θ,hθ,hx⟩ := mem_iUnion₂.mp x.property
    by_cases he : θ = σ.val
    · left
      change x.val ∈ simplex σ.val
      rw [← he]
      exact hx
    · exact Or.inr (mem_iUnion₂.mpr ⟨θ,⟨hθ,he⟩,hx⟩)
  have hTfun : ContinuousOn (faceReplacement P σ W) T := by
    apply ContinuousOn.congr
      (hW.comp ((X.chart σ).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn
        (fun x hx => mem_image_of_mem _ hx))
    intro x hx
    exact if_pos hx
  have hDfun : ContinuousOn (faceReplacement P σ W) D := by
    apply ContinuousOn.congr P.continuous.continuousOn
    intro x hx
    obtain ⟨θ,hθ,hxθ⟩ := mem_iUnion₂.mp hx
    by_cases h : x.val ∈ simplex σ.val
    · exact (if_pos h).trans (hfix ⟨θ,hθ.1⟩ hθ.2 x h hxθ)
    · exact if_neg h
  rw [← continuousOn_univ,← hTD]
  exact hTfun.union_of_isClosed hDfun hT hD

/-- Final maximal-face assembly from a joined candidate: the geometric
inputs are the candidate on the face, coverage, relative agreement, and
separation on a fixed old injectivity cover. The entire state update is
then proved, including the exact hyperplanes and the embedding clause. -/
theorem maximal_commit_joined_candidate {n N : ℕ} (hle : n ≤ N)
    {X : Polyhedron n} (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces)
    (st : SkeletonState X N (some τ)) (hτnot : τ ∉ st.S)
    (hmax : ∀ θ ∈ X.K.faces, τ ⊆ θ → θ = τ)
    (hbdry : ∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ st.S)
    {β : Type*} (O : β → Set X) (hopen : ∀ i, IsOpen (O i))
    (hcover : (univ : Set X) ⊆ ⋃ i, O i)
    (hold : ∀ i, (O i).InjOn st.P)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ δ > 0, ∀ {ι α : Type*} [Fintype ι] [Fintype α]
      (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N)
      (U W : PL.𝔼 n → PL.𝔼 N)
      (hW : LipschitzOnWith 1 W (X.chart ⟨τ,hτ⟩ '' simplex τ))
      (Q : α → Set (PL.𝔼 n)),
      (∀ a, ∀ y ∈ Q a, ∀ z ∈ Q a, ‖U y-U z‖ = ‖y-z‖) →
      (∀ x ∈ X.chart ⟨τ,hτ⟩ '' simplex τ, ∃ J : MarkedJoin p q U,
        J.y ∈ ⋃ a, Q a ∧ J.point = x ∧ J.image = W x) →
      (∀ θ : X.K.faces, θ.val ≠ τ → ∀ x : X,
        x.val ∈ simplex τ → x.val ∈ simplex θ.val → W (X.chart ⟨τ,hτ⟩ x.val) = st.P x) →
      (∀ x : X, x.val ∈ simplex τ → ‖W (X.chart ⟨τ,hτ⟩ x.val)-st.P x‖ ≤ δ/2) →
      (∀ i (x y : X), x ∈ O i → y ∈ O i →
        (x.val ∈ simplex τ ∨ y.val ∈ simplex τ) →
        faceReplacement st.P ⟨τ,hτ⟩ W x = faceReplacement st.P ⟨τ,hτ⟩ W y → x = y) →
      ∃ st' : SkeletonState X N, st'.S = insert τ st.S ∧
        st'.maxActiveMarks = st.maxActiveMarks ∧ st'.η₀ = st.η₀ ∧
        ‖st'.P-st.P‖ < tol ∧ (IsEmbedding st.P → IsEmbedding st'.P) := by
  classical
  obtain ⟨ε,hε,hrun⟩ : ∃ ε > 0, ∀ P : C(X, PL.𝔼 N),
      (∀ x, dist (P x) (st.P x) < ε) → (∀ i, (O i).InjOn P) →
      IsLocallyInjective P ∧ (IsEmbedding st.P → IsEmbedding P) := by
    by_cases he : IsEmbedding st.P
    · obtain ⟨ε,hε,hE⟩ := embedding_of_close_cover O hopen hcover st.P st.P.continuous he.injective
      exact ⟨ε,hε,fun P hd hi => ⟨local_injection_of_cover O hopen hcover P hi,
        fun _ => hE P P.continuous hd hi⟩⟩
    · exact ⟨1,zero_lt_one,fun P _ hi => ⟨local_injection_of_cover O hopen hcover P hi,
        fun h => (he h).elim⟩⟩
  let δ := min ε tol
  refine ⟨δ,lt_min hε htol,?_⟩
  intro ι α _ _ p q U W hW Q hQ hrep hfix hclose hsep
  let σ : X.K.faces := ⟨τ,hτ⟩
  let P : C(X, PL.𝔼 N) := ⟨faceReplacement st.P σ W,
    faceReplacement_continuous st.P σ W hW.continuousOn hfix⟩
  have hPτ (x : X) (hx : x.val ∈ simplex τ) : P x = W (X.chart σ x.val) := if_pos hx
  have hPold (θ : X.K.faces) (hθ : θ.val ≠ τ) (x : X) (hx : x.val ∈ simplex θ.val) :
      P x = st.P x := by
    by_cases hh : x.val ∈ simplex τ
    · exact (hPτ x hh).trans (hfix θ hθ x hh hx)
    · exact if_neg hh
  have hδpos : 0 < δ := lt_min hε htol
  have hpt (x : X) : ‖P x-st.P x‖ ≤ δ/2 := by
    by_cases hx : x.val ∈ simplex τ
    · rw [hPτ x hx]
      exact hclose x hx
    · change ‖faceReplacement st.P σ W x-st.P x‖ ≤ δ/2
      rw [show faceReplacement st.P σ W x = st.P x from if_neg hx,sub_self,norm_zero]
      positivity
  have hdist (x : X) : dist (P x) (st.P x) < ε := by
    rw [dist_eq_norm]
    exact (hpt x).trans_lt ((by linarith : δ/2 < δ).trans_le (min_le_left _ _))
  have hinj (i : β) : (O i).InjOn P := by
    intro x hx y hy he
    by_cases hh : x.val ∈ simplex τ ∨ y.val ∈ simplex τ
    · exact hsep i x y hx hy hh he
    · push_neg at hh
      exact hold i hx hy (by simpa [P,faceReplacement,σ,hh.1,hh.2] using he)
  obtain ⟨hloc,hemb⟩ := hrun P hdist hinj
  obtain ⟨H,hH⟩ := joined_face_hyperplanes hle X σ P p q U W hW hPτ Q hQ hrep
  have hshort (x y : X) (hx : x.val ∈ simplex τ) (hy : y.val ∈ simplex τ) :
      dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val) := by
    rw [hPτ x hx,hPτ y hy]
    simpa using hW.dist_le_mul _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  obtain ⟨st',hs,hP,hm,hη⟩ := st.commit_maximal_fold τ hτ hτnot hmax hbdry
    P hPold hshort hloc H hH
  refine ⟨st',hs,hm,hη,?_,?_⟩
  · rw [hP]
    have hh : ‖P-st.P‖ ≤ δ/2 := (ContinuousMap.norm_le _ (by positivity)).mpr hpt
    exact hh.trans_lt ((by linarith : δ/2 < δ).trans_le (min_le_right _ _))
  · rw [hP]; exact hemb

/-- Exactly the geometric data which still have to be constructed in §13.
The mark list may be the old marks of the face, reindexed by a finite type.
The state update/proof of piecewise isometry is deliberately not a field. -/
structure MaximalJoinedCandidate {n N : ℕ} {X : Polyhedron n}
    (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces)
    (st : SkeletonState X N (some τ)) (O : X → Set X) (δ : ℝ) where
  numMarks : ℕ
  numPieces : ℕ
  p : Fin numMarks → PL.𝔼 n
  q : Fin numMarks → PL.𝔼 N
  U : PL.𝔼 n → PL.𝔼 N
  W : PL.𝔼 n → PL.𝔼 N
  short : LipschitzOnWith 1 W (X.chart ⟨τ,hτ⟩ '' simplex τ)
  Q : Fin numPieces → Set (PL.𝔼 n)
  rigid : ∀ a, ∀ y ∈ Q a, ∀ z ∈ Q a, ‖U y-U z‖ = ‖y-z‖
  covered : ∀ x ∈ X.chart ⟨τ,hτ⟩ '' simplex τ, ∃ J : MarkedJoin p q U,
    J.y ∈ ⋃ a, Q a ∧ J.point = x ∧ J.image = W x
  fixed : ∀ θ : X.K.faces, θ.val ≠ τ → ∀ x : X,
    x.val ∈ simplex τ → x.val ∈ simplex θ.val → W (X.chart ⟨τ,hτ⟩ x.val) = st.P x
  close : ∀ x : X, x.val ∈ simplex τ → ‖W (X.chart ⟨τ,hτ⟩ x.val)-st.P x‖ ≤ δ/2
  separate : ∀ i (x y : X), x ∈ O i → y ∈ O i →
    (x.val ∈ simplex τ ∨ y.val ∈ simplex τ) →
    faceReplacement st.P ⟨τ,hτ⟩ W x = faceReplacement st.P ⟨τ,hτ⟩ W y → x = y

/-- Once the maximal-face geometric data are constructible at arbitrary
accuracy on one fixed cover, commit the full face using the previous
theorem. It does not consume any additional marks or differential reserve. -/
theorem maximal_commit_of_candidates {n N : ℕ} (hle : n ≤ N)
    {X : Polyhedron n} (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces)
    (st : SkeletonState X N (some τ)) (hτnot : τ ∉ st.S)
    (hmax : ∀ θ ∈ X.K.faces, τ ⊆ θ → θ = τ)
    (hbdry : ∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ st.S)
    (O : X → Set X) (hopen : ∀ i, IsOpen (O i)) (hself : ∀ i, i ∈ O i)
    (hold : ∀ i, (O i).InjOn st.P)
    (hcand : ∀ δ : ℝ, 0 < δ → Nonempty (MaximalJoinedCandidate τ hτ st O δ))
    (tol : ℝ) (htol : 0 < tol) :
    ∃ st' : SkeletonState X N, st'.S = insert τ st.S ∧
      st'.maxActiveMarks = st.maxActiveMarks ∧ st'.η₀ = st.η₀ ∧
      ‖st'.P-st.P‖ < tol ∧ (IsEmbedding st.P → IsEmbedding st'.P) := by
  have hcover : (univ : Set X) ⊆ ⋃ i, O i := fun x _ => mem_iUnion.mpr ⟨x,hself x⟩
  obtain ⟨δ,hδ,hrun⟩ := maximal_commit_joined_candidate hle τ hτ st hτnot hmax hbdry
    O hopen hcover hold tol htol
  obtain ⟨d⟩ := hcand δ hδ
  exact hrun d.p d.q d.U d.W d.short d.Q d.rigid d.covered d.fixed d.close d.separate

end PL

module

public import ExteriorReplacement
public import ExteriorNoncollision

@[expose] public section

/-! Sequences of smooth exterior maps converging to the old one: limits of
admissible points, coverage, values on processed faces. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

section Congr
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
  {p : ι → E} {q : ι → F} {U V : E → F}

/-- A join only sees the value of the exterior map at its own argument. -/
def MarkedJoin.congrMap (J : MarkedJoin p q U) (h : U J.y = V J.y) : MarkedJoin p q V where
  y := J.y
  weight := J.weight
  nonneg := J.nonneg
  total := J.total
  admissible := fun i => h ▸ J.admissible i
  contact := fun i hi => h ▸ J.contact i hi
  rigid := J.rigid

theorem MarkedJoin.congrMap_point (J : MarkedJoin p q U) (h : U J.y = V J.y) :
    (J.congrMap h).point = J.point := by
  simp only [MarkedJoin.point,barycenter,Fintype.sum_option]; rfl

theorem MarkedJoin.congrMap_image (J : MarkedJoin p q U) (h : U J.y = V J.y) :
    (J.congrMap h).image = J.image := by
  simp only [MarkedJoin.image,barycenter,Fintype.sum_option,MarkedJoin.target]
  change J.weight none • V J.y+_ = _
  rw [← h]; rfl

/-- The join consisting of its exterior point only. -/
def MarkedJoin.single (p : ι → E) (q : ι → F) (U : E → F) (y : E)
    (h : ∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) : MarkedJoin p q U where
  y := y
  weight := fun i => i.elim 1 (fun _ => 0)
  nonneg := fun i => by cases i <;> norm_num
  total := by rw [Fintype.sum_option]; simp
  admissible := h
  contact := fun i hi => (lt_irrefl _ hi).elim
  rigid := fun i j hi _ => (lt_irrefl _ hi).elim

theorem MarkedJoin.single_point (y : E) (h : ∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) :
    (MarkedJoin.single p q U y h).point = y := by
  simp [MarkedJoin.single,MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]

theorem MarkedJoin.single_image (y : E) (h : ∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) :
    (MarkedJoin.single p q U y h).image = U y := by
  simp [MarkedJoin.single,MarkedJoin.image,MarkedJoin.target,barycenter,Fintype.sum_option]

end Congr

/-- Smooth exterior maps converging uniformly to the old exterior map of the
face and equal to it outside a compact set away from the processed faces. -/
structure SkeletonState.ExteriorSequence (st : SkeletonState X N) (σ : X.K.faces)
    (V : ℕ → PL.𝔼 n → PL.𝔼 N) (G : Set (PL.𝔼 n)) : Prop where
  compact : IsCompact G
  sub : G ⊆ st.extDom σ
  avoid : ∀ x ∈ simplex σ.val, X.chart σ x ∈ G → ∀ ω ∈ st.S, x ∉ simplex ω
  supp : ∀ m, ∀ y, y ∉ G → V m y = st.extMap σ y
  smooth : ∀ m, ContDiffOn ℝ 2 (V m) (st.extDom σ)
  short : ∀ m, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ st.extDom σ, ∀ y ∈ st.extDom σ,
    dist (V m x) (V m y) ≤ c*dist x y
  imm : ∀ m, ∀ x ∈ st.extDom σ, Function.Injective (fderiv ℝ (V m) x)
  conv : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m y, ‖V m y-st.extMap σ y‖ ≤ ε m

namespace SkeletonState.ExteriorSequence
variable {st : SkeletonState X N} {σ : X.K.faces} {V : ℕ → PL.𝔼 n → PL.𝔼 N} {G : Set (PL.𝔼 n)}

def shift (A : st.ExteriorSequence σ V G) (k : ℕ) :
    st.ExteriorSequence σ (fun m => V (m+k)) G where
  compact := A.compact
  sub := A.sub
  avoid := A.avoid
  supp := fun m => A.supp _
  smooth := fun m => A.smooth _
  short := fun m => A.short _
  imm := fun m => A.imm _
  conv := by
    obtain ⟨ε,hε,h⟩ := A.conv
    exact ⟨fun m => ε (m+k),hε.comp (tendsto_add_atTop_nat k),fun m => h _⟩

theorem extAdm_eq_adm (hσ : σ.val ∉ st.S) : st.extAdm σ = st.adm σ (st.extMap σ) :=
  st.extAdm_eq σ hσ

/-- Compact set containing all the admissible sets. -/
def hull (_ : st.ExteriorSequence σ V G) : Set (PL.𝔼 n) :=
  st.extAdm σ ∪ (G ∩ X.chart σ '' simplex σ.val)

theorem hull_compact (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S) : IsCompact A.hull :=
  (st.extAdm_compact σ hσ).union (A.compact.inter_right
    (((σ.val.finite_toSet.isCompact_convexHull ℝ).image
      (X.chart σ).continuous_of_finiteDimensional).isClosed))

theorem hull_sub (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S) :
    A.hull ⊆ st.extDom σ :=
  union_subset (st.extAdm_sub σ hσ) (inter_subset_left.trans A.sub)

theorem adm_sub_hull (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S) (m : ℕ) :
    st.adm σ (V m) ⊆ A.hull := by
  intro y hy
  by_cases hG : y ∈ G
  · exact Or.inr ⟨hG,hy.2.1⟩
  · left
    rw [extAdm_eq_adm hσ]
    refine ⟨hy.1,hy.2.1,fun i hi => ?_⟩
    have := hy.2.2 i hi
    rw [contactDefect_nonpos_iff] at this ⊢
    rwa [A.supp m y hG] at this

theorem hull_avoid (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S)
    (x : PL.𝔼 X.m) (hx : x ∈ simplex σ.val) (hy : X.chart σ x ∈ A.hull) :
    ∀ ω ∈ st.S, x ∉ simplex ω := by
  rcases hy with h | h
  · exact st.extAdm_disjoint_S σ hσ x hx h
  · exact A.avoid x hx h.1

theorem adm_compact (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S) (m : ℕ) :
    IsCompact (st.adm σ (V m)) := by
  classical
  have hK := A.hull_compact hσ
  have hc : ContinuousOn (V m) A.hull := (A.smooth m).continuousOn.mono (A.hull_sub hσ)
  have h : st.adm σ (V m) = A.hull ∩ ⋂ i ∈ st.faceMarks σ,
      {y ∈ A.hull | y ∈ X.chart σ '' simplex σ.val ∧
        ‖V m y-(st.marks i).q‖ ≤ ‖y-X.chart σ (st.marks i).p‖} := by
    ext y
    constructor
    · intro hy
      refine ⟨A.adm_sub_hull hσ m hy,mem_iInter₂.mpr fun i hi => ?_⟩
      exact ⟨A.adm_sub_hull hσ m hy,hy.2.1,contactDefect_nonpos_iff.mp
        (hy.2.2 i (st.faceMarks_mem σ ⟨i,hi⟩))⟩
    · intro hy
      have hyC : y ∈ X.chart σ '' simplex σ.val := by
        rcases hy.1 with h | h
        · rw [extAdm_eq_adm hσ] at h; exact h.2.1
        · exact h.2
      refine ⟨A.hull_sub hσ hy.1,hyC,fun i hi => contactDefect_nonpos_iff.mpr ?_⟩
      exact ((mem_iInter₂.mp hy.2) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)).2.2
  rw [h]
  apply hK.inter_right
  apply isClosed_biInter
  intro i _
  have hC : IsClosed (X.chart σ '' simplex σ.val) :=
    ((σ.val.finite_toSet.isCompact_convexHull ℝ).image
      (X.chart σ).continuous_of_finiteDimensional).isClosed
  have h1 := hK.isClosed.isClosed_le ((hc.sub continuousOn_const).norm)
    ((continuousOn_id.sub continuousOn_const).norm :
      ContinuousOn (fun y => ‖y-X.chart σ (st.marks i).p‖) A.hull) (g := fun y => ‖y-X.chart σ (st.marks i).p‖)
      (f := fun y => ‖V m y-(st.marks i).q‖)
  convert h1.inter hC using 1
  ext y
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem tendsto_value (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (y : ℕ → PL.𝔼 n) (y₀ : PL.𝔼 n)
    (hy₀ : y₀ ∈ st.extDom σ) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun j => V (k j) (y j)) atTop (𝓝 (st.extMap σ y₀)) := by
  obtain ⟨ε,hε,h⟩ := A.conv
  have hc : ContinuousAt (st.extMap σ) y₀ :=
    (st.extMap_smooth σ hσ).continuousOn.continuousAt ((st.extDom_open σ hσ).mem_nhds hy₀)
  have h1 : Tendsto (fun j => V (k j) (y j)-st.extMap σ (y j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => h _ _) (hε.comp hk)
  have h2 := h1.add (hc.tendsto.comp hy)
  rw [zero_add] at h2
  exact h2.congr fun j => by simp

/-- Admissible points of the new maps accumulate at old admissible points,
and contacts pass to the limit. -/
theorem adm_limit (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (y : ℕ → PL.𝔼 n)
    (hy : ∀ j, y j ∈ st.adm σ (V (k j))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y₀ ∈ st.extAdm σ, Tendsto (y ∘ φ) atTop (𝓝 y₀) ∧
      Tendsto (fun j => V (k (φ j)) (y (φ j))) atTop (𝓝 (st.extMap σ y₀)) ∧
      ∀ᶠ j in atTop, ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (V (k (φ j))) (st.marks i) (y (φ j)) = 0 →
          contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0 := by
  obtain ⟨y₀,hy₀,φ,hφ,hlim⟩ := (A.hull_compact hσ).tendsto_subseq
    (fun j => A.adm_sub_hull hσ _ (hy j))
  have hd := A.hull_sub hσ hy₀
  have hV := A.tendsto_value hσ (k ∘ φ) (hk.comp hφ.tendsto_atTop) (y ∘ φ) y₀ hd hlim
  refine ⟨φ,hφ,y₀,?_,hlim,hV,?_⟩
  · rw [extAdm_eq_adm hσ]
    refine ⟨hd,?_,fun i hi => contactDefect_nonpos_iff.mpr ?_⟩
    · rcases hy₀ with h | h
      · rw [extAdm_eq_adm hσ] at h; exact h.2.1
      · exact h.2
    · exact le_of_tendsto_of_tendsto (hV.sub_const _).norm (hlim.sub_const _).norm
        (Eventually.of_forall fun j => contactDefect_nonpos_iff.mp ((hy (φ j)).2.2 i hi))
  · apply eventually_all.mpr
    intro i
    by_cases h : ‖st.extMap σ y₀-(st.marks i).q‖ = ‖y₀-X.chart σ (st.marks i).p‖
    · exact Eventually.of_forall fun _ _ _ => contactDefect_zero_iff.mpr h
    · have h1 := (hV.sub_const (st.marks i).q).norm.sub (hlim.sub_const (X.chart σ (st.marks i).p)).norm
      filter_upwards [h1.eventually_ne (sub_ne_zero.mpr h)] with j hj _ hc
      exact (hj (sub_eq_zero.mpr (contactDefect_zero_iff.mp hc))).elim

/-- Eventually every admissible point is near an old one with at least the
same active marks. -/
theorem active_near (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ m in atTop, ∀ y ∈ st.adm σ (V m), ∃ z ∈ st.extAdm σ, dist y z < ρ ∧
      ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (V m) (st.marks i) y = 0 →
          contactDefect X σ (st.extMap σ) (st.marks i) z = 0 := by
  by_contra hn
  obtain ⟨k,hk,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push_neg at h
  choose y hy hbad using h
  obtain ⟨φ,_,y₀,hy₀,hlim,_,hact⟩ := A.adm_limit hσ k hk.tendsto_atTop y hy
  obtain ⟨j,h1,h2⟩ := ((hlim.eventually (ball_mem_nhds y₀ hρ)).and hact).exists
  obtain ⟨i,hi,h3,h4⟩ := hbad (φ j) y₀ hy₀ h1
  exact h4 (h2 i hi h3)

end SkeletonState.ExteriorSequence

/-- A join representing a processed point has the old value. -/
theorem SkeletonState.processed_value (st : SkeletonState X N) (σ : X.K.faces)
    (U : PL.𝔼 n → PL.𝔼 N)
    (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) U)
    (x : X) (hx : x.val ∈ simplex σ.val) (hJp : J.point = X.chart σ x.val)
    (h0 : J.weight none = 0) : J.image = st.P x :=
  J.image_at_boundary h0 _ fun i _ => by
    have h := st.P_short σ ⟨(st.marks i.val).p,(st.marks i.val).mem_space⟩ x
      (st.faceMarks_mem σ i) hx
    rw [← st.marks_eq_P,dist_eq_norm,dist_eq_norm] at h
    rw [hJp]; exact h

end PL

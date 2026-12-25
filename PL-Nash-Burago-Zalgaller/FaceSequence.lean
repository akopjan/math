module

public import OpenFaceCoverage
public import ExteriorSequence

@[expose] public section

/-! Sequences of exterior maps on one unprocessed face which need not be
maximal and whose maps need not be smooth: limits of admissible points and
coverage of the face by joins. -/

noncomputable section
open Set Filter Metric Topology Geometry MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Strictly short exterior maps converging uniformly to the old exterior map
of a face, equal to it outside a compact set away from the processed faces. -/
structure SkeletonState.FaceSeq (st : SkeletonState X N) (σ : X.K.faces)
    (V : ℕ → PL.𝔼 n → PL.𝔼 N) (G : Set (PL.𝔼 n)) : Prop where
  compact : IsCompact G
  sub : G ⊆ st.extDom σ
  avoid : ∀ x ∈ simplex σ.val, X.chart σ x ∈ G → ∀ ω ∈ st.S, x ∉ simplex ω
  supp : ∀ m, ∀ y, y ∉ G → V m y = st.extMap σ y
  short : ∀ m, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ st.extDom σ, ∀ y ∈ st.extDom σ,
    dist (V m x) (V m y) ≤ c*dist x y
  conv : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m y, ‖V m y-st.extMap σ y‖ ≤ ε m

theorem continuousOn_of_short {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} {D : Set E}
    (h : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ D, ∀ y ∈ D, dist (f x) (f y) ≤ c*dist x y) :
    ContinuousOn f D := by
  obtain ⟨c,hc,_,hs⟩ := h
  exact (show LipschitzOnWith (⟨c,hc⟩ : NNReal) f D from
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => hs a ha b hb).continuousOn

theorem SkeletonState.extMap_cont (st : SkeletonState X N) (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    ContinuousOn (st.extMap σ) (st.extDom σ) := continuousOn_of_short (st.extMap_strict_short σ hσ)

namespace SkeletonState.FaceSeq
variable {st : SkeletonState X N} {σ : X.K.faces} {V : ℕ → PL.𝔼 n → PL.𝔼 N} {G : Set (PL.𝔼 n)}

theorem cont (A : st.FaceSeq σ V G) (m : ℕ) : ContinuousOn (V m) (st.extDom σ) :=
  continuousOn_of_short (A.short m)

/-- Compact set containing all the admissible sets. -/
def hull (_ : st.FaceSeq σ V G) : Set (PL.𝔼 n) :=
  st.extAdm σ ∪ (G ∩ X.chart σ '' simplex σ.val)

theorem chart_simplex_compact (σ : X.K.faces) : IsCompact (X.chart σ '' simplex σ.val) :=
  (σ.val.finite_toSet.isCompact_convexHull ℝ).image (X.chart σ).continuous_of_finiteDimensional

theorem hull_compact (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S) : IsCompact A.hull :=
  (st.extAdm_compact σ hσ).union (A.compact.inter_right (chart_simplex_compact σ).isClosed)

theorem hull_sub (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S) : A.hull ⊆ st.extDom σ :=
  union_subset (st.extAdm_sub σ hσ) (inter_subset_left.trans A.sub)

theorem hull_face (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S) :
    A.hull ⊆ X.chart σ '' simplex σ.val := by
  rintro y (h | h)
  · rw [st.extAdm_eq σ hσ] at h; exact h.2.1
  · exact h.2

theorem adm_sub_hull (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S) (m : ℕ) :
    st.adm σ (V m) ⊆ A.hull := by
  intro y hy
  by_cases hG : y ∈ G
  · exact Or.inr ⟨hG,hy.2.1⟩
  · left
    rw [st.extAdm_eq σ hσ]
    refine ⟨hy.1,hy.2.1,fun i hi => ?_⟩
    have := hy.2.2 i hi
    rw [contactDefect_nonpos_iff] at this ⊢
    rwa [A.supp m y hG] at this

theorem hull_avoid (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S)
    (x : PL.𝔼 X.m) (hx : x ∈ simplex σ.val) (hy : X.chart σ x ∈ A.hull) :
    ∀ ω ∈ st.S, x ∉ simplex ω := by
  rcases hy with h | h
  · exact st.extAdm_disjoint_S σ hσ x hx h
  · exact A.avoid x hx h.1

theorem adm_compact (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S) (m : ℕ) :
    IsCompact (st.adm σ (V m)) := by
  classical
  have hK := A.hull_compact hσ
  have hc : ContinuousOn (V m) A.hull := (A.cont m).mono (A.hull_sub hσ)
  have h : st.adm σ (V m) = A.hull ∩ ⋂ i ∈ st.faceMarks σ,
      {y ∈ A.hull | ‖V m y-(st.marks i).q‖ ≤ ‖y-X.chart σ (st.marks i).p‖} := by
    ext y
    constructor
    · intro hy
      refine ⟨A.adm_sub_hull hσ m hy,mem_iInter₂.mpr fun i hi => ?_⟩
      exact ⟨A.adm_sub_hull hσ m hy,contactDefect_nonpos_iff.mp
        (hy.2.2 i (st.faceMarks_mem σ ⟨i,hi⟩))⟩
    · intro hy
      refine ⟨A.hull_sub hσ hy.1,A.hull_face hσ hy.1,fun i hi => contactDefect_nonpos_iff.mpr ?_⟩
      exact ((mem_iInter₂.mp hy.2) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)).2
  rw [h]
  apply hK.inter_right
  apply isClosed_biInter
  intro i _
  exact hK.isClosed.isClosed_le ((hc.sub continuousOn_const).norm)
    ((continuousOn_id.sub continuousOn_const).norm)

theorem tendsto_value (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (y : ℕ → PL.𝔼 n) (y₀ : PL.𝔼 n)
    (hy₀ : y₀ ∈ st.extDom σ) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun j => V (k j) (y j)) atTop (𝓝 (st.extMap σ y₀)) := by
  obtain ⟨ε,hε,h⟩ := A.conv
  have hc : ContinuousAt (st.extMap σ) y₀ :=
    (st.extMap_cont σ hσ).continuousAt ((st.extDom_open σ hσ).mem_nhds hy₀)
  have h1 : Tendsto (fun j => V (k j) (y j)-st.extMap σ (y j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => h _ _) (hε.comp hk)
  have h2 := h1.add (hc.tendsto.comp hy)
  rw [zero_add] at h2
  exact h2.congr fun j => by simp

/-- Limits of admissible points are old admissible points, and contacts pass
to the limit. -/
theorem limit_adm (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (y : ℕ → PL.𝔼 n)
    (hy : ∀ j, y j ∈ st.adm σ (V (k j))) (y₀ : PL.𝔼 n) (hlim : Tendsto y atTop (𝓝 y₀)) :
    y₀ ∈ st.extAdm σ ∧ Tendsto (fun j => V (k j) (y j)) atTop (𝓝 (st.extMap σ y₀)) ∧
      ∀ᶠ j in atTop, ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (V (k j)) (st.marks i) (y j) = 0 →
          contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0 := by
  have hy₀ : y₀ ∈ A.hull := (A.hull_compact hσ).isClosed.mem_of_tendsto hlim
    (Eventually.of_forall fun j => A.adm_sub_hull hσ _ (hy j))
  have hd := A.hull_sub hσ hy₀
  have hV := A.tendsto_value hσ k hk y y₀ hd hlim
  refine ⟨?_,hV,?_⟩
  · rw [st.extAdm_eq σ hσ]
    refine ⟨hd,A.hull_face hσ hy₀,fun i hi => contactDefect_nonpos_iff.mpr ?_⟩
    exact le_of_tendsto_of_tendsto (hV.sub_const _).norm (hlim.sub_const _).norm
      (Eventually.of_forall fun j => contactDefect_nonpos_iff.mp ((hy j).2.2 i hi))
  · apply eventually_all.mpr
    intro i
    by_cases h : ‖st.extMap σ y₀-(st.marks i).q‖ = ‖y₀-X.chart σ (st.marks i).p‖
    · exact Eventually.of_forall fun _ _ _ => contactDefect_zero_iff.mpr h
    · have h1 := (hV.sub_const (st.marks i).q).norm.sub (hlim.sub_const (X.chart σ (st.marks i).p)).norm
      filter_upwards [h1.eventually_ne (sub_ne_zero.mpr h)] with j hj _ hc
      exact (hj (sub_eq_zero.mpr (contactDefect_zero_iff.mp hc))).elim

theorem adm_limit (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (y : ℕ → PL.𝔼 n)
    (hy : ∀ j, y j ∈ st.adm σ (V (k j))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y₀ ∈ st.extAdm σ, Tendsto (y ∘ φ) atTop (𝓝 y₀) := by
  obtain ⟨y₀,hy₀,φ,hφ,hlim⟩ := (A.hull_compact hσ).tendsto_subseq
    (fun j => A.adm_sub_hull hσ _ (hy j))
  exact ⟨φ,hφ,y₀,(A.limit_adm hσ (k ∘ φ) (hk.comp hφ.tendsto_atTop) (y ∘ φ) (fun j => hy _) y₀
    hlim).1,hlim⟩

/-- Eventually every admissible point is near an old one with at least the
same active marks. -/
theorem active_near (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ m in atTop, ∀ y ∈ st.adm σ (V m), ∃ z ∈ st.extAdm σ, dist y z < ρ ∧
      ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (V m) (st.marks i) y = 0 →
          contactDefect X σ (st.extMap σ) (st.marks i) z = 0 := by
  by_contra hn
  obtain ⟨k,hk,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push_neg at h
  choose y hy hbad using h
  obtain ⟨φ,hφ,y₀,hy₀,hlim⟩ := A.adm_limit hσ k hk.tendsto_atTop y hy
  obtain ⟨_,_,hact⟩ := A.limit_adm hσ (k ∘ φ) (hk.tendsto_atTop.comp hφ.tendsto_atTop) (y ∘ φ)
    (fun j => hy _) y₀ hlim
  obtain ⟨j,h1,h2⟩ := ((hlim.eventually (ball_mem_nhds y₀ hρ)).and hact).exists
  obtain ⟨i,hi,h3,h4⟩ := hbad (φ j) y₀ hy₀ h1
  exact h4 (h2 i hi h3)

set_option maxHeartbeats 1000000 in
/-- Late maps of the sequence cover the face by joins. The exterior mass
vanishes exactly over the processed points. -/
theorem coverage (A : st.FaceSeq σ V G) (hn : 0 < n) (hle : n ≤ N) (hσ : σ.val ∉ st.S) :
    ∀ᶠ m in atTop, ∀ x ∈ simplex σ.val,
      ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (V m), J.point = X.chart σ x ∧
          J.y ∈ st.extDom σ ∧
          (0 < J.weight none ∧ J.y ∈ st.adm σ (V m) ∧ (∀ ω ∈ st.S, x ∉ simplex ω) ∨
            J.weight none = 0 ∧ ∃ ω ∈ st.S, x ∈ simplex ω) := by
  classical
  let ι := st.faceMarks σ
  let p : ι → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : ι → PL.𝔼 N := fun i => (st.marks i.val).q
  let F := st.extMap σ
  let E := st.extAdm σ
  let C := X.chart σ '' simplex σ.val
  let L := affineSpan ℝ C
  let S₀ := {x ∈ simplex σ.val | ∀ ω ∈ st.S, x ∉ simplex ω}
  let S := X.chart σ '' S₀
  have hE : IsCompact E := st.extAdm_compact σ hσ
  have hDo := st.extDom_open σ hσ
  have hF := st.extMap_cont σ hσ
  have hEC : E ⊆ C := fun y hy => by
    have h : y ∈ st.extAdm σ := hy
    rw [st.extAdm_eq σ hσ] at h; exact h.2.1
  have hCc : IsCompact C := chart_simplex_compact σ
  have hCL : C ⊆ L := subset_affineSpan ℝ _
  have hSL : S ⊆ L := by
    rintro y ⟨x,hx,rfl⟩
    exact hCL (mem_image_of_mem _ hx.1)
  have hpL (i : ι) : p i ∈ L := hCL (mem_image_of_mem _ (st.faceMarks_mem σ i))
  -- the processed part of the face
  let B := X.chart σ '' (simplex σ.val ∩ ⋃ ω ∈ st.S,simplex ω)
  have hB : IsClosed B := by
    refine (IsCompact.image ?_ (X.chart σ).continuous_of_finiteDimensional).isClosed
    refine (σ.val.finite_toSet.isCompact_convexHull ℝ).inter_right ?_
    exact (st.S.isCompact_biUnion fun ω _ => ω.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hBE (y) (hy : y ∈ E) : y ∉ B := by
    rintro ⟨x,⟨hx,hxS⟩,rfl⟩
    obtain ⟨ω,hω,hxω⟩ := mem_iUnion₂.mp hxS
    exact st.extAdm_disjoint_S σ hσ x hx hy ω hω hxω
  let Q : PL.𝔼 n × PL.𝔼 N → Prop := fun z => JoinRegular p q univ (st.okList σ) z ∧
    (z.1 ∈ L → ∀ (r : ℝ) (w : ι → ℝ), 0 < r → (∀ i, 0 ≤ w i) → r+∑ i,w i = 1 →
        (∀ i, 0 < w i → ‖z.2-q i‖ = ‖z.1-p i‖) → r • z.1+∑ i,w i • p i ∈ C → z.1 ∈ C) ∧ z.1 ∉ B
  obtain ⟨δ₁,hδ₁,hQ⟩ := uniform_near_graph E (st.extDom σ) hE hDo (st.extAdm_sub σ hσ) F hF Q
    (fun x hx => by
      have h1 := (isOpen_joinRegular p q univ isOpen_univ (st.okList σ)).mem_nhds
        (st.regular_at_adm σ hσ univ x (mem_univ _) hx)
      have h2 := st.exterior_in_face σ hσ x hx
      have h3 : ∀ᶠ z : PL.𝔼 n × PL.𝔼 N in 𝓝 (x,F x), z.1 ∉ B :=
        continuous_fst.continuousAt.eventually (hB.isOpen_compl.mem_nhds (hBE x hx))
      filter_upwards [h1,h2,h3] with z a b c using ⟨a,b,c⟩)
  obtain ⟨δ₂,hδ₂,hsub⟩ := hE.exists_cthickening_subset_open hDo (st.extAdm_sub σ hσ)
  let δ₀ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  let K := cthickening δ₀ E ∩ L
  have hK : IsCompact K := hE.cthickening.inter_right L.closed_of_finiteDimensional
  have hKD : K ⊆ st.extDom σ := fun y hy =>
    hsub (cthickening_mono (min_le_right _ _) _ hy.1)
  have hEK : E ⊆ K := fun y hy => ⟨self_subset_cthickening _ hy,hCL (hEC hy)⟩
  let O := thickening δ₀ E
  have hO : IsOpen O := isOpen_thickening
  obtain ⟨δ₃,hδ₃,hreg⟩ := uniform_admissible_regular p q (K ∩ C) (hK.inter_right hCc.isClosed) F
    (hF.mono (inter_subset_left.trans hKD)) O hO (st.okList σ) (by
      intro y hy ha
      have hyE : y ∈ st.extAdm σ := by
        rw [st.extAdm_eq σ hσ]
        exact ⟨hKD hy.1,hy.2,fun i hi => contactDefect_nonpos_iff.mpr
          (ha ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)⟩
      exact st.regular_at_adm σ hσ O y (self_subset_thickening hδ₀ _ hyE) hyE)
  -- joins near the old graph
  have hcls : ∀ (V' : PL.𝔼 n → PL.𝔼 N) (J : MarkedJoin p q V'), J.y ∈ K → ‖V' J.y-F J.y‖ < δ₁ →
      ∀ x ∈ simplex σ.val, J.point = X.chart σ x →
      (J.weight none = 0 → ∃ ω ∈ st.S, x ∈ simplex ω) ∧
      (0 < J.weight none → J.y ∈ C ∧ ∀ ω ∈ st.S, x ∉ simplex ω) := by
    intro V' J hJ hV' x hx hJx
    obtain ⟨⟨_,I,hI,hgap,_⟩,h2,h3⟩ := hQ J.y (cthickening_mono (min_le_left _ _) _ hJ.1) (V' J.y) hV'
    have hsum := J.total
    rw [Fintype.sum_option] at hsum
    have hpt : J.weight none • J.y+∑ i,J.weight (some i) • p i = X.chart σ x := by
      rw [← hJx]; simp only [MarkedJoin.point,barycenter,Fintype.sum_option]; rfl
    refine ⟨fun h0 => ?_,fun hpos => ?_⟩
    · by_contra hno
      push_neg at hno
      rw [h0,zero_add] at hsum
      refine hI.2 (fun i => J.weight (some i)) (fun i => J.nonneg _) hsum (fun i hi => ?_)
        ⟨x,⟨hx,hno⟩,?_⟩
      · by_contra hne
        exact (hgap i hi).ne (J.contact i (lt_of_le_of_ne (J.nonneg _) (Ne.symm hne)))
      · rw [← hpt,h0,zero_smul,zero_add]
    · have hy : J.y ∈ C := h2 hJ.2 _ (fun i => J.weight (some i)) hpos (fun i => J.nonneg _) hsum
        (fun i hi => J.contact i hi) (by
          change J.weight none • J.y+∑ i,J.weight (some i) • p i ∈ C
          rw [hpt]; exact mem_image_of_mem _ hx)
      refine ⟨hy,fun ω hω hxω => ?_⟩
      obtain ⟨y,hyσ,hye⟩ := hy
      have hyω : y ∉ simplex ω := fun h => h3 ⟨y,⟨hyσ,mem_iUnion₂.mpr ⟨ω,hω,h⟩⟩,hye⟩
      exact hpos.ne' (st.new_join_zero_mass_on_processed σ V' J x y hx hyσ hJx hye.symm ω hω hxω hyω)
  obtain ⟨β,hβ,hbase⟩ := st.barycenter_perturbation_gap σ hσ
  let b := X.chart σ (faceBarycenter σ.val)
  obtain ⟨hb,hba⟩ := st.barycenter_admissible σ hσ
  have hbS : b ∈ S := mem_image_of_mem _ ⟨hb,st.extAdm_disjoint_S σ hσ _ hb hba⟩
  have hbK : b ∈ K := hEK hba
  have hS : IsPreconnected S :=
    ((st.convex_unprocessed_in_face σ).affine_image (X.chart σ)).isPreconnected
  let δ := min (min δ₁ δ₃) β
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₃) hβ
  obtain ⟨ε,hε,hconv⟩ := A.conv
  filter_upwards [hε.eventually_lt_const (half_pos hδ)] with m hm
  have hVlip : LipschitzOnWith 1 (V m) K := by
    obtain ⟨c,hc0,hc1,hs⟩ := A.short m
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [NNReal.coe_one,one_mul]
    exact (hs x (hKD hx) y (hKD hy)).trans (mul_le_of_le_one_left dist_nonneg hc1.le)
  obtain ⟨U,hU,hUV⟩ := extend_short_on_subset hn hle K (V m) hVlip
  have hUF (y) (hy : y ∈ K) : ‖U y-F y‖ < δ/2 := by
    rw [hUV hy]; exact (hconv m y).trans_lt hm
  have hsumlt (Y : PL.𝔼 N) (y) (hy : y ∈ K) (h : ‖Y-U y‖ < δ/2) : ‖Y-F y‖ < δ := by
    have h1 : Y-F y = (Y-U y)+(U y-F y) := by abel
    rw [h1]
    exact (norm_add_le _ _).trans_lt (by linarith [hUF y hy])
  have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₃' : δ ≤ δ₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hcov := join_coverage_of_regular (Measure.addHaar : Measure (PL.𝔼 n)) p q U hU K hK S hS O hO
    (fun V' J hy hx hρ => ⟨thickening_subset_cthickening _ _ hy,
      J.exterior_mem_affineSubspace L (hSL hx) hpL hρ⟩)
    (st.okList σ) (st.face_marks_short σ) (fun I h => h.1) (fun I h => h.2) (δ/2) (half_pos hδ)
    (by
      intro V' hV' J hJ hJS
      obtain ⟨x,hx,hxe⟩ := hJS
      have h1 := hsumlt _ _ hJ (hV' _ hJ)
      obtain ⟨h2,h3⟩ := hcls V' J hJ (h1.trans_le hδ₁') x hx.1 hxe.symm
      have hpos : 0 < J.weight none := by
        refine lt_of_le_of_ne (J.nonneg none) fun h0 => ?_
        obtain ⟨ω,hω,hxω⟩ := h2 h0.symm
        exact hx.2 ω hω hxω
      exact hreg J.y ⟨hJ,(h3 hpos).1⟩ (V' J.y) (h1.trans_le hδ₃') J.admissible)
    b hbK hbS (δ/2) (half_pos hδ)
    (fun B hB i => (hbase B ((hsumlt B b hbK hB).trans_le (min_le_right _ _)) i).le)
  intro x hx
  have hxc : X.chart σ x ∈ closure S := by
    have hpre : S₀ ⊆ (X.chart σ) ⁻¹' closure S := fun y hy => subset_closure (mem_image_of_mem _ hy)
    exact closure_minimal hpre (isClosed_closure.preimage (X.chart σ).continuous_of_finiteDimensional)
      (st.dense_unprocessed_in_face σ hσ hx)
  obtain ⟨J,hJK,hJx⟩ := hcov _ hxc
  let J' : MarkedJoin p q (V m) := J.congrMap (hUV hJK)
  have hJ'x : J'.point = X.chart σ x := (J.congrMap_point _).trans hJx
  have hJ'K : J'.y ∈ K := hJK
  obtain ⟨h1,h2⟩ := hcls (V m) J' hJ'K
    (((hconv m _).trans_lt hm).trans_le ((half_le_self hδ.le).trans hδ₁')) x hx hJ'x
  refine ⟨J',hJ'x,hKD hJ'K,?_⟩
  rcases (J'.nonneg none).eq_or_lt with h0 | hpos
  · exact Or.inr ⟨h0.symm,h1 h0.symm⟩
  · obtain ⟨h3,h4⟩ := h2 hpos
    exact Or.inl ⟨hpos,⟨hKD hJ'K,h3,fun i hi => contactDefect_nonpos_iff.mpr
      (J'.admissible ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)⟩,h4⟩

end SkeletonState.FaceSeq
end PL

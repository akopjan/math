module

public import FaceNoCollision
public import FaceGluing

@[expose] public section

/-! The joined global map of a compatible family of new exterior maps on all
unprocessed faces. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Properties of one late member of a sequence of new exterior maps. -/
structure SkeletonState.LateFamily (st : SkeletonState X N)
    (V : X.K.faces → PL.𝔼 n → PL.𝔼 N) : Prop where
  short : ∀ σ : X.K.faces, σ.val ∉ st.S → ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ x ∈ st.extDom σ, ∀ y ∈ st.extDom σ, dist (V σ x) (V σ y) ≤ c*dist x y
  compat : ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S → ∀ x, x ∈ simplex σ.val →
    x ∈ simplex θ.val → X.chart σ x ∈ st.extDom σ → X.chart θ x ∈ st.extDom θ →
      V σ (X.chart σ x) = V θ (X.chart θ x)
  compact : ∀ σ : X.K.faces, σ.val ∉ st.S → IsCompact (st.adm σ (V σ))
  active : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ y ∈ st.adm σ (V σ), ∃ z ∈ st.extAdm σ,
    ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
      contactDefect X σ (V σ) (st.marks i) y = 0 →
        contactDefect X σ (st.extMap σ) (st.marks i) z = 0
  avoid : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x ∈ simplex σ.val, X.chart σ x ∈ st.adm σ (V σ) →
    ∀ ω ∈ st.S, x ∉ simplex ω
  bary : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
    contactDefect X σ (V σ) (st.marks i) (X.chart σ (faceBarycenter σ.val)) < 0
  trace : ∀ σ ρ : X.K.faces, σ.val ∉ st.S → ρ.val ∉ st.S → ρ.val ⊆ σ.val → ∀ x ∈ simplex ρ.val,
    (X.chart σ x ∈ st.adm σ (V σ) ↔ X.chart ρ x ∈ st.adm ρ (V ρ))
  strict : ∀ σ ρ : X.K.faces, σ.val ∉ st.S → ρ.val ∉ st.S → ρ.val ⊆ σ.val → ∀ x ∈ simplex ρ.val,
    X.chart σ x ∈ st.adm σ (V σ) → ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
      (st.marks i).p ∉ simplex ρ.val → contactDefect X σ (V σ) (st.marks i) (X.chart σ x) < 0
  cover : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x ∈ simplex σ.val,
    ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (V σ), J.point = X.chart σ x ∧
        J.y ∈ st.extDom σ ∧
        (0 < J.weight none ∧ J.y ∈ st.adm σ (V σ) ∧ (∀ ω ∈ st.S, x ∉ simplex ω) ∨
          J.weight none = 0 ∧ ∃ ω ∈ st.S, x ∈ simplex ω)

namespace SkeletonState
variable {st : SkeletonState X N}

/-- Values of compatible maps and the distances to marks do not depend on the
chart. -/
theorem defect_compat {V : X.K.faces → PL.𝔼 n → PL.𝔼 N}
    (hc : ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S → ∀ x, x ∈ simplex σ.val →
      x ∈ simplex θ.val → X.chart σ x ∈ st.extDom σ → X.chart θ x ∈ st.extDom θ →
        V σ (X.chart σ x) = V θ (X.chart θ x))
    {σ ρ : X.K.faces} (hσ : σ.val ∉ st.S) (hρ : ρ.val ∉ st.S) (hsub : ρ.val ⊆ σ.val)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex ρ.val) (h1 : X.chart σ x ∈ st.extDom σ)
    (h2 : X.chart ρ x ∈ st.extDom ρ) (i : Fin st.numMarks) (hi : (st.marks i).p ∈ simplex ρ.val) :
    contactDefect X ρ (V ρ) (st.marks i) (X.chart ρ x) =
      contactDefect X σ (V σ) (st.marks i) (X.chart σ x) := by
  unfold contactDefect
  rw [hc σ ρ hσ hρ x (simplex_mono hsub hx) hx h1 h2,dist_eq_norm (X.chart ρ x),
    dist_eq_norm (X.chart σ x),X.chart_dist_sub hsub hx hi]

set_option maxHeartbeats 1000000 in
/-- Late admissible sets have consistent traces on subfaces, and marks outside
the subface are inactive there. -/
theorem MultiSeq.late_trace {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) (σ ρ : X.K.faces) (hσ : σ.val ∉ st.S)
    (hρ : ρ.val ∉ st.S) (hsub : ρ.val ⊆ σ.val) :
    ∀ᶠ m in atTop, ∀ x ∈ simplex ρ.val,
      (X.chart σ x ∈ st.adm σ (V m σ) ↔ X.chart ρ x ∈ st.adm ρ (V m ρ)) ∧
      (X.chart σ x ∈ st.adm σ (V m σ) → ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        (st.marks i).p ∉ simplex ρ.val → contactDefect X σ (V m σ) (st.marks i) (X.chart σ x) < 0) := by
  classical
  -- behaviour near a limiting admissible point
  have key : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (x : ℕ → PL.𝔼 X.m) (x₀ : PL.𝔼 X.m),
      (∀ j, x j ∈ simplex ρ.val) → x₀ ∈ simplex ρ.val → Tendsto x atTop (𝓝 x₀) →
      X.chart σ x₀ ∈ st.extAdm σ → ∀ᶠ j in atTop,
        (X.chart σ (x j) ∈ st.adm σ (V (k j) σ) ↔ X.chart ρ (x j) ∈ st.adm ρ (V (k j) ρ)) ∧
        (∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val → (st.marks i).p ∉ simplex ρ.val →
          contactDefect X σ (V (k j) σ) (st.marks i) (X.chart σ (x j)) < 0) := by
    intro k hk x x₀ hx hx₀ hlim ha
    have hσl : Tendsto (fun j => X.chart σ (x j)) atTop (𝓝 (X.chart σ x₀)) :=
      ((X.chart_continuous σ).tendsto x₀).comp hlim
    have hρl : Tendsto (fun j => X.chart ρ (x j)) atTop (𝓝 (X.chart ρ x₀)) :=
      ((X.chart_continuous ρ).tendsto x₀).comp hlim
    have hd := st.extAdm_sub σ hσ ha
    have hd' := st.extAdm_sub ρ hρ ((st.adm_face_trace σ ρ hσ hsub x₀ hx₀).mp ha)
    have hVl := (A.face σ hσ).tendsto_value hσ k hk _ _ hd hσl
    have hst : ∀ᶠ j in atTop, ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        (st.marks i).p ∉ simplex ρ.val →
          contactDefect X σ (V (k j) σ) (st.marks i) (X.chart σ (x j)) < 0 := by
      apply eventually_all.mpr
      intro i
      by_cases hi : (st.marks i).p ∈ simplex σ.val ∧ (st.marks i).p ∉ simplex ρ.val
      · have h1 := contactDefect_neg_iff.mp (st.active_in_min_face σ ρ hσ hsub x₀ hx₀ ha i hi.1 hi.2)
        have h2 := (hVl.sub_const (st.marks i).q).norm.sub
          (hσl.sub_const (X.chart σ (st.marks i).p)).norm
        filter_upwards [h2.eventually_lt_const (sub_neg.mpr h1)] with j hj _ _
        exact contactDefect_neg_iff.mpr (sub_neg.mp hj)
      · exact Eventually.of_forall fun j h1 h2 => (hi ⟨h1,h2⟩).elim
    filter_upwards [hσl.eventually ((st.extDom_open σ hσ).mem_nhds hd),
      hρl.eventually ((st.extDom_open ρ hρ).mem_nhds hd'),hst] with j h1 h2 h3
    refine ⟨⟨fun h => ⟨h2,mem_image_of_mem _ (hx j),fun i hi => ?_⟩,
      fun h => ⟨h1,mem_image_of_mem _ (simplex_mono hsub (hx j)),fun i hi => ?_⟩⟩,h3⟩
    · rw [defect_compat (A.compat (k j)) hσ hρ hsub (hx j) h1 h2 i hi]
      exact h.2.2 i (simplex_mono hsub hi)
    · by_cases hi' : (st.marks i).p ∈ simplex ρ.val
      · rw [← defect_compat (A.compat (k j)) hσ hρ hsub (hx j) h1 h2 i hi']
        exact h.2.2 i hi'
      · exact (h3 i hi hi').le
  by_contra hn
  obtain ⟨k,hk,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  simp only [not_forall] at h
  choose x hx hbad using h
  have hk' := hk.tendsto_atTop
  -- one of the two points is admissible
  have hor (j) : X.chart σ (x j) ∈ st.adm σ (V (k j) σ) ∨ X.chart ρ (x j) ∈ st.adm ρ (V (k j) ρ) := by
    by_contra hh
    rw [not_or] at hh
    exact hbad j ⟨⟨fun h => (hh.1 h).elim,fun h => (hh.2 h).elim⟩,fun h => (hh.1 h).elim⟩
  have hcp : IsCompact (simplex ρ.val) := ρ.val.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨x₀,hx₀,φ,hφ,hlim⟩ := hcp.tendsto_subseq hx
  have hφ' := hφ.tendsto_atTop
  have hadm : X.chart σ x₀ ∈ st.extAdm σ := by
    have hf : (∃ᶠ j in atTop, X.chart σ (x (φ j)) ∈ st.adm σ (V (k (φ j)) σ)) ∨
        ∃ᶠ j in atTop, X.chart ρ (x (φ j)) ∈ st.adm ρ (V (k (φ j)) ρ) := by
      rw [← frequently_or_distrib]
      exact (Eventually.of_forall fun j => hor (φ j)).frequently
    rcases hf with hf | hf
    · obtain ⟨ψ,hψ,h⟩ := extraction_of_frequently_atTop hf
      exact ((A.face σ hσ).limit_adm hσ (k ∘ φ ∘ ψ) (hk'.comp (hφ'.comp hψ.tendsto_atTop))
        (fun j => X.chart σ (x (φ (ψ j)))) h _
        (((X.chart_continuous σ).tendsto x₀).comp (hlim.comp hψ.tendsto_atTop))).1
    · obtain ⟨ψ,hψ,h⟩ := extraction_of_frequently_atTop hf
      exact (st.adm_face_trace σ ρ hσ hsub x₀ hx₀).mpr ((A.face ρ hρ).limit_adm hρ (k ∘ φ ∘ ψ)
        (hk'.comp (hφ'.comp hψ.tendsto_atTop)) (fun j => X.chart ρ (x (φ (ψ j)))) h _
        (((X.chart_continuous ρ).tendsto x₀).comp (hlim.comp hψ.tendsto_atTop))).1
  obtain ⟨j,h1,h2⟩ := (key (k ∘ φ) (hk'.comp hφ') (x ∘ φ) x₀ (fun j => hx _) hx₀ hlim hadm).exists
  exact hbad (φ j) ⟨h1,fun _ => h2⟩

/-- Late members have all properties of a family of new exterior maps. -/
theorem MultiSeq.late {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N} {G : X.K.faces → Set (PL.𝔼 n)}
    (A : st.MultiSeq V G) (hn : 0 < n) (hle : n ≤ N) : ∀ᶠ m in atTop, st.LateFamily (V m) := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  have h1 : ∀ᶠ m in atTop, ∀ σ : X.K.faces, σ.val ∉ st.S →
      (∀ y ∈ st.adm σ (V m σ), ∃ z ∈ st.extAdm σ, dist y z < 1 ∧
        ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
          contactDefect X σ (V m σ) (st.marks i) y = 0 →
            contactDefect X σ (st.extMap σ) (st.marks i) z = 0) ∧
      (∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (V m σ) (st.marks i) (X.chart σ (faceBarycenter σ.val)) < 0) ∧
      (∀ x ∈ simplex σ.val, ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (V m σ), J.point = X.chart σ x ∧
          J.y ∈ st.extDom σ ∧
          (0 < J.weight none ∧ J.y ∈ st.adm σ (V m σ) ∧ (∀ ω ∈ st.S, x ∉ simplex ω) ∨
            J.weight none = 0 ∧ ∃ ω ∈ st.S, x ∈ simplex ω)) := by
    apply eventually_all.mpr
    intro σ
    by_cases hσ : σ.val ∈ st.S
    · exact Eventually.of_forall fun _ h => (h hσ).elim
    · have B := A.face σ hσ
      obtain ⟨β,hβ,hbar⟩ := st.barycenter_perturbation_gap σ hσ
      obtain ⟨ε,hε,hconv⟩ := B.conv
      filter_upwards [B.active_near hσ 1 one_pos,B.coverage hn hle hσ,hε.eventually_lt_const hβ]
        with m h1 h2 h3 _
      exact ⟨h1,fun i hi => contactDefect_neg_iff.mpr
        (hbar _ ((hconv m _).trans_lt h3) ⟨i,mem_faceMarks hi⟩),h2⟩
  have h2 : ∀ᶠ m in atTop, ∀ σ ρ : X.K.faces, σ.val ∉ st.S → ρ.val ∉ st.S → ρ.val ⊆ σ.val →
      ∀ x ∈ simplex ρ.val,
      (X.chart σ x ∈ st.adm σ (V m σ) ↔ X.chart ρ x ∈ st.adm ρ (V m ρ)) ∧
      (X.chart σ x ∈ st.adm σ (V m σ) → ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        (st.marks i).p ∉ simplex ρ.val →
          contactDefect X σ (V m σ) (st.marks i) (X.chart σ x) < 0) := by
    apply eventually_all.mpr
    intro σ
    apply eventually_all.mpr
    intro ρ
    by_cases h : σ.val ∉ st.S ∧ ρ.val ∉ st.S ∧ ρ.val ⊆ σ.val
    · filter_upwards [A.late_trace σ ρ h.1 h.2.1 h.2.2] with m hm _ _ _
      exact hm
    · exact Eventually.of_forall fun _ a b c => (h ⟨a,b,c⟩).elim
  filter_upwards [h1,h2] with m h1 h2
  exact {
    short := fun σ hσ => (A.face σ hσ).short m
    compat := A.compat m
    compact := fun σ hσ => (A.face σ hσ).adm_compact hσ m
    active := fun σ hσ y hy => by
      obtain ⟨z,hz,_,h⟩ := (h1 σ hσ).1 y hy
      exact ⟨z,hz,h⟩
    avoid := fun σ hσ x hx hy => (A.face σ hσ).hull_avoid hσ x hx ((A.face σ hσ).adm_sub_hull hσ m hy)
    bary := fun σ hσ => (h1 σ hσ).2.1
    trace := fun σ ρ hσ hρ hs x hx => (h2 σ ρ hσ hρ hs x hx).1
    strict := fun σ ρ hσ hρ hs x hx => (h2 σ ρ hσ hρ hs x hx).2
    cover := fun σ hσ => (h1 σ hσ).2.2 }

namespace LateFamily
variable {V : X.K.faces → PL.𝔼 n → PL.𝔼 N}

set_option maxHeartbeats 1000000 in
/-- A join of positive mass over a point of a subface is a join there. -/
theorem restrict (H : st.LateFamily V) (σ ρ : X.K.faces) (hσ : σ.val ∉ st.S) (hρ : ρ.val ∉ st.S)
    (hsub : ρ.val ⊆ σ.val) (x : PL.𝔼 X.m) (hx : x ∈ simplex ρ.val)
    (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (V σ)) (hJ : J.y ∈ st.adm σ (V σ))
    (hJw : 0 < J.weight none) (hJx : J.point = X.chart σ x) :
    ∃ K : MarkedJoin (fun i : st.faceMarks ρ => X.chart ρ (st.marks i.val).p)
      (fun i : st.faceMarks ρ => (st.marks i.val).q) (V ρ), K.y ∈ st.adm ρ (V ρ) ∧
        0 < K.weight none ∧ K.point = X.chart ρ x ∧ K.image = J.image := by
  classical
  obtain ⟨y,hy,hyJ⟩ := hJ.2.1
  let p' : Option (st.faceMarks σ) → PL.𝔼 X.m := fun i => i.elim y fun i => (st.marks i.val).p
  have hp' (i) : p' i ∈ simplex σ.val := by
    cases i with
    | none => exact hy
    | some i => exact st.faceMarks_mem σ i
  have hxs := simplex_mono hsub hx
  have hxc := X.comb_eq σ p' J.weight J.nonneg J.total hp' x hxs (by
    rw [← hJx,Fintype.sum_option]
    simp only [MarkedJoin.point,barycenter,Fintype.sum_option,p',Option.elim]
    rw [hyJ]; rfl)
  have hface (i) (hi : 0 < J.weight i) : p' i ∈ simplex ρ.val :=
    positive_weight_mem_face σ.val ρ.val (X.K.indep σ.property) hsub p' J.weight J.nonneg J.total hp'
      (by rw [← hxc]; exact hx) i hi
  have hyρ : y ∈ simplex ρ.val := hface none hJw
  have hyσa : X.chart σ y ∈ st.adm σ (V σ) := by rw [hyJ]; exact hJ
  have hya := (H.trace σ ρ hσ hρ hsub y hyρ).mp hyσa
  have hval := H.compat σ ρ hσ hρ y hy hyρ hyσa.1 hya.1
  let e : st.faceMarks ρ → st.faceMarks σ := fun i =>
    ⟨i.val,mem_faceMarks (simplex_mono hsub (st.faceMarks_mem ρ i))⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg (fun z => z.val) h)
  have hz (i) (hi : i ∉ Set.range e) : J.weight (some i) = 0 := by
    by_contra hne
    have := hface (some i) (lt_of_le_of_ne (J.nonneg _) (Ne.symm hne))
    exact hi ⟨⟨i.val,mem_faceMarks this⟩,rfl⟩
  have hsum {M : Type} [AddCommGroup M] [Module ℝ M] (f : Fin st.numMarks → M) :
      ∑ i : st.faceMarks ρ,J.weight (some (e i)) • f i.val =
        ∑ i : st.faceMarks σ,J.weight (some i) • f i.val :=
    Fintype.sum_of_injective e he _ _ (fun i hi => by rw [hz i hi,zero_smul]) (fun i => rfl)
  have htot : J.weight none+∑ i : st.faceMarks ρ,J.weight (some (e i)) = 1 := by
    have h := hsum (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at h
    rw [h,← Fintype.sum_option]; exact J.total
  have hdist (a b) (ha : a ∈ simplex ρ.val) (hb : b ∈ simplex ρ.val) := X.chart_dist_sub hsub ha hb
  let K : MarkedJoin (fun i : st.faceMarks ρ => X.chart ρ (st.marks i.val).p)
      (fun i : st.faceMarks ρ => (st.marks i.val).q) (V ρ) := {
    y := X.chart ρ y
    weight := fun i => i.elim (J.weight none) fun i => J.weight (some (e i))
    nonneg := fun i => by cases i <;> exact J.nonneg _
    total := by rw [Fintype.sum_option]; exact htot
    admissible := fun i => by
      rw [← hval,hdist _ _ hyρ (st.faceMarks_mem ρ i),hyJ]; exact J.admissible (e i)
    contact := fun i hi => by
      rw [← hval,hdist _ _ hyρ (st.faceMarks_mem ρ i),hyJ]; exact J.contact (e i) hi
    rigid := fun i j hi hj => by
      rw [hdist _ _ (st.faceMarks_mem ρ i) (st.faceMarks_mem ρ j)]
      exact J.rigid (e i) (e j) hi hj }
  refine ⟨K,hya,hJw,?_,?_⟩
  · have hxc' : x = J.weight none • y+∑ i : st.faceMarks ρ,J.weight (some (e i)) • (st.marks i.val).p := by
      rw [hsum (fun i => (st.marks i).p),hxc,Fintype.sum_option]; rfl
    let q' : Option (st.faceMarks ρ) → PL.𝔼 X.m := fun i => i.elim y fun i => (st.marks i.val).p
    have h1 := Finset.map_affineCombination (s := Finset.univ) q' K.weight K.total (X.chart ρ)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ K.total,
      Finset.affineCombination_eq_linear_combination _ _ _ K.total,Fintype.sum_option] at h1
    rw [hxc']
    refine Eq.trans ?_ h1.symm
    simp only [MarkedJoin.point,barycenter,Fintype.sum_option]
    rfl
  · have h1 := hsum (fun i => (st.marks i).q)
    simp only [MarkedJoin.image,barycenter,Fintype.sum_option]
    change J.weight none • V ρ (X.chart ρ y)+∑ i : st.faceMarks ρ,J.weight (some (e i)) • (st.marks i.val).q
      = J.weight none • V σ J.y+∑ i : st.faceMarks σ,J.weight (some i) • (st.marks i.val).q
    rw [h1,← hval,hyJ]

/-- The value of a join of positive mass does not depend on the face. -/
theorem rep_unique (H : st.LateFamily V) {R R' : PL.𝔼 N} {x : X} (h : st.RepAt V R x)
    (h' : st.RepAt V R' x) : R = R' := by
  obtain ⟨σ,hσ,hx,J,hJ,hJw,hJx,rfl⟩ := h
  obtain ⟨θ,hθ,hx',K,hK,hKw,hKx,rfl⟩ := h'
  obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face σ θ x.val hx hx'
  have hxρ := h3 _ hx hx'
  -- the point is not processed
  have hρ : ρ.val ∉ st.S := by
    intro hS
    obtain ⟨L,hLx,hLd,h | h⟩ := H.cover σ hσ x.val hx
    · exact h.2.2 _ hS hxρ
    · obtain ⟨c,hc0,hc1,hs⟩ := H.short σ hσ
      have hsh : ‖V σ J.y-V σ L.y‖ ≤ c*‖J.y-L.y‖ := by
        have := hs _ hJ.1 _ hLd; rwa [dist_eq_norm,dist_eq_norm] at this
      obtain ⟨y,hy,hyJ⟩ := hJ.2.1
      have hyS := H.avoid σ hσ y hy (by rw [hyJ]; exact hJ)
      have := st.new_join_zero_mass_on_processed σ (V σ) J x.val y hx hy hJx hyJ.symm ρ.val hS hxρ
        (hyS _ hS)
      exact hJw.ne' this
  obtain ⟨J',hJ',hJw',hJx',hJi⟩ := H.restrict σ ρ hσ hρ h1 x.val hxρ J hJ hJw hJx
  obtain ⟨K',hK',hKw',hKx',hKi⟩ := H.restrict θ ρ hθ hρ h2 x.val hxρ K hK hKw hKx
  obtain ⟨c,hc0,hc1,hs⟩ := H.short ρ hρ
  have hsh : ‖V ρ J'.y-V ρ K'.y‖ ≤ ‖J'.y-K'.y‖ := by
    have := hs _ hJ'.1 _ hK'.1
    rw [dist_eq_norm,dist_eq_norm] at this
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  have := J'.short K' (st.face_marks_short ρ) hsh
  rw [hJx',hKx',sub_self,norm_zero] at this
  rw [← hJi,← hKi]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem not_processed (H : st.LateFamily V) {R : PL.𝔼 N} {x : X} (h : st.RepAt V R x) :
    ∀ ω ∈ st.S, x.val ∉ simplex ω := by
  obtain ⟨σ,hσ,hx,J,hJ,hJw,hJx,rfl⟩ := h
  intro ω hω hxω
  obtain ⟨y,hy,hyJ⟩ := hJ.2.1
  have hyS := H.avoid σ hσ y hy (by rw [hyJ]; exact hJ)
  exact hJw.ne' (st.new_join_zero_mass_on_processed σ (V σ) J x.val y hx hy hJx hyJ.symm ω hω hxω
    (hyS _ hω))

set_option maxHeartbeats 1000000 in
/-- The joined global map. -/
theorem exists_map (H : st.LateFamily V) : ∃ P : C(X,PL.𝔼 N),
    (∀ σ : X.K.faces, ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
      dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val)) ∧
    (∀ x : X, (∃ ω ∈ st.S, x.val ∈ simplex ω) → P x = st.P x) ∧
    (∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x : X, x.val ∈ simplex σ.val →
      ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (V σ), J.point = X.chart σ x.val ∧
          J.y ∈ st.extDom σ ∧ J.image = P x ∧
          (0 < J.weight none ∧ J.y ∈ st.adm σ (V σ) ∧ (∀ ω ∈ st.S, x.val ∉ simplex ω) ∨
            J.weight none = 0 ∧ ∃ ω ∈ st.S, x.val ∈ simplex ω)) := by
  classical
  choose J hJx hJd hJc using fun (a : {σ : X.K.faces // σ.val ∉ st.S}) (x : simplex a.val.val) =>
    H.cover a.val a.property x.val x.property
  let old (x : PL.𝔼 X.m) : PL.𝔼 N := if h : x ∈ X.K.space then st.P ⟨x,h⟩ else 0
  have hold (x : X) : old x.val = st.P x := dif_pos x.property
  let f (σ : X.K.faces) (x : PL.𝔼 X.m) : PL.𝔼 N :=
    if h : σ.val ∉ st.S then (if hx : x ∈ simplex σ.val then (J ⟨σ,h⟩ ⟨x,hx⟩).image else 0) else old x
  have hsp (σ : X.K.faces) {x} (hx : x ∈ simplex σ.val) : x ∈ X.K.space :=
    X.K.convexHull_subset_space σ.property hx
  have hfn (σ : X.K.faces) (h : σ.val ∉ st.S) (x) (hx : x ∈ simplex σ.val) :
      f σ x = (J ⟨σ,h⟩ ⟨x,hx⟩).image := by
    simp only [f,dif_pos h,dif_pos hx]
  have hfo (σ : X.K.faces) (h : σ.val ∈ st.S) (x) : f σ x = old x := by
    simp only [f,dif_neg (not_not.mpr h)]
  have hproc (σ : X.K.faces) (x) (hx : x ∈ simplex σ.val) (hω : ∃ ω ∈ st.S, x ∈ simplex ω) :
      f σ x = old x := by
    by_cases h : σ.val ∈ st.S
    · exact hfo σ h x
    · rw [hfn σ h x hx]
      rcases hJc ⟨σ,h⟩ ⟨x,hx⟩ with h1 | h1
      · obtain ⟨ω,hω,hxω⟩ := hω
        exact (h1.2.2 ω hω hxω).elim
      · rw [st.processed_value σ (V σ) (J ⟨σ,h⟩ ⟨x,hx⟩) ⟨x,hsp σ hx⟩ hx (hJx ⟨σ,h⟩ ⟨x,hx⟩) h1.1]
        exact (hold ⟨x,hsp σ hx⟩).symm
  have hnew (σ : X.K.faces) (h : σ.val ∉ st.S) (x : X) (hx : x.val ∈ simplex σ.val)
      (hω : ¬∃ ω ∈ st.S, x.val ∈ simplex ω) : st.RepAt V (f σ x.val) x := by
    rcases hJc ⟨σ,h⟩ ⟨x.val,hx⟩ with h1 | h1
    · exact ⟨σ,h,hx,J ⟨σ,h⟩ ⟨x.val,hx⟩,h1.2.1,h1.1,hJx ⟨σ,h⟩ ⟨x.val,hx⟩,(hfn σ h x.val hx).symm⟩
    · exact (hω h1.2).elim
  obtain ⟨P,hP,hPs⟩ := X.glue_short_faces f (fun σ x hx y hy => by
      by_cases h : σ.val ∈ st.S
      · rw [hfo σ h,hfo σ h]
        have := st.P_short σ ⟨x,hsp σ hx⟩ ⟨y,hsp σ hy⟩ hx hy
        rw [← hold,← hold] at this
        exact this
      · rw [hfn σ h x hx,hfn σ h y hy]
        obtain ⟨c,hc0,hc1,hs⟩ := H.short σ h
        have hsh : ‖V σ (J ⟨σ,h⟩ ⟨x,hx⟩).y-V σ (J ⟨σ,h⟩ ⟨y,hy⟩).y‖ ≤
            ‖(J ⟨σ,h⟩ ⟨x,hx⟩).y-(J ⟨σ,h⟩ ⟨y,hy⟩).y‖ := by
          have := hs _ (hJd ⟨σ,h⟩ ⟨x,hx⟩) _ (hJd ⟨σ,h⟩ ⟨y,hy⟩)
          rw [dist_eq_norm,dist_eq_norm] at this
          exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
        have := (J ⟨σ,h⟩ ⟨x,hx⟩).short (J ⟨σ,h⟩ ⟨y,hy⟩) (st.face_marks_short σ) hsh
        rw [hJx,hJx] at this
        rw [dist_eq_norm,dist_eq_norm]
        exact this) (fun σ θ x hx => by
      by_cases hω : ∃ ω ∈ st.S, x ∈ simplex ω
      · rw [hproc σ x hx.1 hω,hproc θ x hx.2 hω]
      · have hσ : σ.val ∉ st.S := fun h => hω ⟨_,h,hx.1⟩
        have hθ : θ.val ∉ st.S := fun h => hω ⟨_,h,hx.2⟩
        exact H.rep_unique (hnew σ hσ ⟨x,hsp σ hx.1⟩ hx.1 hω) (hnew θ hθ ⟨x,hsp σ hx.1⟩ hx.2 hω))
  refine ⟨P,hPs,fun x hω => ?_,fun σ hσ x hx => ?_⟩
  · obtain ⟨ω,hω',hxω⟩ := hω
    rw [hP ⟨ω,st.S_sub ω hω'⟩ x hxω,hfo _ hω',hold]
  · exact ⟨J ⟨σ,hσ⟩ ⟨x.val,hx⟩,hJx ⟨σ,hσ⟩ ⟨x.val,hx⟩,hJd ⟨σ,hσ⟩ ⟨x.val,hx⟩,
      by rw [hP σ x hx,hfn σ hσ],hJc ⟨σ,hσ⟩ ⟨x.val,hx⟩⟩

end LateFamily
end SkeletonState
end PL

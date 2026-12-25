module

public import FaceNoCollision
public import FaceGluing

@[expose] public section

/-! Glueing joins over all unprocessed faces, for an arbitrary finite list of marks and
arbitrary short values on the processed faces. In contrast to `LateFamily` no skeleton
state is involved, so that the list of marks and the set of processed faces may be new. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- One fixed way to sum over the marks of a face. -/
instance (priority := 10000) markFintype {κ : Type} [Fintype κ] (p : κ → PL.𝔼 X.m) (σ : X.K.faces) :
    Fintype {i // p i ∈ simplex σ.val} := Fintype.ofFinite _

/-- Exterior maps, marks and values on the processed faces which are to be joined. -/
structure JoinSystem (X : Polyhedron n) (N : ℕ) (κ : Type) [Fintype κ] where
  S : Finset (Finset (PL.𝔼 X.m))
  S_sub : ∀ σ ∈ S, σ ∈ X.K.faces
  g : PL.𝔼 X.m → PL.𝔼 N
  g_short : ∀ σ : X.K.faces, σ.val ∈ S → ∀ x ∈ simplex σ.val, ∀ y ∈ simplex σ.val,
    ‖g x-g y‖ ≤ ‖X.chart σ x-X.chart σ y‖
  p : κ → PL.𝔼 X.m
  p_mem : ∀ i, ∃ ω ∈ S, p i ∈ simplex ω
  V : X.K.faces → PL.𝔼 n → PL.𝔼 N
  E : X.K.faces → Set (PL.𝔼 n)
  compact : ∀ σ : X.K.faces, σ.val ∉ S → IsCompact (E σ)
  cont : ∀ σ : X.K.faces, σ.val ∉ S → ContinuousOn (V σ) (E σ)
  image : ∀ σ : X.K.faces, σ.val ∉ S → ∀ y ∈ E σ, ∃ x ∈ simplex σ.val, X.chart σ x = y ∧
    ∀ ω ∈ S, x ∉ simplex ω
  adm : ∀ σ : X.K.faces, σ.val ∉ S → ∀ y ∈ E σ, ∀ i, p i ∈ simplex σ.val →
    ‖V σ y-g (p i)‖ ≤ ‖y-X.chart σ (p i)‖
  short : ∀ σ : X.K.faces, σ.val ∉ S → ∀ y ∈ E σ, ∀ z ∈ E σ, ‖V σ y-V σ z‖ ≤ ‖y-z‖
  compat : ∀ σ θ : X.K.faces, σ.val ∉ S → θ.val ∉ S → ∀ x, x ∈ simplex σ.val → x ∈ simplex θ.val →
    X.chart σ x ∈ E σ → X.chart θ x ∈ E θ → V σ (X.chart σ x) = V θ (X.chart θ x)
  trace : ∀ σ ρ : X.K.faces, σ.val ∉ S → ρ.val ∉ S → ρ.val ⊆ σ.val → ∀ x ∈ simplex ρ.val,
    X.chart σ x ∈ E σ → X.chart ρ x ∈ E ρ
  marks_short : ∀ σ : X.K.faces, σ.val ∉ S → ∀ i j, p i ∈ simplex σ.val → p j ∈ simplex σ.val →
    ‖g (p i)-g (p j)‖ ≤ ‖X.chart σ (p i)-X.chart σ (p j)‖
  /-- Values on processed faces are short with respect to the marks of any face. -/
  mark_near : ∀ σ : X.K.faces, σ.val ∉ S → ∀ i, p i ∈ simplex σ.val → ∀ x ∈ simplex σ.val,
    (∃ ω ∈ S, x ∈ simplex ω) → ‖g (p i)-g x‖ ≤ ‖X.chart σ (p i)-X.chart σ x‖
  base : ∀ σ : X.K.faces, σ.val ∉ S → ∃ b ∈ simplex σ.val, ∀ ω ∈ S, b ∉ simplex ω
  cover : ∀ σ : X.K.faces, σ.val ∉ S → ∀ x ∈ simplex σ.val, (∀ ω ∈ S, x ∉ simplex ω) →
    ∃ J : MarkedJoin (fun i : {i // p i ∈ simplex σ.val} => X.chart σ (p i.val))
      (fun i : {i // p i ∈ simplex σ.val} => g (p i.val)) (V σ),
      J.point = X.chart σ x ∧ J.y ∈ E σ ∧ 0 < J.weight none

namespace JoinSystem
variable {κ : Type} [Fintype κ] (A : JoinSystem X N κ)

/-- The marks of a face. -/
abbrev Fm (σ : X.K.faces) : Type := {i // A.p i ∈ simplex σ.val}


/-- Joins over the face `σ`. -/
abbrev Jn (σ : X.K.faces) := MarkedJoin (fun i : A.Fm σ => X.chart σ (A.p i.val))
  (fun i : A.Fm σ => A.g (A.p i.val)) (A.V σ)

/-- The value `R` is given by a join of positive exterior mass over `x`. -/
def RepAt (R : PL.𝔼 N) (x : X) : Prop :=
  ∃ σ : X.K.faces, σ.val ∉ A.S ∧ x.val ∈ simplex σ.val ∧
    ∃ J : A.Jn σ, J.y ∈ A.E σ ∧ 0 < J.weight none ∧ J.point = X.chart σ x.val ∧ J.image = R

variable {A}

theorem cover' (σ : X.K.faces) (hσ : σ.val ∉ A.S) (x) (hx : x ∈ simplex σ.val)
    (h : ∀ ω ∈ A.S, x ∉ simplex ω) :
    ∃ J : A.Jn σ, J.point = X.chart σ x ∧ J.y ∈ A.E σ ∧ 0 < J.weight none :=
  A.cover σ hσ x hx h

theorem zero_mass {σ : X.K.faces} (hσ : σ.val ∉ A.S) (J : A.Jn σ) (hJ : J.y ∈ A.E σ) {x : PL.𝔼 X.m}
    (hx : x ∈ simplex σ.val) (hJx : J.point = X.chart σ x) {ω : Finset (PL.𝔼 X.m)} (hω : ω ∈ A.S)
    (hxω : x ∈ simplex ω) : J.weight none = 0 := by
  classical
  obtain ⟨y,hy,hyJ,hyS⟩ := A.image σ hσ _ hJ
  let p : Option (A.Fm σ) → PL.𝔼 X.m := fun i => i.elim y (fun j => A.p j.val)
  have hp (i : Option (A.Fm σ)) : p i ∈ simplex σ.val := by
    cases i with
    | none => exact hy
    | some i => exact i.property
  have hxc := X.comb_eq σ p J.weight J.nonneg J.total hp x hx (by
    rw [← hJx,Fintype.sum_option]
    simp only [MarkedJoin.point,barycenter,Fintype.sum_option,p,Option.elim]
    rw [hyJ]; rfl)
  by_contra hn
  have hh := positive_weight_mem_common_face X σ ⟨ω,A.S_sub ω hω⟩
    p J.weight J.nonneg J.total hp (by rw [← hxc]; exact ⟨hx,hxω⟩) none
    (lt_of_le_of_ne (J.nonneg none) (Ne.symm hn))
  exact hyS ω hω hh.2

/-- Points off the processed faces are dense in an unprocessed face. -/
theorem dense {σ : X.K.faces} (hσ : σ.val ∉ A.S) :
    simplex σ.val ⊆ closure {x ∈ simplex σ.val | ∀ ω ∈ A.S, x ∉ simplex ω} := by
  classical
  obtain ⟨b,hb,hbS⟩ := A.base σ hσ
  intro x hx
  have h1 : Tendsto (fun t : ℝ => (1-t) • x+t • b) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun t : ℝ => (1-t) • x+t • b := by fun_prop
    have h2 := h.tendsto 0
    simp only [sub_zero,one_smul,zero_smul,add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
  refine ⟨convex_convexHull ℝ _ hx hb (by linarith [ht.2]) ht.1.le (by ring),fun ω hω hm => ?_⟩
  let p : Bool → PL.𝔼 X.m := fun i => if i then b else x
  let w : Bool → ℝ := fun i => if i then t else 1-t
  have h3 := positive_weight_mem_common_face X σ ⟨ω,A.S_sub ω hω⟩ p w
    (by intro i; cases i <;> simp [w] <;> linarith [ht.1,ht.2]) (by simp [w])
    (by intro i; cases i <;> simp only [p] <;> assumption)
    (by
      have : ∑ i, w i • p i = (1-t) • x+t • b := by simp [w,p,add_comm]
      rw [this]
      exact ⟨convex_convexHull ℝ _ hx hb (by linarith [ht.2]) ht.1.le (by ring),hm⟩)
    true (by simp [w,ht.1])
  exact hbS ω hω (by simpa [p] using h3.2)

/-- Every point of an unprocessed face is a join. On processed faces the exterior mass
vanishes and the value is the given one. -/
theorem closed_cover {σ : X.K.faces} (hσ : σ.val ∉ A.S) (x) (hx : x ∈ simplex σ.val) :
    ∃ J : A.Jn σ, J.point = X.chart σ x ∧ J.y ∈ A.E σ ∧
      ((0 < J.weight none ∧ ∀ ω ∈ A.S, x ∉ simplex ω) ∨
        (J.image = A.g x ∧ ∃ ω ∈ A.S, x ∈ simplex ω)) := by
  classical
  by_cases h : ∀ ω ∈ A.S, x ∉ simplex ω
  · obtain ⟨J,h1,h2,h3⟩ := cover' σ hσ x hx h
    exact ⟨J,h1,h2,Or.inl ⟨h3,h⟩⟩
  · push_neg at h
    obtain ⟨ω,hω,hxω⟩ := h
    have hD : IsClosed {z : PL.𝔼 n | ∃ J : A.Jn σ, J.y ∈ A.E σ ∧ J.point = z} :=
      (compact_join_domain_on _ _ (A.V σ) (A.E σ) (A.compact σ hσ) (A.cont σ hσ)).isClosed
    have hsub : {z ∈ simplex σ.val | ∀ ω ∈ A.S, z ∉ simplex ω} ⊆
        (X.chart σ) ⁻¹' {z : PL.𝔼 n | ∃ J : A.Jn σ, J.y ∈ A.E σ ∧ J.point = z} := by
      rintro z ⟨hz,hzS⟩
      obtain ⟨J,h1,h2,_⟩ := cover' σ hσ z hz hzS
      exact ⟨J,h2,h1⟩
    obtain ⟨J,hJ,hJx⟩ := closure_minimal hsub
      (hD.preimage (X.chart σ).continuous_of_finiteDimensional) (dense hσ hx)
    refine ⟨J,hJx,hJ,Or.inr ⟨?_,ω,hω,hxω⟩⟩
    refine J.image_at_boundary (zero_mass hσ J hJ hx hJx hω hxω) _ fun i _ => ?_
    rw [hJx]
    exact A.mark_near σ hσ i.val i.property x hx ⟨ω,hω,hxω⟩

set_option maxHeartbeats 1000000 in
/-- A join of positive mass over a point of a subface is a join there. -/
theorem restrict {σ ρ : X.K.faces} (hσ : σ.val ∉ A.S) (hρ : ρ.val ∉ A.S) (hsub : ρ.val ⊆ σ.val)
    (x : PL.𝔼 X.m) (hx : x ∈ simplex ρ.val) (J : A.Jn σ) (hJ : J.y ∈ A.E σ)
    (hJw : 0 < J.weight none) (hJx : J.point = X.chart σ x) :
    ∃ K : A.Jn ρ, K.y ∈ A.E ρ ∧ 0 < K.weight none ∧ K.point = X.chart ρ x ∧ K.image = J.image := by
  classical
  obtain ⟨y,hy,hyJ,_⟩ := A.image σ hσ _ hJ
  let p' : Option (A.Fm σ) → PL.𝔼 X.m := fun i => i.elim y fun i => A.p i.val
  have hp' (i) : p' i ∈ simplex σ.val := by
    cases i with
    | none => exact hy
    | some i => exact i.property
  have hxs := simplex_mono hsub hx
  have hxc := X.comb_eq σ p' J.weight J.nonneg J.total hp' x hxs (by
    rw [← hJx,Fintype.sum_option]
    simp only [MarkedJoin.point,barycenter,Fintype.sum_option,p',Option.elim]
    rw [hyJ]; rfl)
  have hface (i) (hi : 0 < J.weight i) : p' i ∈ simplex ρ.val :=
    positive_weight_mem_face σ.val ρ.val (X.K.indep σ.property) hsub p' J.weight J.nonneg J.total hp'
      (by rw [← hxc]; exact hx) i hi
  have hyρ : y ∈ simplex ρ.val := hface none hJw
  have hyσa : X.chart σ y ∈ A.E σ := by rw [hyJ]; exact hJ
  have hya := A.trace σ ρ hσ hρ hsub y hyρ hyσa
  have hval := A.compat σ ρ hσ hρ y hy hyρ hyσa hya
  let e : A.Fm ρ → A.Fm σ := fun i => ⟨i.val,simplex_mono hsub i.property⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg (fun z => z.val) h)
  have hz (i) (hi : i ∉ Set.range e) : J.weight (some i) = 0 := by
    by_contra hne
    have := hface (some i) (lt_of_le_of_ne (J.nonneg _) (Ne.symm hne))
    exact hi ⟨⟨i.val,this⟩,rfl⟩
  have hsum {M : Type} [AddCommGroup M] [Module ℝ M] (f : κ → M) :
      ∑ i : A.Fm ρ,J.weight (some (e i)) • f i.val = ∑ i : A.Fm σ,J.weight (some i) • f i.val :=
    Fintype.sum_of_injective e he _ _ (fun i hi => by rw [hz i hi,zero_smul]) (fun i => rfl)
  have htot : J.weight none+∑ i : A.Fm ρ,J.weight (some (e i)) = 1 := by
    have h := hsum (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at h
    rw [h,← Fintype.sum_option]; exact J.total
  have hdist (a b) (ha : a ∈ simplex ρ.val) (hb : b ∈ simplex ρ.val) := X.chart_dist_sub hsub ha hb
  let K : A.Jn ρ := {
    y := X.chart ρ y
    weight := fun i => i.elim (J.weight none) fun i => J.weight (some (e i))
    nonneg := fun i => by cases i <;> exact J.nonneg _
    total := by rw [Fintype.sum_option]; exact htot
    admissible := fun i => by
      rw [← hval,hdist _ _ hyρ i.property,hyJ]; exact J.admissible (e i)
    contact := fun i hi => by
      rw [← hval,hdist _ _ hyρ i.property,hyJ]; exact J.contact (e i) hi
    rigid := fun i j hi hj => by
      rw [hdist _ _ i.property j.property]
      exact J.rigid (e i) (e j) hi hj }
  refine ⟨K,hya,hJw,?_,?_⟩
  · have hxc' : x = J.weight none • y+∑ i : A.Fm ρ,J.weight (some (e i)) • A.p i.val := by
      rw [hsum A.p,hxc,Fintype.sum_option]; rfl
    let q' : Option (A.Fm ρ) → PL.𝔼 X.m := fun i => i.elim y fun i => A.p i.val
    have h1 := Finset.map_affineCombination (s := Finset.univ) q' K.weight K.total (X.chart ρ)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ K.total,
      Finset.affineCombination_eq_linear_combination _ _ _ K.total,Fintype.sum_option] at h1
    rw [hxc']
    refine Eq.trans ?_ h1.symm
    simp only [MarkedJoin.point,barycenter,Fintype.sum_option]
    rfl
  · have h1 := hsum (fun i => A.g (A.p i))
    simp only [MarkedJoin.image,barycenter,Fintype.sum_option]
    change J.weight none • A.V ρ (X.chart ρ y)+∑ i : A.Fm ρ,J.weight (some (e i)) • A.g (A.p i.val)
      = J.weight none • A.V σ J.y+∑ i : A.Fm σ,J.weight (some i) • A.g (A.p i.val)
    rw [h1,← hval,hyJ]

theorem marks_short' {σ : X.K.faces} (hσ : σ.val ∉ A.S) (i j : A.Fm σ) :
    ‖A.g (A.p i.val)-A.g (A.p j.val)‖ ≤ ‖X.chart σ (A.p i.val)-X.chart σ (A.p j.val)‖ :=
  A.marks_short σ hσ _ _ i.property j.property

/-- The value of a join of positive mass does not depend on the face. -/
theorem rep_unique {R R' : PL.𝔼 N} {x : X} (h : A.RepAt R x) (h' : A.RepAt R' x) : R = R' := by
  obtain ⟨σ,hσ,hx,J,hJ,hJw,hJx,rfl⟩ := h
  obtain ⟨θ,hθ,hx',K,hK,hKw,hKx,rfl⟩ := h'
  obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face σ θ x.val hx hx'
  have hxρ := h3 _ hx hx'
  have hρ : ρ.val ∉ A.S := fun hS => hJw.ne' (zero_mass hσ J hJ hx hJx hS hxρ)
  obtain ⟨J',hJ',hJw',hJx',hJi⟩ := restrict hσ hρ h1 x.val hxρ J hJ hJw hJx
  obtain ⟨K',hK',hKw',hKx',hKi⟩ := restrict hθ hρ h2 x.val hxρ K hK hKw hKx
  have := J'.short K' (marks_short' hρ) (A.short ρ hρ _ hJ' _ hK')
  rw [hJx',hKx',sub_self,norm_zero] at this
  rw [← hJi,← hKi]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

set_option maxHeartbeats 1000000 in
/-- The joined global map. -/
theorem exists_map (A : JoinSystem X N κ) : ∃ P : C(X,PL.𝔼 N),
    (∀ σ : X.K.faces, ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
      dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val)) ∧
    (∀ x : X, (∃ ω ∈ A.S, x.val ∈ simplex ω) → P x = A.g x.val) ∧
    (∀ x : X, (∀ ω ∈ A.S, x.val ∉ simplex ω) → A.RepAt (P x) x) ∧
    (∀ σ : X.K.faces, σ.val ∉ A.S → ∀ x : X, x.val ∈ simplex σ.val →
      (∀ ω ∈ A.S, x.val ∉ simplex ω) →
      ∃ J : A.Jn σ, J.point = X.chart σ x.val ∧ J.y ∈ A.E σ ∧ 0 < J.weight none ∧ J.image = P x) := by
  classical
  choose J hJx hJE hJc using fun (a : {σ : X.K.faces // σ.val ∉ A.S}) (x : simplex a.val.val) =>
    closed_cover a.property x.val x.property
  let f (σ : X.K.faces) (x : PL.𝔼 X.m) : PL.𝔼 N :=
    if h : σ.val ∉ A.S then (if hx : x ∈ simplex σ.val then (J ⟨σ,h⟩ ⟨x,hx⟩).image else 0) else A.g x
  have hsp (σ : X.K.faces) {x} (hx : x ∈ simplex σ.val) : x ∈ X.K.space :=
    X.K.convexHull_subset_space σ.property hx
  have hfn (σ : X.K.faces) (h : σ.val ∉ A.S) (x) (hx : x ∈ simplex σ.val) :
      f σ x = (J ⟨σ,h⟩ ⟨x,hx⟩).image := by
    simp only [f,dif_pos h,dif_pos hx]
  have hfo (σ : X.K.faces) (h : σ.val ∈ A.S) (x) : f σ x = A.g x := by
    simp only [f,dif_neg (not_not.mpr h)]
  have hproc (σ : X.K.faces) (x) (hx : x ∈ simplex σ.val) (hω : ∃ ω ∈ A.S, x ∈ simplex ω) :
      f σ x = A.g x := by
    by_cases h : σ.val ∈ A.S
    · exact hfo σ h x
    · rw [hfn σ h x hx]
      rcases hJc ⟨σ,h⟩ ⟨x,hx⟩ with h1 | h1
      · obtain ⟨ω,hω,hxω⟩ := hω
        exact (h1.2 ω hω hxω).elim
      · exact h1.1
  have hnew (σ : X.K.faces) (h : σ.val ∉ A.S) (x : X) (hx : x.val ∈ simplex σ.val)
      (hω : ∀ ω ∈ A.S, x.val ∉ simplex ω) : 0 < (J ⟨σ,h⟩ ⟨x.val,hx⟩).weight none := by
    rcases hJc ⟨σ,h⟩ ⟨x.val,hx⟩ with h1 | h1
    · exact h1.1
    · obtain ⟨ω,h2,h3⟩ := h1.2
      exact (hω ω h2 h3).elim
  have hrep (σ : X.K.faces) (h : σ.val ∉ A.S) (x : X) (hx : x.val ∈ simplex σ.val)
      (hω : ∀ ω ∈ A.S, x.val ∉ simplex ω) : A.RepAt (f σ x.val) x :=
    ⟨σ,h,hx,J ⟨σ,h⟩ ⟨x.val,hx⟩,hJE ⟨σ,h⟩ ⟨x.val,hx⟩,hnew σ h x hx hω,hJx ⟨σ,h⟩ ⟨x.val,hx⟩,(hfn σ h x.val hx).symm⟩
  obtain ⟨P,hP,hPs⟩ := X.glue_short_faces f (fun σ x hx y hy => by
      rw [dist_eq_norm,dist_eq_norm]
      by_cases h : σ.val ∈ A.S
      · rw [hfo σ h,hfo σ h]
        exact A.g_short σ h x hx y hy
      · rw [hfn σ h x hx,hfn σ h y hy]
        have := (J ⟨σ,h⟩ ⟨x,hx⟩).short (J ⟨σ,h⟩ ⟨y,hy⟩) (marks_short' h)
          (A.short σ h _ (hJE ⟨σ,h⟩ ⟨x,hx⟩) _ (hJE ⟨σ,h⟩ ⟨y,hy⟩))
        rw [hJx,hJx] at this
        exact this) (fun σ θ x hx => by
      by_cases hω : ∃ ω ∈ A.S, x ∈ simplex ω
      · rw [hproc σ x hx.1 hω,hproc θ x hx.2 hω]
      · push_neg at hω
        have hσ : σ.val ∉ A.S := fun h => hω _ h hx.1
        have hθ : θ.val ∉ A.S := fun h => hω _ h hx.2
        exact rep_unique (hrep σ hσ ⟨x,hsp σ hx.1⟩ hx.1 hω) (hrep θ hθ ⟨x,hsp σ hx.1⟩ hx.2 hω))
  have hface (x : X) : ∃ σ : X.K.faces, x.val ∈ simplex σ.val := by
    obtain ⟨σ,hσ,hx⟩ := mem_iUnion₂.mp x.property
    exact ⟨⟨σ,hσ⟩,hx⟩
  refine ⟨P,hPs,fun x hω => ?_,fun x hω => ?_,fun σ hσ x hx hω => ?_⟩
  · obtain ⟨σ,hx⟩ := hface x
    rw [hP σ x hx,hproc σ _ hx hω]
  · obtain ⟨σ,hx⟩ := hface x
    have hσ : σ.val ∉ A.S := fun h => hω _ h hx
    rw [hP σ x hx]
    exact hrep σ hσ x hx hω
  · exact ⟨J ⟨σ,hσ⟩ ⟨x.val,hx⟩,hJx ⟨σ,hσ⟩ ⟨x.val,hx⟩,hJE ⟨σ,hσ⟩ ⟨x.val,hx⟩,hnew σ hσ x hx hω,
      by rw [hP σ x hx,hfn σ hσ]⟩

end JoinSystem
end PL

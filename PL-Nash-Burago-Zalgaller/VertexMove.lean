module

public import VertexStar
public import ExteriorReplacement
public import WaveTools

@[expose] public section

/-! The modification of a skeleton state in the star of an unprocessed vertex
(§7, `k = 0`): choice of the radii, the new global map and the new exterior maps. -/

noncomputable section
open Set Metric Topology Geometry Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

theorem Finite.exists_pos_lower {α : Type*} [Finite α] (g : α → ℝ) (h : ∀ a, 0 < g a) :
    ∃ m : ℝ, 0 < m ∧ ∀ a, m ≤ g a := by
  rcases isEmpty_or_nonempty α with he | he
  · exact ⟨1,one_pos,fun a => he.elim a⟩
  · obtain ⟨a,ha⟩ := Finite.exists_min g
    exact ⟨g a,h a,ha⟩

theorem Polyhedron.vertex_space (X : Polyhedron n) {v : PL.𝔼 X.m} (h : {v} ∈ X.K.faces) :
    v ∈ X.K.space := Set.mem_biUnion h (vertex_mem_simplex (by simp))

/-- Coordinate of a point in the chart of a coface, centred at the vertex. -/
def Polyhedron.starCoord (X : Polyhedron n) {v : PL.𝔼 X.m} (i : X.Star v) (x : PL.𝔼 X.m) :
    PL.𝔼 n := X.chart i.val x-X.chart i.val v

theorem Polyhedron.starCoord_continuous (X : Polyhedron n) {v : PL.𝔼 X.m} (i : X.Star v) :
    Continuous (X.starCoord i) :=
  (AffineMap.continuous_of_finiteDimensional _).sub continuous_const

theorem Polyhedron.starCoord_vertex (X : Polyhedron n) {v : PL.𝔼 X.m} (i : X.Star v) :
    X.starCoord i v = 0 := sub_self _

theorem Polyhedron.chart_eq_add (X : Polyhedron n) {v : PL.𝔼 X.m} (i : X.Star v) (x : PL.𝔼 X.m) :
    X.chart i.val v+X.starCoord i x = X.chart i.val x := add_sub_cancel _ _

theorem Polyhedron.starCoord_ne (X : Polyhedron n) {v : PL.𝔼 X.m} (i : X.Star v) {x : PL.𝔼 X.m}
    (hx : x ∈ simplex i.val.val) (h : x ≠ v) : X.starCoord i x ≠ 0 := fun h0 =>
  h (X.faithful i.val hx (vertex_mem_simplex i.property) (sub_eq_zero.mp h0))

theorem Polyhedron.starCoord_norm (X : Polyhedron n) {v : PL.𝔼 X.m} (i j : X.Star v)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex i.val.val) (hx' : x ∈ simplex j.val.val) :
    ‖X.starCoord i x‖ = ‖X.starCoord j x‖ := by
  have h := X.compatible i.val j.val x ⟨hx,hx'⟩ v
    ⟨vertex_mem_simplex i.property,vertex_mem_simplex j.property⟩
  rwa [dist_eq_norm,dist_eq_norm] at h

theorem isClosed_simplex_preimage (X : Polyhedron n) (σ : Finset (PL.𝔼 X.m)) :
    IsClosed {x : X | x.val ∈ simplex σ} :=
  (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val

/-- The open ball around the vertex in the intrinsic metric. -/
def Polyhedron.near (X : Polyhedron n) (v : PL.𝔼 X.m) (r : ℝ) : Set X :=
  {x | ∃ i : X.Star v, x.val ∈ simplex i.val.val ∧ ‖X.starCoord i x.val‖ < r}

/-- `r` is smaller than the distance from the vertex to the opposite faces. -/
def Polyhedron.LinkBound (X : Polyhedron n) (v : PL.𝔼 X.m) (r : ℝ) : Prop :=
  ∀ (i : X.Star v) (θ : X.K.faces), v ∉ θ.val → ∀ x, x ∈ simplex i.val.val →
    x ∈ simplex θ.val → r < ‖X.starCoord i x‖

theorem Polyhedron.exists_linkBound (X : Polyhedron n) {v : PL.𝔼 X.m} (hv : {v} ∈ X.K.faces) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, r ≤ r₀ → X.LinkBound v r := by
  haveI := X.finite.to_subtype
  have h (p : X.Star v × {θ : X.K.faces // v ∉ θ.val}) : ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ simplex p.1.val.val ∩ simplex p.2.val.val, d ≤ ‖X.starCoord p.1 x‖ := by
    have hc : IsCompact (simplex p.1.val.val ∩ simplex p.2.val.val) :=
      (p.1.val.val.finite_toSet.isCompact_convexHull ℝ).inter_right
        (p.2.val.val.finite_toSet.isCompact_convexHull ℝ).isClosed
    exact hc.exists_forall_le' (X.starCoord_continuous p.1).norm.continuousOn fun x hx =>
      norm_pos_iff.mpr (X.starCoord_ne p.1 hx.1 fun h =>
        p.2.property (X.vertex_mem_of_simplex hv p.2.val.property (h ▸ hx.2)))
  choose d hd hdl using h
  obtain ⟨m,hm,hml⟩ := Finite.exists_pos_lower d hd
  refine ⟨m/2,half_pos hm,fun r hr i θ hθ x hx hx' => ?_⟩
  have := (hml (i,⟨θ,hθ⟩)).trans (hdl (i,⟨θ,hθ⟩) x ⟨hx,hx'⟩)
  linarith

theorem Polyhedron.near_isOpen (X : Polyhedron n) {v : PL.𝔼 X.m} {r : ℝ}
    (hr : X.LinkBound v r) : IsOpen (X.near v r) := by
  haveI := X.finite.to_subtype
  have h : (X.near v r)ᶜ = (⋃ θ : {θ : X.K.faces // v ∉ θ.val}, {x : X | x.val ∈ simplex θ.val.val}) ∪
      ⋃ i : X.Star v, {x : X | x.val ∈ simplex i.val.val ∧ r ≤ ‖X.starCoord i x.val‖} := by
    ext x
    simp only [Polyhedron.near,mem_compl_iff,mem_setOf_eq,not_exists,not_and,not_lt,mem_union,
      mem_iUnion]
    constructor
    · intro h
      obtain ⟨σ,hσ,hx⟩ := Set.mem_iUnion₂.mp x.property
      by_cases hvσ : v ∈ σ
      · exact Or.inr ⟨⟨⟨σ,hσ⟩,hvσ⟩,hx,h _ hx⟩
      · exact Or.inl ⟨⟨⟨σ,hσ⟩,hvσ⟩,hx⟩
    · rintro (⟨θ,hx⟩ | ⟨i,hx,h⟩) j hj
      · exact (hr j θ.val θ.property _ hj hx).le
      · rwa [X.starCoord_norm j i hj hx]
  rw [← isClosed_compl_iff,h]
  refine (isClosed_iUnion_of_finite fun θ => isClosed_simplex_preimage X _).union
    (isClosed_iUnion_of_finite fun i => ?_)
  have h2 := (isClosed_simplex_preimage X i.val.val).inter (isClosed_le (continuous_const (y := r))
    ((X.starCoord_continuous i).comp continuous_subtype_val).norm)
  refine (congrArg IsClosed ?_).mp h2
  ext x; exact Iff.rfl

theorem Polyhedron.nearClosed (X : Polyhedron n) (v : PL.𝔼 X.m) (r : ℝ) :
    IsClosed {x : X | ∃ i : X.Star v, x.val ∈ simplex i.val.val ∧ ‖X.starCoord i x.val‖ ≤ r} := by
  have h : {x : X | ∃ i : X.Star v, x.val ∈ simplex i.val.val ∧ ‖X.starCoord i x.val‖ ≤ r} =
      ⋃ i : X.Star v, {x : X | x.val ∈ simplex i.val.val ∧ ‖X.starCoord i x.val‖ ≤ r} := by
    ext x; simp
  rw [h]
  refine isClosed_iUnion_of_finite fun i => ?_
  have h2 := (isClosed_simplex_preimage X i.val.val).inter (isClosed_le
    ((X.starCoord_continuous i).comp continuous_subtype_val).norm (continuous_const (y := r)))
  refine (congrArg IsClosed ?_).mp h2
  ext x; exact Iff.rfl

/-- All data of the modification near the vertex `v`. `a` bounds the angular
map and its derivative, `tol` the displacement. -/
structure VertexMove (st : SkeletonState X N) (v : PL.𝔼 X.m) (lam a tol : ℝ) where
  face : {v} ∈ X.K.faces
  fresh : {v} ∉ st.S
  lam_pos : 0 < lam
  lam_lt : lam < 1
  V : VertexFan (X.Star v) (PL.𝔼 X.m) (PL.𝔼 n) (PL.𝔼 N)
  hT : ∀ i, V.T i = tangentSector i.val.val v
  hℓ : ∀ i u, V.ℓ i u = (X.chart i.val).linear u
  hh : ∀ i, V.h i = fderiv ℝ (st.extMap i.val) (X.chart i.val v)
  e : PL.𝔼 N
  unit : ‖e‖ = 1
  κ : ℝ
  κ_pos : 0 < κ
  pole : V.Pole e κ
  τ : ℝ
  τ_pos : 0 < τ
  amp_val : lam*τ*(1/κ) ≤ a
  amp_deriv : lam*τ*((1+2/κ)*V.K/κ) ≤ a
  c : ℝ
  c_lt : c < 1
  cl : ℝ
  cl_pos : 0 < cl
  ρ : ℝ
  ρ₁ : ℝ
  ρ₂ : ℝ
  ρ₁_lt : ρ₁ < ρ
  small : 2*ρ₁ < tol
  G : X.Star v → PL.𝔼 n → PL.𝔼 N
  germ : V.Germ e lam τ c cl ρ ρ₁ ρ₂ (st.starMap v (st.P ⟨v,X.vertex_space face⟩)) G
  fagree : ∀ i j w, w ∈ V.T i → w ∈ V.T j → ‖V.ℓ i w‖ ≤ ρ →
    st.starMap v (st.P ⟨v,X.vertex_space face⟩) i (V.ℓ i w) =
      st.starMap v (st.P ⟨v,X.vertex_space face⟩) j (V.ℓ j w)
  dom : ∀ i : X.Star v, closedBall (X.chart i.val v) ρ ⊆ st.extDom i.val
  link : X.LinkBound v ρ
  marks : ∀ (i : X.Star v) (k : Fin st.numMarks), (st.marks k).p ∈ simplex i.val.val →
    ‖st.P ⟨v,X.vertex_space face⟩-(st.marks k).q‖+2*ρ <
      ‖X.chart i.val v-X.chart i.val (st.marks k).p‖
  emb : IsEmbedding st.P → ∀ x : X, x ∉ X.near v ρ →
    ρ₁ < ‖st.P x-st.P ⟨v,X.vertex_space face⟩‖

theorem SkeletonState.exists_vertexMove (st : SkeletonState X N) (hcodim : n < N)
    {v : PL.𝔼 X.m} (hv : {v} ∈ X.K.faces) (hvS : {v} ∉ st.S) (lam a tol : ℝ) (hlam : 0 < lam)
    (hlam1 : lam < 1) (ha : 0 < a) (htol : 0 < tol) : Nonempty (VertexMove st v lam a tol) := by
  classical
  obtain ⟨V,hT,hℓ,hh⟩ := st.exists_vertexFan hv hvS
  haveI : Nonempty (X.Star v) := ⟨⟨⟨{v},hv⟩,by simp⟩⟩
  obtain ⟨e,κ,he,hκ,hκ1,hP⟩ := V.exists_pole (by simpa using hcodim)
  have hKp := V.K_pos
  obtain ⟨B,hB,hB1,hB2⟩ : ∃ B : ℝ, 0 < B ∧ 1/κ ≤ B ∧ (1+2/κ)*V.K/κ ≤ B := by
    have h1 : 0 < 1/κ := by positivity
    have h2 : 0 < (1+2/κ)*V.K/κ := by positivity
    exact ⟨1/κ+(1+2/κ)*V.K/κ,by linarith,by linarith,by linarith⟩
  obtain ⟨ε,τ,c,cl,hε,hτ,hττ₁,hc,hcl,hgerm⟩ := V.exists_germ he hκ hκ1 hP lam hlam hlam1
    (a/(lam*B)) (div_pos ha (mul_pos hlam hB))
  have hamp : lam*τ*B ≤ a := by
    rw [le_div_iff₀ (mul_pos hlam hB)] at hττ₁
    calc lam*τ*B = τ*(lam*B) := by ring
      _ ≤ a := hττ₁
  have hsp := X.vertex_space hv
  obtain ⟨ρ₀,hρ₀,hin⟩ := st.starMap_input hv hvS hsp V hT hℓ hh ε hε
  obtain ⟨r₀,hr₀,hlink⟩ := X.exists_linkBound hv
  -- marks
  let g (p : X.Star v × Fin st.numMarks) : ℝ := if (st.marks p.2).p ∈ simplex p.1.val.val then
    ‖X.chart p.1.val v-X.chart p.1.val (st.marks p.2).p‖-‖st.P ⟨v,hsp⟩-(st.marks p.2).q‖ else 1
  obtain ⟨m,hm,hml⟩ := Finite.exists_pos_lower g (by
    intro p
    simp only [g]
    split_ifs with h
    · have h1 := contactDefect_neg_iff.mp (st.vertex_strict hv hvS p.1 p.2 h)
      rw [st.vertex_value hv hvS hsp] at h1
      exact sub_pos.mpr h1
    · exact one_pos)
  obtain ⟨ρ,hρ,hρρ₀,hρr,hρm⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ r₀ ∧ ρ ≤ m/4 :=
    ⟨min ρ₀ (min r₀ (m/4)),lt_min hρ₀ (lt_min hr₀ (by linarith)),min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  have hL := hlink ρ hρr
  obtain ⟨I,hdom⟩ := hin ρ hρ hρρ₀
  obtain ⟨d,hd,hdl⟩ : ∃ d : ℝ, 0 < d ∧ (IsEmbedding st.P → ∀ x : X, x ∉ X.near v ρ →
      d ≤ ‖st.P x-st.P ⟨v,hsp⟩‖) := by
    by_cases hemb : IsEmbedding st.P
    · have hc : IsCompact (X.near v ρ)ᶜ := (X.near_isOpen hL).isClosed_compl.isCompact
      obtain ⟨d,hd,hdl⟩ := hc.exists_forall_le' (f := fun x => ‖st.P x-st.P ⟨v,hsp⟩‖) (a := 0)
        (st.P.continuous.sub continuous_const).norm.continuousOn fun x hx => by
          refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx ?_)
          rw [hemb.injective h]
          refine ⟨⟨⟨{v},hv⟩,by simp⟩,vertex_mem_simplex (by simp),?_⟩
          rw [X.starCoord_vertex,norm_zero]; exact hρ
      exact ⟨d,hd,fun _ x hx => hdl x hx⟩
    · exact ⟨1,one_pos,fun h => absurd h hemb⟩
  obtain ⟨ρ₁,hρ₁,h1ρ,h1d,h1t⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < ρ ∧ ρ₁ < d ∧ 2*ρ₁ < tol := by
    refine ⟨min (ρ/2) (min (d/2) (tol/4)),lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      ?_,?_,?_⟩
    · linarith [min_le_left (ρ/2) (min (d/2) (tol/4))]
    · linarith [(min_le_right (ρ/2) (min (d/2) (tol/4))).trans (min_le_left _ _)]
    · linarith [(min_le_right (ρ/2) (min (d/2) (tol/4))).trans (min_le_right _ _)]
  obtain ⟨G,ρ₂,HG⟩ := hgerm _ ρ ρ₁ hρ₁ h1ρ I
  exact ⟨{
    face := hv
    fresh := hvS
    lam_pos := hlam
    lam_lt := hlam1
    V := V
    hT := hT
    hℓ := hℓ
    hh := hh
    e := e
    unit := he
    κ := κ
    κ_pos := hκ
    pole := hP
    τ := τ
    τ_pos := hτ
    amp_val := (mul_le_mul_of_nonneg_left hB1 (mul_pos hlam hτ).le).trans hamp
    amp_deriv := (mul_le_mul_of_nonneg_left hB2 (mul_pos hlam hτ).le).trans hamp
    c := c
    c_lt := hc
    cl := cl
    cl_pos := hcl
    ρ := ρ
    ρ₁ := ρ₁
    ρ₂ := ρ₂
    ρ₁_lt := h1ρ
    small := h1t
    G := G
    germ := HG
    fagree := fun i j w hw hw' hwr => I.agree i j w hw hw' (V.le_three hρ.le hwr)
    dom := hdom
    link := hL
    marks := fun i k hk => by
      have h1 := hml (i,k)
      simp only [g,if_pos hk] at h1
      linarith
    emb := fun h x hx => h1d.trans_le (hdl h x hx) }⟩

namespace VertexMove
variable {st : SkeletonState X N} {v : PL.𝔼 X.m} {lam a tol : ℝ} (D : VertexMove st v lam a tol)

/-- The fixed image of the vertex. -/
def A : PL.𝔼 N := st.P ⟨v,X.vertex_space D.face⟩

theorem ρ₁_pos : 0 < D.ρ₁ := D.germ.pos.trans D.germ.lt
theorem ρ_pos : 0 < D.ρ := D.ρ₁_pos.trans D.ρ₁_lt

theorem coord_eq (i : X.Star v) (x : PL.𝔼 X.m) : X.starCoord i x = D.V.ℓ i (x-v) := by
  rw [D.hℓ,← chart_sub]; rfl

theorem sector (i : X.Star v) {x : PL.𝔼 X.m} (hx : x ∈ simplex i.val.val) : x-v ∈ D.V.T i := by
  rw [D.hT]; exact sub_mem_tangentSector (vertex_mem_simplex i.property) hx

include D in
theorem not_mem_S (i : X.Star v) : i.val.val ∉ st.S := st.star_not_mem D.fresh i

theorem value (i : X.Star v) : st.extMap i.val (X.chart i.val v) = D.A :=
  st.vertex_value D.face D.fresh _ i

theorem G_zero (i : X.Star v) : D.G i 0 = 0 := by
  rw [D.germ.inner i 0 (by rw [norm_zero]; exact D.germ.pos.le),norm_zero]
  simp [endCone]

theorem G_norm_le (i : X.Star v) (z : PL.𝔼 n) (hz : ‖z‖ ≤ D.ρ) : ‖D.G i z‖ ≤ ‖z‖ := by
  have := D.germ.short i z 0 hz (by rw [norm_zero]; exact D.ρ_pos.le)
  rw [D.G_zero,sub_zero,sub_zero] at this
  exact this.trans (mul_le_of_le_one_left (norm_nonneg _) D.c_lt.le)

theorem f_dist_le (i : X.Star v) (y z : PL.𝔼 n) (hy : ‖y-X.chart i.val v‖ ≤ D.ρ)
    (hz : ‖z-X.chart i.val v‖ ≤ D.ρ) : ‖st.extMap i.val y-st.extMap i.val z‖ ≤ ‖y-z‖ := by
  obtain ⟨c,_,hc1,hc⟩ := st.extMap_strict_short _ (D.not_mem_S i)
  have h := hc y (D.dom i (by rwa [mem_closedBall,dist_eq_norm])) z
    (D.dom i (by rwa [mem_closedBall,dist_eq_norm]))
  rw [dist_eq_norm,dist_eq_norm] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)

theorem f_norm_le (i : X.Star v) (y : PL.𝔼 n) (hy : ‖y-X.chart i.val v‖ ≤ D.ρ) :
    ‖st.extMap i.val y-D.A‖ ≤ ‖y-X.chart i.val v‖ := by
  rw [← D.value i]
  exact D.f_dist_le i y _ hy (by rw [sub_self,norm_zero]; exact D.ρ_pos.le)

/-- No mark is active in the ball. -/
theorem inactive (i : X.Star v) (H : PL.𝔼 n → PL.𝔼 N) (y : PL.𝔼 n)
    (hy : ‖y-X.chart i.val v‖ ≤ D.ρ) (hH : ‖H y-D.A‖ ≤ ‖y-X.chart i.val v‖)
    (k : Fin st.numMarks) (hk : (st.marks k).p ∈ simplex i.val.val) :
    contactDefect X i.val H (st.marks k) y < 0 := by
  rw [contactDefect_neg_iff]
  have h1 := D.marks i k hk
  have h2 := norm_sub_le_norm_sub_add_norm_sub (H y) D.A (st.marks k).q
  have h3 := norm_sub_le_norm_sub_add_norm_sub (X.chart i.val v) y (X.chart i.val (st.marks k).p)
  rw [norm_sub_rev (X.chart i.val v) y] at h3
  change ‖D.A-(st.marks k).q‖+2*D.ρ < _ at h1
  linarith

theorem adm_ball (i : X.Star v) (x : PL.𝔼 X.m) (hx : x ∈ simplex i.val.val)
    (hr : ‖X.starCoord i x‖ ≤ D.ρ) : X.chart i.val x ∈ st.extAdm i.val := by
  rw [st.extAdm_eq _ (D.not_mem_S i)]
  exact ⟨D.dom i (by rwa [mem_closedBall,dist_eq_norm]),mem_image_of_mem _ hx,
    fun k hk => (D.inactive i _ _ hr (D.f_norm_le i _ hr) k hk).le⟩

/-! ### The new global map -/

/-- Displacement in the chart of a coface. -/
def disp (i : X.Star v) (z : PL.𝔼 n) : PL.𝔼 N := D.G i z-st.starMap v D.A i z

theorem disp_far (i : X.Star v) (z : PL.𝔼 n) (hz : D.ρ₁ ≤ ‖z‖) : D.disp i z = 0 :=
  sub_eq_zero.mpr (D.germ.outer i z hz)

theorem starMap_norm_le (i : X.Star v) (z : PL.𝔼 n) (hz : ‖z‖ ≤ D.ρ) :
    ‖st.starMap v D.A i z‖ ≤ ‖z‖ := by
  have := D.f_norm_le i (X.chart i.val v+z) (by rwa [add_sub_cancel_left])
  rwa [add_sub_cancel_left] at this

theorem disp_norm_le (i : X.Star v) (z : PL.𝔼 n) : ‖D.disp i z‖ ≤ 2*D.ρ₁ := by
  rcases le_or_gt D.ρ₁ ‖z‖ with h | h
  · rw [D.disp_far i z h,norm_zero]; linarith [D.ρ₁_pos]
  · have hz : ‖z‖ ≤ D.ρ := h.le.trans D.ρ₁_lt.le
    refine (norm_sub_le _ _).trans ?_
    linarith [D.G_norm_le i z hz,D.starMap_norm_le i z hz]

theorem disp_continuous (i : X.Star v) : Continuous (D.disp i) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_or_ge ‖z‖ D.ρ with h | h
  · have hU : ball (0:PL.𝔼 n) D.ρ ∈ 𝓝 z := isOpen_ball.mem_nhds (by simpa using h)
    have h1 : LipschitzOnWith 1 (D.G i) (ball 0 D.ρ) := LipschitzOnWith.of_dist_le_mul
      fun x hx y hy => by
        rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
        exact (D.germ.short i x y (by simpa using (mem_ball.mp hx).le)
          (by simpa using (mem_ball.mp hy).le)).trans
          (mul_le_of_le_one_left (norm_nonneg _) D.c_lt.le)
    have h2 : LipschitzOnWith 1 (st.starMap v D.A i) (ball 0 D.ρ) := LipschitzOnWith.of_dist_le_mul
      fun x hx y hy => by
        rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
        have := D.f_dist_le i (X.chart i.val v+x) (X.chart i.val v+y)
          (by rw [add_sub_cancel_left]; simpa using (mem_ball.mp hx).le)
          (by rw [add_sub_cancel_left]; simpa using (mem_ball.mp hy).le)
        rw [add_sub_add_left_eq_sub] at this
        unfold SkeletonState.starMap
        rwa [sub_sub_sub_cancel_right]
    exact (h1.continuousOn.continuousAt hU).sub (h2.continuousOn.continuousAt hU)
  · have hU : {y : PL.𝔼 n | D.ρ₁ < ‖y‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (D.ρ₁_lt.trans_le h)
    have : D.disp i =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hU] with y hy using D.disp_far i y (le_of_lt hy)
    exact continuousAt_const.congr this.symm

theorem disp_agree (i j : X.Star v) (x : PL.𝔼 X.m) (hx : x ∈ simplex i.val.val)
    (hx' : x ∈ simplex j.val.val) :
    D.disp i (X.starCoord i x) = D.disp j (X.starCoord j x) := by
  rcases le_or_gt ‖X.starCoord i x‖ D.ρ with h | h
  · have h1 := D.germ.agree i j (x-v) (D.sector i hx) (D.sector j hx') (by rwa [← D.coord_eq])
    have h2 := D.fagree i j (x-v) (D.sector i hx) (D.sector j hx') (by rwa [← D.coord_eq])
    unfold disp
    rw [D.coord_eq,D.coord_eq,h1]
    exact congrArg _ h2
  · rw [D.disp_far i _ (D.ρ₁_lt.trans h).le,D.disp_far j _ (by
      rw [← X.starCoord_norm i j hx hx']; exact (D.ρ₁_lt.trans h).le)]

open scoped Classical in
/-- Displacement of the global map. -/
def shift (x : X) : PL.𝔼 N :=
  if h : ∃ i : X.Star v, x.val ∈ simplex i.val.val then D.disp h.choose (X.starCoord h.choose x.val)
  else 0

theorem shift_star (i : X.Star v) (x : X) (hx : x.val ∈ simplex i.val.val) :
    D.shift x = D.disp i (X.starCoord i x.val) := by
  have h : ∃ i : X.Star v, x.val ∈ simplex i.val.val := ⟨i,hx⟩
  unfold shift
  rw [dif_pos h]
  exact D.disp_agree _ _ _ h.choose_spec hx

theorem shift_zero (x : X)
    (hx : ∀ i : X.Star v, x.val ∈ simplex i.val.val → D.ρ₁ ≤ ‖X.starCoord i x.val‖) :
    D.shift x = 0 := by
  unfold shift
  split_ifs with h
  · exact D.disp_far _ _ (hx _ h.choose_spec)
  · rfl

theorem shift_continuous : Continuous D.shift := by
  haveI := X.finite.to_subtype
  have hc : ∀ σ : X.K.faces, ContinuousOn D.shift {x : X | x.val ∈ simplex σ.val} := by
    intro σ
    by_cases hσ : v ∈ σ.val
    · have : Continuous fun x : X => D.disp ⟨σ,hσ⟩ (X.starCoord ⟨σ,hσ⟩ x.val) :=
        (D.disp_continuous _).comp ((X.starCoord_continuous _).comp continuous_subtype_val)
      exact this.continuousOn.congr fun x hx => D.shift_star ⟨σ,hσ⟩ x hx
    · exact continuousOn_const.congr fun x hx => D.shift_zero x fun i hi =>
        D.ρ₁_lt.le.trans (D.link i σ hσ _ hi hx).le
  have hu : (⋃ σ : X.K.faces, {x : X | x.val ∈ simplex σ.val}) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨σ,hσ,hx⟩ := Set.mem_iUnion₂.mp x.property
    exact mem_iUnion.mpr ⟨⟨σ,hσ⟩,hx⟩
  rw [← continuousOn_univ,← hu]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun σ => isClosed_simplex_preimage X _) hc

/-- The new global map. -/
def map : C(X,PL.𝔼 N) := ⟨fun x => st.P x+D.shift x,st.P.continuous.add D.shift_continuous⟩

theorem map_apply (x : X) : D.map x = st.P x+D.shift x := rfl

theorem map_far (x : X)
    (hx : ∀ i : X.Star v, x.val ∈ simplex i.val.val → D.ρ₁ ≤ ‖X.starCoord i x.val‖) :
    D.map x = st.P x := by rw [D.map_apply,D.shift_zero x hx,add_zero]

theorem map_off (σ : X.K.faces) (hσ : v ∉ σ.val) (x : X) (hx : x.val ∈ simplex σ.val) :
    D.map x = st.P x :=
  D.map_far x fun i hi => D.ρ₁_lt.le.trans (D.link i σ hσ _ hi hx).le

theorem map_star_far (i : X.Star v) (x : X) (hx : x.val ∈ simplex i.val.val)
    (hr : D.ρ₁ ≤ ‖X.starCoord i x.val‖) : D.map x = st.P x :=
  D.map_far x fun j hj => by rwa [X.starCoord_norm j i hj hx]

theorem map_star (i : X.Star v) (x : X) (hx : x.val ∈ simplex i.val.val)
    (hr : ‖X.starCoord i x.val‖ ≤ D.ρ) : D.map x = D.A+D.G i (X.starCoord i x.val) := by
  rw [D.map_apply,D.shift_star i x hx,
    st.P_eq_extMap _ (D.not_mem_S i) x hx (D.adm_ball i x.val hx hr)]
  unfold disp SkeletonState.starMap
  rw [X.chart_eq_add]; abel

theorem map_close : ‖D.map-st.P‖ < tol := by
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by linarith [D.ρ₁_pos] : 0 ≤ 2*D.ρ₁)).mpr ?_)
    D.small
  intro x
  rw [ContinuousMap.sub_apply,D.map_apply,add_sub_cancel_left]
  unfold shift
  split_ifs with h
  · exact D.disp_norm_le _ _
  · rw [norm_zero]; linarith [D.ρ₁_pos]

theorem map_injOn : InjOn D.map (X.near v D.ρ) := by
  rintro x ⟨i,hi,hir⟩ y ⟨j,hj,hjr⟩ h
  rw [D.map_star i x hi hir.le,D.map_star j y hj hjr.le,add_right_inj] at h
  have h1 := D.germ.cross i j _ (D.sector i hi) _ (D.sector j hj)
    (by rw [← D.coord_eq]; exact hir.le) (by rw [← D.coord_eq]; exact hjr.le)
  rw [← D.coord_eq,← D.coord_eq,h,sub_self,norm_zero,sub_sub_sub_cancel_right] at h1
  have h2 : ‖x.val-y.val‖ = 0 := le_antisymm
    (by by_contra hn; push_neg at hn; linarith [mul_pos D.cl_pos hn]) (norm_nonneg _)
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h2))

theorem far_of_not_near {r : ℝ} {x : X} (hx : x ∉ X.near v r) (i : X.Star v)
    (hi : x.val ∈ simplex i.val.val) : r ≤ ‖X.starCoord i x.val‖ := by
  by_contra h
  exact hx ⟨i,hi,not_le.mp h⟩

theorem map_locInj : IsLocallyInjective D.map := by
  intro x
  by_cases hx : x ∈ X.near v D.ρ
  · exact ⟨_,X.near_isOpen D.link,hx,D.map_injOn⟩
  · obtain ⟨U,hU,hxU,hinj⟩ := st.P_locInj x
    refine ⟨U ∩ {y : X | ∃ i : X.Star v, y.val ∈ simplex i.val.val ∧
      ‖X.starCoord i y.val‖ ≤ D.ρ₁}ᶜ,hU.inter (X.nearClosed v D.ρ₁).isOpen_compl,⟨hxU,?_⟩,?_⟩
    · rintro ⟨i,hi,hir⟩
      exact absurd (far_of_not_near hx i hi) (not_le.mpr (hir.trans_lt D.ρ₁_lt))
    · have hP : ∀ y : X, (¬∃ i : X.Star v, y.val ∈ simplex i.val.val ∧
          ‖X.starCoord i y.val‖ ≤ D.ρ₁) → D.map y = st.P y := fun y hy =>
        D.map_far y fun i hi => le_of_lt (not_le.mp fun h => hy ⟨i,hi,h⟩)
      intro y hy z hz h
      rw [hP y hy.2,hP z hz.2] at h
      exact hinj hy.1 hz.1 h

theorem map_emb (h : IsEmbedding st.P) : IsEmbedding D.map := by
  have hA (x : X) (hx : x ∈ X.near v D.ρ) (y : X) (hy : y ∉ X.near v D.ρ) : D.map x ≠ D.map y := by
    intro he
    have h2 := D.map_far y fun i hi => D.ρ₁_lt.le.trans (far_of_not_near hy i hi)
    obtain ⟨i,hi,hir⟩ := hx
    rcases le_or_gt D.ρ₁ ‖X.starCoord i x.val‖ with h1 | h1
    · rw [D.map_star_far i x hi h1,h2] at he
      exact hy (h.injective he ▸ ⟨i,hi,hir⟩)
    · have h3 := D.emb h y hy
      rw [← h2,← he,D.map_star i x hi hir.le] at h3
      change _ < ‖D.A+_-D.A‖ at h3
      rw [add_sub_cancel_left] at h3
      linarith [D.G_norm_le i _ hir.le]
  have hinj : Function.Injective D.map := by
    intro x y he
    by_cases hx : x ∈ X.near v D.ρ
    · by_cases hy : y ∈ X.near v D.ρ
      · exact D.map_injOn hx hy he
      · exact absurd he (hA x hx y hy)
    · by_cases hy : y ∈ X.near v D.ρ
      · exact absurd he.symm (hA y hy x hx)
      · rw [D.map_far x fun i hi => D.ρ₁_lt.le.trans (far_of_not_near hx i hi),
          D.map_far y fun i hi => D.ρ₁_lt.le.trans (far_of_not_near hy i hi)] at he
        exact h.injective he
  exact (D.map.continuous.isClosedEmbedding hinj).isEmbedding

/-- The new map is short in every chart. -/
theorem map_short (σ : X.K.faces) (x y : X) (hx : x.val ∈ simplex σ.val)
    (hy : y.val ∈ simplex σ.val) :
    dist (D.map x) (D.map y) ≤ dist (X.chart σ x.val) (X.chart σ y.val) := by
  by_cases hσ : v ∉ σ.val
  · rw [D.map_off σ hσ x hx,D.map_off σ hσ y hy]; exact st.P_short σ x y hx hy
  push_neg at hσ
  let i : X.Star v := ⟨σ,hσ⟩
  have hball : ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
      ‖X.starCoord i x.val‖ ≤ D.ρ → ‖X.starCoord i y.val‖ ≤ D.ρ →
      dist (D.map x) (D.map y) ≤ dist (X.chart σ x.val) (X.chart σ y.val) := by
    intro x y hx hy hxr hyr
    rw [D.map_star i x hx hxr,D.map_star i y hy hyr,dist_add_left,dist_eq_norm,dist_eq_norm]
    refine (D.germ.short i _ _ hxr hyr).trans ?_
    unfold Polyhedron.starCoord
    rw [sub_sub_sub_cancel_right]
    exact mul_le_of_le_one_left (norm_nonneg _) D.c_lt.le
  have key : ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
      ‖X.starCoord i y.val‖ ≤ ‖X.starCoord i x.val‖ →
      dist (D.map x) (D.map y) ≤ dist (X.chart σ x.val) (X.chart σ y.val) := by
    intro x y hx hy hle
    rcases le_or_gt ‖X.starCoord i x.val‖ D.ρ with h1 | h1
    · exact hball x y hx hy h1 (hle.trans h1)
    rcases le_or_gt D.ρ₁ ‖X.starCoord i y.val‖ with h2 | h2
    · rw [D.map_star_far i x hx (D.ρ₁_lt.trans h1).le,D.map_star_far i y hy h2]
      exact st.P_short σ x y hx hy
    obtain ⟨w,hw,hwr⟩ : ∃ w ∈ segment ℝ y.val x.val, ‖X.starCoord i w‖ = D.ρ := by
      have := (convex_segment (𝕜 := ℝ) y.val x.val).isPreconnected.intermediate_value
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        (X.starCoord_continuous i).norm.continuousOn
      obtain ⟨w,hw,h⟩ := this (show D.ρ ∈ Icc ‖X.starCoord i y.val‖ ‖X.starCoord i x.val‖ from
        ⟨(h2.trans D.ρ₁_lt).le,h1.le⟩)
      exact ⟨w,hw,h⟩
    have hwσ : w ∈ simplex σ.val := (convex_convexHull ℝ _).segment_subset hy hx hw
    let w' : X := ⟨w,Set.mem_biUnion σ.property hwσ⟩
    have h3 := hball w' y hwσ hy hwr.le (h2.le.trans D.ρ₁_lt.le)
    have h4 : dist (D.map x) (D.map w') ≤ dist (X.chart σ x.val) (X.chart σ w) := by
      rw [D.map_star_far i x hx (D.ρ₁_lt.trans h1).le,
        D.map_star_far i w' hwσ (by change _ ≤ ‖X.starCoord i w‖; rw [hwr]; exact D.ρ₁_lt.le)]
      exact st.P_short σ x w' hx hwσ
    have h5 : X.chart σ w ∈ segment ℝ (X.chart σ y.val) (X.chart σ x.val) := by
      rw [← image_segment]; exact mem_image_of_mem _ hw
    have h6 := dist_add_dist_of_mem_segment h5
    have h7 := dist_triangle (D.map x) (D.map w') (D.map y)
    rw [dist_comm (X.chart σ y.val) (X.chart σ w),dist_comm (X.chart σ w) (X.chart σ x.val),
      dist_comm (X.chart σ y.val) (X.chart σ x.val)] at h6
    change dist (D.map w') (D.map y) ≤ dist (X.chart σ w) _ at h3
    linarith
  rcases le_total ‖X.starCoord i y.val‖ ‖X.starCoord i x.val‖ with h | h
  · exact key x y hx hy h
  · rw [dist_comm,dist_comm (X.chart σ x.val)]; exact key y x hy hx h

/-! ### The new exterior maps -/

open scoped Classical in
/-- New exterior maps. On the vertex itself only the derivative matters. -/
def ext (σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 N :=
  if h : v ∈ σ.val then
    if σ.val = {v} then D.A+D.V.h ⟨σ,h⟩ (y-X.chart σ v) else D.A+D.G ⟨σ,h⟩ (y-X.chart σ v)
  else st.extMap σ y

open scoped Classical in
/-- New exterior domains. -/
def extDom (σ : X.K.faces) : Set (PL.𝔼 n) :=
  if σ.val = {v} then ball (X.chart σ v) D.ρ else st.extDom σ

theorem ext_off (σ : X.K.faces) (h : v ∉ σ.val) : D.ext σ = st.extMap σ := by
  funext y; unfold ext; rw [dif_neg h]

theorem ext_star (i : X.Star v) (h : i.val.val ≠ {v}) (y : PL.𝔼 n) :
    D.ext i.val y = D.A+D.G i (y-X.chart i.val v) := by
  unfold ext; rw [dif_pos i.property,if_neg h]

theorem ext_vertex (i : X.Star v) (h : i.val.val = {v}) (y : PL.𝔼 n) :
    D.ext i.val y = D.A+D.V.h i (y-X.chart i.val v) := by
  unfold ext; rw [dif_pos i.property,if_pos h]

theorem extDom_ne (σ : X.K.faces) (h : σ.val ≠ {v}) : D.extDom σ = st.extDom σ := by
  unfold extDom; rw [if_neg h]

theorem extDom_off (σ : X.K.faces) (h : v ∉ σ.val) : D.extDom σ = st.extDom σ :=
  D.extDom_ne σ fun he => h (by rw [he]; simp)

theorem extDom_vertex (σ : X.K.faces) (h : σ.val = {v}) :
    D.extDom σ = ball (X.chart σ v) D.ρ := by
  unfold extDom; rw [if_pos h]

theorem ext_far (i : X.Star v) (h : i.val.val ≠ {v}) (y : PL.𝔼 n)
    (hy : D.ρ₁ ≤ ‖y-X.chart i.val v‖) : D.ext i.val y = st.extMap i.val y := by
  rw [D.ext_star i h,D.germ.outer i _ hy]
  unfold SkeletonState.starMap
  rw [add_sub_cancel]
  change D.A+(st.extMap i.val y-D.A) = _
  abel

theorem ext_center (i : X.Star v) : D.ext i.val (X.chart i.val v) = D.A := by
  by_cases h : i.val.val = {v}
  · rw [D.ext_vertex i h,sub_self,map_zero,add_zero]
  · rw [D.ext_star i h,sub_self,D.G_zero,add_zero]

theorem ext_norm_le (i : X.Star v) (y : PL.𝔼 n) (hy : ‖y-X.chart i.val v‖ ≤ D.ρ) :
    ‖D.ext i.val y-D.A‖ ≤ ‖y-X.chart i.val v‖ := by
  by_cases h : i.val.val = {v}
  · rw [D.ext_vertex i h,add_sub_cancel_left]; exact D.V.h_le i _
  · rw [D.ext_star i h,add_sub_cancel_left]; exact D.G_norm_le i _ hy

/-- Contact defects keep their signs. -/
theorem defect_cases (σ : X.K.faces) (y : PL.𝔼 n) (k : Fin st.numMarks)
    (hk : (st.marks k).p ∈ simplex σ.val) :
    contactDefect X σ (D.ext σ) (st.marks k) y = contactDefect X σ (st.extMap σ) (st.marks k) y ∨
      (contactDefect X σ (D.ext σ) (st.marks k) y < 0 ∧
        contactDefect X σ (st.extMap σ) (st.marks k) y < 0) := by
  by_cases hσ : v ∈ σ.val
  · rcases le_or_gt ‖y-X.chart σ v‖ D.ρ with h | h
    · exact Or.inr ⟨D.inactive ⟨σ,hσ⟩ _ y h (D.ext_norm_le ⟨σ,hσ⟩ y h) k hk,
        D.inactive ⟨σ,hσ⟩ _ y h (D.f_norm_le ⟨σ,hσ⟩ y h) k hk⟩
    · by_cases hv : σ.val = {v}
      · rw [hv,simplex_singleton_iff] at hk
        exact absurd hk (st.mark_ne_vertex D.face D.fresh k)
      · left
        unfold contactDefect
        rw [D.ext_far ⟨σ,hσ⟩ hv y (D.ρ₁_lt.trans h).le]
  · left; rw [D.ext_off σ hσ]

theorem defect_zero (σ : X.K.faces) (y : PL.𝔼 n) (k : Fin st.numMarks)
    (hk : (st.marks k).p ∈ simplex σ.val) :
    contactDefect X σ (D.ext σ) (st.marks k) y = 0 ↔
      contactDefect X σ (st.extMap σ) (st.marks k) y = 0 := by
  rcases D.defect_cases σ y k hk with h | h
  · rw [h]
  · exact ⟨fun h' => absurd h' h.1.ne,fun h' => absurd h' h.2.ne⟩

theorem defect_nonpos (σ : X.K.faces) (y : PL.𝔼 n) (k : Fin st.numMarks)
    (hk : (st.marks k).p ∈ simplex σ.val) :
    contactDefect X σ (D.ext σ) (st.marks k) y ≤ 0 ↔
      contactDefect X σ (st.extMap σ) (st.marks k) y ≤ 0 := by
  rcases D.defect_cases σ y k hk with h | h
  · rw [h]
  · exact ⟨fun _ => h.2.le,fun _ => h.1.le⟩

theorem defect_neg (σ : X.K.faces) (y : PL.𝔼 n) (k : Fin st.numMarks)
    (hk : (st.marks k).p ∈ simplex σ.val) :
    contactDefect X σ (D.ext σ) (st.marks k) y < 0 ↔
      contactDefect X σ (st.extMap σ) (st.marks k) y < 0 := by
  rcases D.defect_cases σ y k hk with h | h
  · rw [h]
  · exact ⟨fun _ => h.2,fun _ => h.1⟩

/-- An active point is outside the ball. -/
theorem active_far (i : X.Star v) (y : PL.𝔼 n) (k : Fin st.numMarks)
    (hk : (st.marks k).p ∈ simplex i.val.val)
    (h0 : contactDefect X i.val (D.ext i.val) (st.marks k) y = 0) :
    D.ρ < ‖y-X.chart i.val v‖ := by
  by_contra h
  push_neg at h
  exact absurd h0 (D.inactive i _ y h (D.ext_norm_le i y h) k hk).ne

theorem ext_eventually_far (i : X.Star v) (h : i.val.val ≠ {v}) (y : PL.𝔼 n)
    (hy : D.ρ ≤ ‖y-X.chart i.val v‖) : D.ext i.val =ᶠ[𝓝 y] st.extMap i.val := by
  have hU : {z : PL.𝔼 n | D.ρ₁ < ‖z-X.chart i.val v‖} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
      (D.ρ₁_lt.trans_le hy)
  filter_upwards [hU] with z hz using D.ext_far i h z (le_of_lt hz)

/-- Two descriptions of a new exterior value at a point of a face. -/
theorem ext_value (σ : X.K.faces) (x : PL.𝔼 X.m) (hx : x ∈ simplex σ.val)
    (hd : X.chart σ x ∈ D.extDom σ) :
    (∃ i : X.Star v, i.val = σ ∧ ‖X.starCoord i x‖ ≤ D.ρ ∧
      D.ext σ (X.chart σ x) = D.A+D.G i (X.starCoord i x)) ∨
    ((∀ i : X.Star v, x ∈ simplex i.val.val → D.ρ < ‖X.starCoord i x‖) ∧
      D.ext σ (X.chart σ x) = st.extMap σ (X.chart σ x) ∧ X.chart σ x ∈ st.extDom σ) := by
  by_cases hσ : v ∈ σ.val
  · let i : X.Star v := ⟨σ,hσ⟩
    by_cases hv : σ.val = {v}
    · left
      have hxv : x = v := by rwa [hv,simplex_singleton_iff] at hx
      subst hxv
      refine ⟨i,rfl,?_,?_⟩
      · rw [X.starCoord_vertex,norm_zero]; exact D.ρ_pos.le
      · rw [X.starCoord_vertex,D.G_zero,add_zero]; exact D.ext_center i
    · rcases le_or_gt ‖X.starCoord i x‖ D.ρ with h | h
      · exact Or.inl ⟨i,rfl,h,D.ext_star i hv _⟩
      · refine Or.inr ⟨fun j hj => ?_,D.ext_far i hv _ (D.ρ₁_lt.trans h).le,?_⟩
        · rwa [X.starCoord_norm j i hj hx]
        · rwa [D.extDom_ne σ hv] at hd
  · right
    refine ⟨fun i hi => D.link i σ hσ x hi hx,by rw [D.ext_off σ hσ],?_⟩
    rwa [D.extDom_off σ hσ] at hd

theorem ext_compat (σ θ : X.K.faces) (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S) (x : PL.𝔼 X.m)
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) (hd : X.chart σ x ∈ D.extDom σ)
    (hd' : X.chart θ x ∈ D.extDom θ) : D.ext σ (X.chart σ x) = D.ext θ (X.chart θ x) := by
  rcases D.ext_value σ x hx hd with ⟨i,rfl,hi,h1⟩ | ⟨h1,h2,h3⟩
  · rcases D.ext_value θ x hx' hd' with ⟨j,rfl,_,h2⟩ | ⟨h2,_⟩
    · rw [h1,h2,D.coord_eq,D.coord_eq,D.germ.agree i j (x-v) (D.sector i hx) (D.sector j hx')
        (by rwa [← D.coord_eq])]
    · exact absurd (h2 i hx) (not_lt.mpr hi)
  · rcases D.ext_value θ x hx' hd' with ⟨j,rfl,hj,_⟩ | ⟨_,h5,h6⟩
    · exact absurd (h1 j hx') (not_lt.mpr hj)
    · rw [h2,h5]; exact st.extMap_compat σ θ hσ hθ x hx hx' h3 h6

/-- The new global map is the new exterior map on admissible points. -/
theorem map_eq_ext (σ : X.K.faces) (hσ : σ.val ∉ st.S) (x : X) (hx : x.val ∈ simplex σ.val)
    (ha : X.chart σ x.val ∈ st.extAdm σ) : D.map x = D.ext σ (X.chart σ x.val) := by
  by_cases hvσ : v ∈ σ.val
  · let i : X.Star v := ⟨σ,hvσ⟩
    by_cases hv : σ.val = {v}
    · have hxv : x.val = v := by rwa [hv,simplex_singleton_iff] at hx
      have h0 : X.starCoord i x.val = 0 := by rw [hxv]; exact X.starCoord_vertex i
      rw [D.map_star i x hx (by rw [h0,norm_zero]; exact D.ρ_pos.le),h0,D.G_zero,add_zero,hxv]
      exact (D.ext_center i).symm
    · rcases le_or_gt ‖X.starCoord i x.val‖ D.ρ with h | h
      · rw [D.map_star i x hx h]; exact (D.ext_star i hv _).symm
      · rw [D.map_star_far i x hx (D.ρ₁_lt.trans h).le,st.P_eq_extMap σ hσ x hx ha]
        exact (D.ext_far i hv _ (D.ρ₁_lt.trans h).le).symm
  · rw [D.map_off σ hvσ x hx,D.ext_off σ hvσ]; exact st.P_eq_extMap σ hσ x hx ha

end VertexMove
end PL

module

public import MathlibImports

@[expose] public section

/-! New marks on a processed face (§8): the vertices of the exact cells of a
piecewise isometric map in the slice of the face. A vertex is determined by
the affine formulas which occur near it and by its old active marks, so
their number is bounded locally by the number of formulas. -/

noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace PL

abbrev 𝔼' (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d N : ℕ} {ι : Type} [Fintype ι]

/-- Squared defect of a mark. -/
def markDef (p : 𝔼' d) (q : 𝔼' N) (x : 𝔼' d) (z : 𝔼' N) : ℝ := ‖x-p‖^2-‖z-q‖^2

theorem markDef_line (p x v : 𝔼' d) (q z w : 𝔼' N) (h : ‖w‖ = ‖v‖) (t : ℝ) :
    markDef p q (x+t • v) (z+t • w) =
      markDef p q x z+2*t*(⟪v,x-p⟫-⟪w,z-q⟫) := by
  unfold markDef
  have h1 : x+t • v-p = (x-p)+t • v := by abel
  have h2 : z+t • w-q = (z-q)+t • w := by abel
  rw [h1,h2,norm_add_sq_real,norm_add_sq_real,norm_smul,norm_smul,h,inner_smul_right,
    inner_smul_right,real_inner_comm v,real_inner_comm w]
  ring

theorem markDef_nonneg {p x : 𝔼' d} {q z : 𝔼' N} : 0 ≤ markDef p q x z ↔ ‖z-q‖ ≤ ‖x-p‖ := by
  unfold markDef
  rw [sub_nonneg]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

theorem markDef_zero {p x : 𝔼' d} {q z : 𝔼' N} : markDef p q x z = 0 ↔ ‖z-q‖ = ‖x-p‖ := by
  unfold markDef
  rw [sub_eq_zero,eq_comm]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- A piecewise isometric short map near the compact set of its admissible
points in the slice `H`. All exact chords from admissible points are shorter
than `r`. -/
structure ExactRun (d N : ℕ) (ι : Type) [Fintype ι] where
  U : 𝔼' d → 𝔼' N
  D : Set (𝔼' d)
  num : ℕ
  Q : Fin num → Set (𝔼' d)
  B : Fin num → (𝔼' d →ᵃ[ℝ] 𝔼' N)
  closed : ∀ i, IsClosed (Q i)
  isom : ∀ i, Isometry (B i)
  formula : ∀ i, ∀ x ∈ Q i, U x = B i x
  cover : D ⊆ ⋃ i,Q i
  compact : IsCompact D
  short : ∀ x ∈ D, ∀ y ∈ D, dist (U x) (U y) ≤ dist x y
  p : ι → 𝔼' d
  q : ι → 𝔼' N
  H : Submodule ℝ (𝔼' d)
  r : ℝ
  r_pos : 0 < r
  ball : ∀ x ∈ D, x ∈ H → (∀ i, ‖U x-q i‖ ≤ ‖x-p i‖) → closedBall x r ⊆ D
  chord : ∀ x ∈ D, x ∈ H → (∀ i, ‖U x-q i‖ ≤ ‖x-p i‖) →
    ∀ y ∈ D, y ∈ H → (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) →
    dist (U x) (U y) = dist x y → dist x y < r

namespace ExactRun
variable (R : ExactRun d N ι)

/-- Admissible points of the slice. -/
def adm : Set (𝔼' d) := {x | x ∈ R.D ∧ x ∈ R.H ∧ ∀ i, ‖R.U x-R.q i‖ ≤ ‖x-R.p i‖}

/-- Exact old marks. -/
def act (x : 𝔼' d) : Set ι := {i | ‖R.U x-R.q i‖ = ‖x-R.p i‖}

/-- Affine formulas which hold on open sets accumulating at `x`. -/
def forms (x : 𝔼' d) : Set (𝔼' d →ᵃ[ℝ] 𝔼' N) :=
  {f | f ∈ range R.B ∧ x ∈ closure (interior {z | z ∈ R.D ∧ R.U z = f z})}

/-- Directions in the slice which keep all formulas and all exact marks. -/
def free (x : 𝔼' d) : Set (𝔼' d) :=
  {v | v ∈ R.H ∧ (∀ f ∈ R.forms x, ∀ g ∈ R.forms x, f.linear v = g.linear v) ∧
    ∀ f ∈ R.forms x, ∀ i ∈ R.act x, ⟪v,x-R.p i⟫ = ⟪f.linear v,R.U x-R.q i⟫}

/-- The new marks. -/
def verts : Set (𝔼' d) := {a | a ∈ R.adm ∧ ∀ v ∈ R.free a, v = 0}

theorem cont : ContinuousOn R.U R.D := by
  have h : LipschitzOnWith 1 R.U R.D := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simpa using R.short x hx y hy
  exact h.continuousOn

theorem adm_compact : IsCompact R.adm := by
  have h : R.adm = R.D ∩ ((R.H : Set (𝔼' d)) ∩
      ⋂ i, {x ∈ R.D | ‖R.U x-R.q i‖ ≤ ‖x-R.p i‖}) ∪ (R.adm ∩ ∅) := by
    ext x
    simp only [adm,mem_ofPred_eq,mem_union,mem_inter_iff,mem_iInter,SetLike.mem_coe,
      mem_empty_iff_false,and_false,or_false]
    exact ⟨fun h => ⟨h.1,h.2.1,fun i => ⟨h.1,h.2.2 i⟩⟩,fun h => ⟨h.1,h.2.1,fun i => (h.2.2 i).2⟩⟩
  rw [h,inter_empty,union_empty]
  apply R.compact.inter_right
  apply (Submodule.closed_of_finiteDimensional R.H).inter
  apply isClosed_iInter
  intro i
  exact R.compact.isClosed.isClosed_le ((R.cont.sub continuousOn_const).norm)
    ((continuousOn_id.sub continuousOn_const).norm)

theorem form_isom {x : 𝔼' d} {f : 𝔼' d →ᵃ[ℝ] 𝔼' N} (hf : f ∈ R.forms x) : Isometry f := by
  obtain ⟨⟨i,rfl⟩,_⟩ := hf
  exact R.isom i

theorem norm_linear {f : 𝔼' d →ᵃ[ℝ] 𝔼' N} (hf : Isometry f) (v : 𝔼' d) : ‖f.linear v‖ = ‖v‖ := by
  have h := hf.dist_eq v 0
  rw [dist_eq_norm,dist_eq_norm,sub_zero,← vsub_eq_sub (f v),← AffineMap.linear_apply_vsub] at h
  simpa using h

theorem affine_line (f : 𝔼' d →ᵃ[ℝ] 𝔼' N) (x v : 𝔼' d) (t : ℝ) :
    f (x+t • v) = f x+t • f.linear v := by
  have h := f.map_vadd x (t • v)
  simp only [vadd_eq_add,map_smul] at h
  rw [add_comm x,h,add_comm]

theorem linear_sub (f : 𝔼' d →ᵃ[ℝ] 𝔼' N) (x y : 𝔼' d) : f.linear (y-x) = f y-f x := by
  rw [← vsub_eq_sub y x,AffineMap.linearMap_vsub,vsub_eq_sub]

/-- A formula near `x` holds at `x`. -/
theorem form_eq {x : 𝔼' d} (hx : x ∈ R.D) {f : 𝔼' d →ᵃ[ℝ] 𝔼' N} (hf : f ∈ R.forms x) :
    R.U x = f x := by
  have hc : IsClosed {z | z ∈ R.D ∧ R.U z = f z} := by
    have h : {z | z ∈ R.D ∧ R.U z = f z} = {z ∈ R.D | R.U z = f z} := rfl
    rw [h]
    exact R.compact.isClosed.isClosed_eq R.cont (R.form_isom hf).continuous.continuousOn
  exact (hc.closure_subset_iff.mpr interior_subset hf.2).2

/-- Near an interior point the map is given by the formulas of the point. -/
theorem near {x : 𝔼' d} (hx : R.D ∈ 𝓝 x) : ∀ᶠ z in 𝓝 x, ∃ f ∈ R.forms x, R.U z = f z := by
  classical
  let C (i : Fin R.num) : Set (𝔼' d) := {z | z ∈ R.D ∧ R.U z = R.B i z}
  have hC (i) : IsClosed (C i) :=
    R.compact.isClosed.isClosed_eq R.cont (R.isom i).continuous.continuousOn
  -- every interior point of `D` is in the closure of the interior of a piece
  have hd : ∀ z ∈ interior R.D, ∃ i, z ∈ closure (interior (C i)) := by
    intro z hz
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ interior R.D ∧ ∀ i, w ∉ closure (interior (C i)) :=
      (isOpen_interior.eventually_mem hz).and
        (eventually_all.mpr fun i => isClosed_closure.isOpen_compl.eventually_mem (hcon i))
    obtain ⟨O,hO,hOo,hzO⟩ := _root_.eventually_nhds_iff.mp h1
    have h2 : (O ⊆ ⋃ i,C i) := by
      intro w hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp (R.cover (interior_subset (hO w hw).1))
      exact mem_iUnion.mpr ⟨i,interior_subset (hO w hw).1,R.formula i w hi⟩
    -- Baire argument for finitely many closed sets
    have h3 : (interior (⋃ i,C i)).Nonempty := ⟨z,mem_interior.mpr ⟨O,h2,hOo,hzO⟩⟩
    have h4 : ∀ s : Finset (Fin R.num), ∀ W : Set (𝔼' d), IsOpen W → W.Nonempty →
        W ⊆ ⋃ i ∈ s,C i → ∃ i ∈ s, (interior (C i) ∩ W).Nonempty := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro W _ hne hW
        obtain ⟨w,hw⟩ := hne
        simpa using hW hw
      | insert i s his ih =>
        intro W hWo hne hW
        by_cases h : W ⊆ C i
        · obtain ⟨w,hw⟩ := hne
          exact ⟨i,Finset.mem_insert_self _ _,w,mem_interior.mpr ⟨W,h,hWo,hw⟩,hw⟩
        · obtain ⟨w,hw,hwi⟩ := not_subset.mp h
          obtain ⟨j,hj,v,hv,hv'⟩ := ih (W ∩ (C i)ᶜ) (hWo.inter (hC i).isOpen_compl) ⟨w,hw,hwi⟩ (by
            intro v hv
            obtain ⟨j,hj,hvj⟩ := mem_iUnion₂.mp (hW hv.1)
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact (hv.2 hvj).elim
            · exact mem_iUnion₂.mpr ⟨j,hj,hvj⟩)
          exact ⟨j,Finset.mem_insert_of_mem hj,v,hv,hv'.1⟩
    obtain ⟨i,_,w,hw,hwO⟩ := h4 Finset.univ O hOo ⟨z,hzO⟩ (by simpa using h2)
    exact (hO w hwO).2 i (subset_closure hw)
  have h1 : ∀ᶠ z in 𝓝 x, z ∈ interior R.D := (isOpen_interior.eventually_mem (mem_interior_iff_mem_nhds.mpr hx))
  have h2 : ∀ᶠ z in 𝓝 x, ∀ i, x ∉ closure (interior (C i)) → z ∉ closure (interior (C i)) :=
    eventually_all.mpr fun i => by
      by_cases h : x ∈ closure (interior (C i))
      · exact Eventually.of_forall fun _ h' => (h' h).elim
      · exact (isClosed_closure.isOpen_compl.eventually_mem h).mono fun _ hz _ => hz
  filter_upwards [h1,h2] with z hz hz2
  obtain ⟨i,hi⟩ := hd z hz
  refine ⟨R.B i,⟨⟨i,rfl⟩,?_⟩,((hC i).closure_subset_iff.mpr interior_subset hi).2⟩
  by_contra hcon
  exact hz2 i hcon hi

theorem forms_nonempty {x : 𝔼' d} (hx : R.D ∈ 𝓝 x) : (R.forms x).Nonempty := by
  obtain ⟨f,hf,_⟩ := (R.near hx).self_of_nhds
  exact ⟨f,hf⟩

theorem adm_nhds {x : 𝔼' d} (hx : x ∈ R.adm) : R.D ∈ 𝓝 x :=
  mem_of_superset (closedBall_mem_nhds x R.r_pos) (R.ball x hx.1 hx.2.1 hx.2.2)

/-- On an exact chord inside `D` a formula which holds at the ends holds on
the whole chord. -/
theorem chord_formula {x y : 𝔼' d} (hs : segment ℝ x y ⊆ R.D) {f : 𝔼' d →ᵃ[ℝ] 𝔼' N}
    (hf : Isometry f) (hx : R.U x = f x) (hy : R.U y = f y) {z : 𝔼' d} (hz : z ∈ segment ℝ x y) :
    R.U z = f z := by
  have hxD := hs (left_mem_segment ℝ x y)
  have hyD := hs (right_mem_segment ℝ x y)
  have h1 := R.short x hxD z (hs hz)
  have h2 := R.short z (hs hz) y hyD
  rw [hx] at h1; rw [hy] at h2
  have h3 := dist_add_dist_of_mem_segment hz
  have h4 := dist_triangle (f x) (R.U z) (f y)
  rw [hf.dist_eq] at h4
  have e1 : dist (f x) (R.U z) = dist x z := le_antisymm h1 (by linarith)
  have e2 : dist (R.U z) (f y) = dist z y := le_antisymm h2 (by linarith)
  -- equality in the triangle inequality in a strictly convex space
  have hw : f z ∈ segment ℝ (f x) (f y) := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
    exact ⟨a,b,ha,hb,hab,(Convex.combo_affine_apply hab).symm⟩
  by_cases hxy : x = y
  · subst hxy
    rw [segment_same] at hz
    rw [mem_singleton_iff.mp hz]; exact hx
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have hb' : b = 1-a := by linarith
  subst hb'
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have h5 : dist x (a • x+(1-a) • y) = (1-a)*dist x y := by
    rw [dist_eq_norm,show x-(a • x+(1-a) • y) = (1-a) • (x-y) by module,norm_smul,
      Real.norm_of_nonneg hb,dist_eq_norm]
  have h6 : dist (a • x+(1-a) • y) y = (1-(1-a))*dist x y := by
    rw [dist_eq_norm,show a • x+(1-a) • y-y = a • (x-y) by module,norm_smul,
      Real.norm_of_nonneg ha,dist_eq_norm]
    ring
  have h7 : R.U (a • x+(1-a) • y) = AffineMap.lineMap (f x) (f y) (1-a) := by
    apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
    · rw [e1,h5,hf.dist_eq]
    · rw [e2,h6,hf.dist_eq]
  rw [h7,AffineMap.lineMap_apply_module]
  rw [Convex.combo_affine_apply hab]
  congr 2; ring

/-- Exact chord between two admissible points with one common formula. -/
theorem adm_segment {x y : 𝔼' d} (hx : x ∈ R.adm) (hy : y ∈ R.adm) {f : 𝔼' d →ᵃ[ℝ] 𝔼' N}
    (hf : Isometry f) (hxf : R.U x = f x) (hyf : R.U y = f y) :
    y ∈ closedBall x R.r := by
  rw [mem_closedBall,dist_comm]
  exact (R.chord x hx.1 hx.2.1 hx.2.2 y hy.1 hy.2.1 hy.2.2 (by rw [hxf,hyf,hf.dist_eq])).le

/-- The exact cell of an admissible point. -/
def cell (y : 𝔼' d) : Set (𝔼' d) :=
  {x | x ∈ R.adm ∧ (∀ f ∈ R.forms y, R.U x = f x) ∧ R.act y ⊆ R.act x}

theorem self_mem_cell {y : 𝔼' d} (hy : y ∈ R.adm) : y ∈ R.cell y :=
  ⟨hy,fun _ hf => R.form_eq hy.1 hf,Subset.rfl⟩

theorem cell_sub_ball {y x : 𝔼' d} (hy : y ∈ R.adm) (hx : x ∈ R.cell y) : x ∈ closedBall y R.r := by
  obtain ⟨f,hf⟩ := R.forms_nonempty (R.adm_nhds hy)
  exact R.adm_segment hy hx.1 (R.form_isom hf) (R.form_eq hy.1 hf) (hx.2.1 f hf)

theorem cell_compact (y : 𝔼' d) : IsCompact (R.cell y) := by
  have h : R.cell y = R.adm ∩ ((⋂ f ∈ R.forms y, {x ∈ R.D | R.U x = f x}) ∩
      ⋂ i ∈ R.act y, {x ∈ R.D | ‖R.U x-R.q i‖ = ‖x-R.p i‖}) := by
    ext x
    simp only [cell,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor
    · intro h
      exact ⟨h.1,fun f hf => ⟨h.1.1,h.2.1 f hf⟩,fun i hi => ⟨h.1.1,h.2.2 hi⟩⟩
    · intro h
      exact ⟨h.1,fun f hf => (h.2.1 f hf).2,fun i hi => (h.2.2 i hi).2⟩
  rw [h]
  apply R.adm_compact.inter_right
  apply IsClosed.inter
  · exact isClosed_biInter fun f hf =>
      R.compact.isClosed.isClosed_eq R.cont (R.form_isom hf).continuous.continuousOn
  · exact isClosed_biInter fun i _ => R.compact.isClosed.isClosed_eq
      ((R.cont.sub continuousOn_const).norm) ((continuousOn_id.sub continuousOn_const).norm)

theorem cell_convex {y : 𝔼' d} (hy : y ∈ R.adm) : Convex ℝ (R.cell y) := by
  intro x hx x' hx' a b ha hb hab
  obtain ⟨f,hf⟩ := R.forms_nonempty (R.adm_nhds hy)
  have hsD : segment ℝ x x' ⊆ R.D :=
    ((convex_closedBall y R.r).segment_subset (R.cell_sub_ball hy hx) (R.cell_sub_ball hy hx')).trans
      (R.ball y hy.1 hy.2.1 hy.2.2)
  have hz : a • x+b • x' ∈ segment ℝ x x' := ⟨a,b,ha,hb,hab,rfl⟩
  have hfz (g) (hg : g ∈ R.forms y) : R.U (a • x+b • x') = g (a • x+b • x') :=
    R.chord_formula hsD (R.form_isom hg) (hx.2.1 g hg) (hx'.2.1 g hg) hz
  -- defects are affine along the chord
  have hl : a • x+b • x' = x+b • (x'-x) := by
    have : a = 1-b := by linarith
    rw [this]; module
  have hUv : R.U (a • x+b • x') = R.U x+b • (R.U x'-R.U x) := by
    rw [hfz f hf,hx.2.1 f hf,hx'.2.1 f hf,hl,affine_line,linear_sub]
  have hdef (i) : markDef (R.p i) (R.q i) (a • x+b • x') (R.U (a • x+b • x')) =
      a*markDef (R.p i) (R.q i) x (R.U x)+b*markDef (R.p i) (R.q i) x' (R.U x') := by
    have hn : ‖R.U x'-R.U x‖ = ‖x'-x‖ := by
      rw [hx.2.1 f hf,hx'.2.1 f hf,← dist_eq_norm,← dist_eq_norm,(R.form_isom hf).dist_eq]
    have h1 := markDef_line (R.p i) x (x'-x) (R.q i) (R.U x) (R.U x'-R.U x) hn b
    have h2 := markDef_line (R.p i) x (x'-x) (R.q i) (R.U x) (R.U x'-R.U x) hn 1
    rw [one_smul,one_smul,add_sub_cancel,add_sub_cancel] at h2
    rw [hl]
    rw [hl] at hUv
    rw [hUv,h1,h2,show a = 1-b by linarith]
    ring
  refine ⟨⟨hsD hz,R.H.add_mem (R.H.smul_mem _ hx.1.2.1) (R.H.smul_mem _ hx'.1.2.1),fun i => ?_⟩,
    hfz,fun i hi => ?_⟩
  · rw [← markDef_nonneg,hdef]
    exact add_nonneg (mul_nonneg ha (markDef_nonneg.mpr (hx.1.2.2 i)))
      (mul_nonneg hb (markDef_nonneg.mpr (hx'.1.2.2 i)))
  · change ‖_‖ = ‖_‖
    rw [← markDef_zero,hdef,markDef_zero.mpr (hx.2.2 hi),markDef_zero.mpr (hx'.2.2 hi)]
    ring

/-- All formulas of `y` are formulas of every point of its cell. -/
theorem forms_cell {y a : 𝔼' d} (hy : y ∈ R.adm) (ha : a ∈ R.cell y) : R.forms y ⊆ R.forms a := by
  intro f hf
  refine ⟨hf.1,?_⟩
  have hiso := R.form_isom hf
  -- the ball around `y` which contains `a` in its interior up to closure
  have hya : dist y a < R.r := by
    exact R.chord y hy.1 hy.2.1 hy.2.2 a ha.1.1 ha.1.2.1 ha.1.2.2 (by
      rw [R.form_eq hy.1 hf,ha.2.1 f hf,hiso.dist_eq])
  let O := interior {z | z ∈ R.D ∧ R.U z = f z} ∩ Metric.ball y R.r
  have hO : IsOpen O := isOpen_interior.inter isOpen_ball
  have hyO : y ∈ closure O := by
    rw [mem_closure_iff_nhds]
    intro t ht
    have h1 := mem_closure_iff_nhds.mp hf.2 (t ∩ Metric.ball y R.r)
      (inter_mem ht (ball_mem_nhds y R.r_pos))
    obtain ⟨z,hz,hz'⟩ := h1
    exact ⟨z,hz.1,hz',hz.2⟩
  obtain ⟨w,hw⟩ : O.Nonempty := closure_nonempty_iff.mp ⟨y,hyO⟩
  -- the cone from `a`
  have hcone : ∀ t ∈ Ioc (0:ℝ) 1, (fun z => a+t • (z-a)) '' O ⊆ {z | z ∈ R.D ∧ R.U z = f z} := by
    rintro t ht _ ⟨z,hz,rfl⟩
    have hzs : a+t • (z-a) ∈ segment ℝ a z := by
      rw [segment_eq_image']; exact ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩
    have hsD : segment ℝ a z ⊆ R.D := by
      refine ((convex_closedBall y R.r).segment_subset ?_ (ball_subset_closedBall hz.2)).trans
        (R.ball y hy.1 hy.2.1 hy.2.2)
      rw [mem_closedBall,dist_comm]; exact hya.le
    exact ⟨hsD hzs,R.chord_formula hsD hiso (ha.2.1 f hf) (interior_subset hz.1).2 hzs⟩
  rw [mem_closure_iff_nhds]
  intro s hs
  have hlim : Tendsto (fun t : ℝ => a+t • (w-a)) (𝓝[>] 0) (𝓝 a) := by
    have h : Continuous (fun t : ℝ => a+t • (w-a)) := by fun_prop
    have := h.tendsto 0
    simp only [zero_smul,add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := ((hlim.eventually_mem hs).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  refine ⟨_,ht,?_⟩
  apply mem_interior.mpr
  refine ⟨_,hcone t ht',?_,mem_image_of_mem _ hw⟩
  have hopen : IsOpenMap (fun z : 𝔼' d => a+t • (z-a)) :=
    (((Homeomorph.subRight a).trans (Homeomorph.smulOfNeZero t ht'.1.ne')).trans
      (Homeomorph.addLeft a)).isOpenMap
  exact hopen _ hO

/-- Extreme points of a cell are new marks. -/
theorem extreme_vert {y a : 𝔼' d} (hy : y ∈ R.adm) (ha : a ∈ extremePoints ℝ (R.cell y)) :
    a ∈ R.verts := by
  have haZ := ha.1
  refine ⟨haZ.1,fun v hv => ?_⟩
  by_contra hv0
  have hDa := R.adm_nhds haZ.1
  obtain ⟨f₀,hf₀⟩ := R.forms_nonempty hDa
  have hiso₀ := R.form_isom hf₀
  -- small steps in both directions stay in the cell
  have hstep : ∀ᶠ t in 𝓝 (0:ℝ), a+t • v ∈ R.cell y := by
    have hlim : Tendsto (fun t : ℝ => a+t • v) (𝓝 0) (𝓝 a) := by
      have h : Continuous (fun t : ℝ => a+t • v) := by fun_prop
      have := h.tendsto 0
      simpa using this
    have hUt : ∀ᶠ t in 𝓝 (0:ℝ), ∀ f ∈ R.forms a, R.U (a+t • v) = f (a+t • v) := by
      filter_upwards [hlim.eventually (R.near hDa)] with t ht f hf
      obtain ⟨g,hg,hgt⟩ := ht
      rw [hgt,affine_line,affine_line,← R.form_eq haZ.1.1 hf,← R.form_eq haZ.1.1 hg,
        hv.2.1 f hf g hg]
    have hmd (t : ℝ) (ht : ∀ f ∈ R.forms a, R.U (a+t • v) = f (a+t • v)) (i) :
        markDef (R.p i) (R.q i) (a+t • v) (R.U (a+t • v)) =
          markDef (R.p i) (R.q i) a (R.U a)+
            2*t*(⟪v,a-R.p i⟫-⟪f₀.linear v,R.U a-R.q i⟫) := by
      rw [ht f₀ hf₀,affine_line,← R.form_eq haZ.1.1 hf₀]
      exact markDef_line _ _ _ _ _ _ (norm_linear hiso₀ v) t
    have hadm : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 ≤ markDef (R.p i) (R.q i) (a+t • v) (R.U (a+t • v)) := by
      rw [eventually_all]
      intro i
      by_cases hi : i ∈ R.act a
      · filter_upwards [hUt] with t ht
        rw [hmd t ht,hv.2.2 f₀ hf₀ i hi,sub_self,mul_zero,add_zero]
        exact markDef_nonneg.mpr (haZ.1.2.2 i)
      · have h1 : 0 < markDef (R.p i) (R.q i) a (R.U a) := by
          apply lt_of_le_of_ne (markDef_nonneg.mpr (haZ.1.2.2 i))
          intro h
          exact hi (markDef_zero.mp h.symm)
        have h2 : Continuous (fun t : ℝ => markDef (R.p i) (R.q i) a (R.U a)+
            2*t*(⟪v,a-R.p i⟫-⟪f₀.linear v,R.U a-R.q i⟫)) := by fun_prop
        have h3 := h2.tendsto 0
        simp only [mul_zero,zero_mul,add_zero] at h3
        filter_upwards [hUt,h3.eventually_const_lt h1] with t ht ht'
        rw [hmd t ht]; exact ht'.le
    filter_upwards [hUt,hadm,hlim.eventually_mem hDa] with t ht ht' htD
    refine ⟨⟨htD,R.H.add_mem haZ.1.2.1 (R.H.smul_mem _ hv.1),fun i => markDef_nonneg.mp (ht' i)⟩,
      fun f hf => ht f (R.forms_cell hy haZ hf),fun i hi => ?_⟩
    change ‖_‖ = ‖_‖
    have hia := haZ.2.2 hi
    rw [← markDef_zero,hmd t ht,hv.2.2 f₀ hf₀ i hia,sub_self,mul_zero,add_zero]
    exact markDef_zero.mpr hia
  have hstep' : ∀ᶠ t in 𝓝 (0:ℝ), a+(-t) • v ∈ R.cell y := by
    have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
    exact this.eventually hstep
  obtain ⟨t,⟨h1,h2⟩,ht⟩ :=
    (((hstep.and hstep').filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  have hmid : a ∈ openSegment ℝ (a+t • v) (a+(-t) • v) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  have h3 := ha.2 h1 h2 hmid
  have h4 : t • v = 0 := by simpa using h3
  exact hv0 ((smul_eq_zero.mp h4).resolve_left (ne_of_gt ht))

/-- A new mark is determined by its formulas and exact old marks. -/
theorem vert_unique {a a' : 𝔼' d} (ha : a ∈ R.verts) (ha' : a' ∈ R.verts)
    (hf : R.forms a = R.forms a') (hact : R.act a = R.act a') : a = a' := by
  have hv : a'-a ∈ R.free a := by
    refine ⟨R.H.sub_mem ha'.1.2.1 ha.1.2.1,fun f h g h' => ?_,fun f h i hi => ?_⟩
    · rw [linear_sub,linear_sub,← R.form_eq ha.1.1 h,← R.form_eq ha.1.1 h',
        ← R.form_eq ha'.1.1 (hf ▸ h),← R.form_eq ha'.1.1 (hf ▸ h')]
    · have hiso := R.form_isom h
      have h1 := markDef_line (R.p i) a (a'-a) (R.q i) (R.U a) (f.linear (a'-a))
        (norm_linear hiso _) 1
      rw [one_smul,one_smul,add_sub_cancel,linear_sub,R.form_eq ha.1.1 h,add_sub_cancel,
        ← R.form_eq ha.1.1 h,← R.form_eq ha'.1.1 (hf ▸ h),markDef_zero.mpr hi,
        markDef_zero.mpr (show i ∈ R.act a' from hact ▸ hi)] at h1
      rw [linear_sub,← R.form_eq ha.1.1 h,← R.form_eq ha'.1.1 (hf ▸ h)]
      linarith
  exact (sub_eq_zero.mp (ha.2 _ hv)).symm

theorem forms_finite (x : 𝔼' d) : (R.forms x).Finite := (finite_range R.B).subset fun _ h => h.1

/-- Counting new marks whose formulas and exact marks are in given finite sets. -/
theorem vert_count (S : Set (𝔼' d)) (hS : S ⊆ R.verts) (ℬ : Finset (𝔼' d →ᵃ[ℝ] 𝔼' N))
    (hℬ : ∀ a ∈ S, R.forms a ⊆ ℬ) (I : Finset ι) (hI : ∀ a ∈ S, R.act a ⊆ I) :
    S.Finite ∧ S.ncard ≤ 2^(ℬ.card+I.card) := by
  classical
  let φ (a : 𝔼' d) : Set (𝔼' d →ᵃ[ℝ] 𝔼' N) × Set ι := (R.forms a,R.act a)
  have hinj : InjOn φ S := fun a ha a' ha' h =>
    R.vert_unique (hS ha) (hS ha') (congrArg Prod.fst h) (congrArg Prod.snd h)
  let T : Finset (Set (𝔼' d →ᵃ[ℝ] 𝔼' N) × Set ι) :=
    (Finset.image (fun s : Finset (𝔼' d →ᵃ[ℝ] 𝔼' N) => (↑s : Set (𝔼' d →ᵃ[ℝ] 𝔼' N))) ℬ.powerset) ×ˢ
      (Finset.image (fun s : Finset ι => (↑s : Set ι)) I.powerset)
  have hmaps : MapsTo φ S (T : Set (Set (𝔼' d →ᵃ[ℝ] 𝔼' N) × Set ι)) := by
    intro a ha
    have h1 : (R.forms a).Finite := ℬ.finite_toSet.subset (hℬ a ha)
    have h2 : (R.act a).Finite := I.finite_toSet.subset (hI a ha)
    apply Finset.mem_coe.mpr
    refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨h1.toFinset,?_,h1.coe_toFinset⟩,
      Finset.mem_image.mpr ⟨h2.toFinset,?_,h2.coe_toFinset⟩⟩
    · exact Finset.mem_powerset.mpr fun f hf => Finset.mem_coe.mp (hℬ a ha (h1.mem_toFinset.mp hf))
    · exact Finset.mem_powerset.mpr fun i hi => Finset.mem_coe.mp (hI a ha (h2.mem_toFinset.mp hi))
  refine ⟨Finite.of_finite_image ((Finset.finite_toSet T).subset hmaps.image_subset) hinj,?_⟩
  calc
    S.ncard = (φ '' S).ncard := hinj.ncard_image.symm
    _ ≤ (T : Set _).ncard := ncard_le_ncard hmaps.image_subset (Finset.finite_toSet T)
    _ = T.card := ncard_coe_finset T
    _ ≤ 2^ℬ.card*2^I.card := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (Finset.card_image_le.trans (Finset.card_powerset _).le)
        (Finset.card_image_le.trans (Finset.card_powerset _).le)
    _ = _ := (pow_add 2 _ _).symm

theorem verts_finite : R.verts.Finite := by
  classical
  exact (R.vert_count R.verts Subset.rfl (finite_range R.B).toFinset
    (fun a _ f hf => by simpa using hf.1) Finset.univ (fun _ _ => by simp)).1

/-- An admissible point is a convex combination of new marks in its cell. -/
theorem mem_hull {y : 𝔼' d} (hy : y ∈ R.adm) : y ∈ convexHull ℝ (R.verts ∩ R.cell y) := by
  have h1 := closure_convexHull_extremePoints (R.cell_compact y) (R.cell_convex hy)
  have h2 : extremePoints ℝ (R.cell y) ⊆ R.verts ∩ R.cell y :=
    fun a ha => ⟨R.extreme_vert hy ha,ha.1⟩
  have h3 : IsClosed (convexHull ℝ (R.verts ∩ R.cell y)) :=
    ((R.verts_finite.inter_of_left _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have h4 : R.cell y ⊆ convexHull ℝ (R.verts ∩ R.cell y) := by
    intro x hx
    rw [← h1] at hx
    exact h3.closure_subset_iff.mpr (convexHull_mono h2) hx
  exact h4 (R.self_mem_cell hy)

/-- Points of the cell of `y` are exact for the map near `y`. -/
theorem exact_near {y : 𝔼' d} (hy : y ∈ R.adm) :
    ∀ᶠ z in 𝓝 y, ∀ a ∈ R.cell y, ‖R.U z-R.U a‖ = ‖z-a‖ := by
  filter_upwards [R.near (R.adm_nhds hy)] with z hz a ha
  obtain ⟨f,hf,hfz⟩ := hz
  rw [hfz,ha.2.1 f hf,← dist_eq_norm,← dist_eq_norm,(R.form_isom hf).dist_eq]

/-- If all values near `a` are given by a finite set of formulas, this set
contains the formulas of `a`. -/
theorem forms_sub_of_near {a : 𝔼' d} {ℬ : Finset (𝔼' d →ᵃ[ℝ] 𝔼' N)}
    (h : ∀ᶠ z in 𝓝 a, ∃ f ∈ ℬ, R.U z = f z) : R.forms a ⊆ ℬ := by
  classical
  intro g hg
  obtain ⟨O,hO,hOo,haO⟩ := _root_.eventually_nhds_iff.mp h
  obtain ⟨w,hwO,hw⟩ := mem_closure_iff.mp hg.2 O hOo haO
  let W := O ∩ interior {z | z ∈ R.D ∧ R.U z = g z}
  have hW : IsOpen W := hOo.inter isOpen_interior
  -- one of the finitely many formulas agrees with `g` on an open set
  have key : ∀ s : Finset (𝔼' d →ᵃ[ℝ] 𝔼' N), ∀ W : Set (𝔼' d), IsOpen W → W.Nonempty →
      (∀ z ∈ W, ∃ f ∈ s, g z = f z) → g ∈ s := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W _ hne hW
      obtain ⟨z,hz⟩ := hne
      obtain ⟨f,hf,_⟩ := hW z hz
      exact (Finset.notMem_empty _ hf).elim
    | insert f s hfs ih =>
      intro W hWo hne hW
      by_cases h : ∀ z ∈ W, g z = f z
      · have hgf : g = f := by
          obtain ⟨z,hz⟩ := hne
          have hlin : g.linear = f.linear := by
            ext1 v
            have hlim : Tendsto (fun t : ℝ => z+t • v) (𝓝[>] 0) (𝓝 z) := by
              have h : Continuous (fun t : ℝ => z+t • v) := by fun_prop
              have := h.tendsto 0
              simp only [zero_smul,add_zero] at this
              exact this.mono_left nhdsWithin_le_nhds
            obtain ⟨t,ht,ht0⟩ := ((hlim.eventually_mem (hWo.mem_nhds hz)).and
              (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
            have h1 := h _ ht
            rw [affine_line,affine_line,h z hz] at h1
            exact smul_right_injective _ (ne_of_gt ht0) (add_left_cancel h1)
          exact AffineMap.ext_linear hlin (h z hz)
        rw [hgf]; exact Finset.mem_insert_self _ _
      · push_neg at h
        obtain ⟨z,hz,hne⟩ := h
        have hop : IsOpen (W ∩ {z | g z ≠ f z}) :=
          hWo.inter (isOpen_ne_fun g.continuous_of_finiteDimensional f.continuous_of_finiteDimensional)
        apply Finset.mem_insert_of_mem
        apply ih _ hop ⟨z,hz,hne⟩
        intro w hw
        obtain ⟨f',hf',he⟩ := hW w hw.1
        rcases Finset.mem_insert.mp hf' with rfl | hf'
        · exact (hw.2 he).elim
        · exact ⟨f',hf',he⟩
  apply key ℬ W hW ⟨w,hwO,hw⟩
  intro z hz
  obtain ⟨f,hf,he⟩ := hO z hz.1
  exact ⟨f,hf,by rw [← he]; exact (interior_subset hz.2).2.symm⟩

end ExactRun
end PL

module

public import VertexGerm
public import IncidentFan
public import ConeCancellation
public import OldFaceCoverage
public import TubeCoherence

@[expose] public section

/-! The star of an unprocessed vertex in a skeleton state, and the abstract fan
of the derivatives of its exterior maps (§7, `k = 0`). -/

noncomputable section
open Set Metric Topology Geometry Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Faces containing `v`. -/
abbrev Polyhedron.Star (X : Polyhedron n) (v : PL.𝔼 X.m) := {σ : X.K.faces // v ∈ σ.val}

theorem vertex_mem_simplex {m : ℕ} {σ : Finset (PL.𝔼 m)} {v : PL.𝔼 m} (h : v ∈ σ) :
    v ∈ simplex σ := subset_convexHull ℝ _ h

/-- A vertex of the complex lies in a simplex only as a vertex of it. -/
theorem Polyhedron.vertex_mem_of_simplex (X : Polyhedron n) {v : PL.𝔼 X.m}
    (hv : {v} ∈ X.K.faces) {σ : Finset (PL.𝔼 X.m)} (hσ : σ ∈ X.K.faces) (h : v ∈ simplex σ) :
    v ∈ σ := by
  have h1 : v ∈ convexHull ℝ ((({v} : Finset (PL.𝔼 X.m)) : Set (PL.𝔼 X.m)) ∩ (σ : Set _)) :=
    X.K.inter_subset_convexHull hv hσ ⟨by simp,h⟩
  by_contra hn
  have h2 : (({v} : Finset (PL.𝔼 X.m)) : Set (PL.𝔼 X.m)) ∩ (σ : Set _) = ∅ := by
    ext y
    simp only [Finset.coe_singleton,mem_inter_iff,mem_singleton_iff,Finset.mem_coe,
      mem_empty_iff_false,iff_false,not_and]
    rintro rfl; exact hn
  rw [h2,convexHull_empty] at h1
  exact h1

theorem simplex_singleton_iff {m : ℕ} {v x : PL.𝔼 m} : x ∈ simplex ({v} : Finset (PL.𝔼 m)) ↔ x = v := by
  simp [simplex]

theorem chart_sub (X : Polyhedron n) (σ : X.K.faces) (x y : PL.𝔼 X.m) :
    X.chart σ x-X.chart σ y = (X.chart σ).linear (x-y) := by
  rw [← vsub_eq_sub,← vsub_eq_sub,AffineMap.linearMap_vsub]

/-- Displacements into a simplex are tangent directions. -/
theorem sub_mem_tangentSector {m : ℕ} {σ : Finset (PL.𝔼 m)} {v x : PL.𝔼 m} (hv : v ∈ simplex σ)
    (hx : x ∈ simplex σ) : x-v ∈ tangentSector σ v := by
  refine ⟨1,one_pos,fun t ht => ?_⟩
  have h := (convex_convexHull ℝ (σ : Set (PL.𝔼 m))) hv hx (sub_nonneg.mpr ht.2.le) ht.1.le
    (by ring)
  have e : v+t • (x-v) = (1-t) • v+t • x := by module
  rw [e]; exact h

theorem tangentSector_smul {m : ℕ} {σ : Finset (PL.𝔼 m)} {v u : PL.𝔼 m}
    (hu : u ∈ tangentSector σ v) (a : ℝ) (ha : 0 < a) : a • u ∈ tangentSector σ v := by
  obtain ⟨ε,hε,h⟩ := hu
  refine ⟨ε/a,div_pos hε ha,fun t ht => ?_⟩
  rw [smul_smul]
  exact h _ ⟨mul_pos ht.1 ha,(lt_div_iff₀ ha).mp ht.2⟩

/-- Near a vertex a simplex coincides with its tangent cone. -/
theorem vertex_cone_local {m : ℕ} (K : SimplicialComplex ℝ (PL.𝔼 m)) {σ : Finset (PL.𝔼 m)}
    (hσ : σ ∈ K.faces) {v : PL.𝔼 m} (hv : v ∈ σ) :
    ∃ d : ℝ, 0 < d ∧ ∀ w ∈ tangentSector σ v, ‖w‖ < d → v+w ∈ simplex σ := by
  classical
  let σ' := σ.erase v
  have hvs : v ∈ simplex σ := vertex_mem_simplex hv
  have hnot : v ∉ simplex σ' := by
    intro h
    have h1 := (K.indep hσ).convexHull_inter (t₁ := {v}) (t₂ := σ')
      (Finset.singleton_subset_iff.mpr hv) (Finset.erase_subset _ _)
    have h2 : (({v} : Finset (PL.𝔼 m)) : Set (PL.𝔼 m)) ∩ (σ' : Set _) = ∅ := by
      ext y
      simp only [σ',Finset.coe_singleton,mem_inter_iff,mem_singleton_iff,Finset.mem_coe,
        Finset.mem_erase,mem_empty_iff_false,iff_false,not_and]
      rintro rfl h _; exact h rfl
    rw [h2,convexHull_empty] at h1
    have h3 : v ∈ (∅ : Set (PL.𝔼 m)) := by
      rw [h1]; exact ⟨subset_convexHull ℝ _ (by simp),h⟩
    exact h3
  by_cases hne : σ'.Nonempty
  · have hc : IsCompact (simplex σ') := σ'.finite_toSet.isCompact_convexHull ℝ
    have hne' : (simplex σ').Nonempty := ⟨_,vertex_mem_simplex hne.choose_spec⟩
    have hd : 0 < infDist v (simplex σ') :=
      (hc.isClosed.notMem_iff_infDist_pos hne').mp hnot
    refine ⟨infDist v (simplex σ'),hd,fun w hw hwd => ?_⟩
    rw [tangentSector_eq_cone σ v hvs] at hw
    obtain ⟨a,ha,rfl⟩ := hw
    let b : PL.𝔼 m → ℝ := fun u => if h : u ∈ σ then a ⟨u,h⟩ else 0
    have hb : ∀ u, 0 ≤ b u := by
      intro u; simp only [b]; split_ifs
      · exact ha _
      · exact le_rfl
    have hsum : ∑ i : σ, a i • (i.val-v) = ∑ u ∈ σ', b u • (u-v) := by
      have e1 : ∑ i : σ, a i • (i.val-v) = ∑ u ∈ σ, b u • (u-v) := by
        rw [← Finset.sum_coe_sort σ]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [b]
      rw [e1,← Finset.add_sum_erase σ _ hv,sub_self,smul_zero,zero_add]
    rw [hsum] at hwd ⊢
    let M := ∑ u ∈ σ', b u
    have hM : 0 ≤ M := Finset.sum_nonneg fun u _ => hb u
    rcases eq_or_lt_of_le hM with h0 | h0
    · have hz : ∀ u ∈ σ', b u = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hb u).mp h0.symm
      rw [Finset.sum_eq_zero fun u hu => by rw [hz u hu,zero_smul],add_zero]
      exact hvs
    let q := σ'.centerMass b id
    have hq : q ∈ simplex σ' := Finset.centerMass_id_mem_convexHull _ (fun u _ => hb u) h0
    have hqs : ∑ u ∈ σ', b u • (u-v) = M • (q-v) := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
      congr 1
      simp only [q,Finset.centerMass,id]
      rw [smul_smul,mul_inv_cancel₀ h0.ne',one_smul]
    rw [hqs] at hwd ⊢
    have h1 : infDist v (simplex σ') ≤ ‖q-v‖ := by
      have := infDist_le_dist_of_mem (x := v) hq
      rwa [dist_comm,dist_eq_norm] at this
    have hM1 : M ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos h0] at hwd
      have := mul_le_mul hgt.le h1 hd.le h0.le
      linarith
    have hqσ : q ∈ simplex σ := convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)) hq
    have h := (convex_convexHull ℝ (σ : Set (PL.𝔼 m))) hvs hqσ (sub_nonneg.mpr hM1) hM (by ring)
    have e : v+M • (q-v) = (1-M) • v+M • q := by module
    rw [e]; exact h
  · have hempty : σ' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1,one_pos,fun w hw _ => ?_⟩
    have hσv : σ = {v} := by
      rcases (Finset.erase_eq_empty_iff σ v).mp hempty with h | h
      · exact absurd hv (by simp [h])
      · exact h
    obtain ⟨ε,hε,h⟩ := hw
    have h1 := h (ε/2) ⟨half_pos hε,half_lt_self hε⟩
    rw [hσv,simplex_singleton_iff] at h1 ⊢
    have h2 : (ε/2) • w = 0 := by simpa using h1
    rw [(smul_eq_zero.mp h2).resolve_left (half_pos hε).ne',add_zero]

section Local
variable (st : SkeletonState X N) {v : PL.𝔼 X.m} (hv : {v} ∈ X.K.faces) (hvS : {v} ∉ st.S)
include hvS

theorem SkeletonState.star_not_mem (i : X.Star v) : i.val.val ∉ st.S := fun h =>
  hvS (st.S_down _ h _ (Finset.singleton_subset_iff.mpr i.property)
    ((X.K.isRelLowerSet_faces i.val.property).2 (Finset.singleton_subset_iff.mpr i.property)
      (Finset.singleton_nonempty v)))

include hv

theorem SkeletonState.vertex_not_processed : ∀ φ ∈ st.S, v ∉ simplex φ := fun φ hφ h =>
  hvS (st.S_down _ hφ _ (Finset.singleton_subset_iff.mpr
    (X.vertex_mem_of_simplex hv (st.S_sub φ hφ) h)) hv)

theorem SkeletonState.vertex_admissible (i : X.Star v) : X.chart i.val v ∈ st.extAdm i.val := by
  have h := (st.barycenter_admissible ⟨{v},hv⟩ hvS)
  have hb : faceBarycenter ({v} : Finset (PL.𝔼 X.m)) = v := simplex_singleton_iff.mp h.1
  simp only [hb] at h
  exact (st.adm_face_trace i.val ⟨{v},hv⟩ (st.star_not_mem hvS i)
    (Finset.singleton_subset_iff.mpr i.property) v (vertex_mem_simplex (by simp))).mpr h.2

theorem SkeletonState.vertex_mem_dom (i : X.Star v) : X.chart i.val v ∈ st.extDom i.val :=
  st.extAdm_sub _ (st.star_not_mem hvS i) (st.vertex_admissible hv hvS i)

theorem SkeletonState.vertex_value (hsp : v ∈ X.K.space) (i : X.Star v) :
    st.extMap i.val (X.chart i.val v) = st.P ⟨v,hsp⟩ :=
  (st.P_eq_extMap _ (st.star_not_mem hvS i) ⟨v,hsp⟩ (vertex_mem_simplex i.property)
    (st.vertex_admissible hv hvS i)).symm

theorem SkeletonState.mark_ne_vertex (k : Fin st.numMarks) : (st.marks k).p ≠ v := fun h => by
  obtain ⟨φ,hφ,hp⟩ := st.marks_in_S k
  exact st.vertex_not_processed hv hvS φ hφ (h ▸ hp)

/-- No mark is active at the vertex. -/
theorem SkeletonState.vertex_strict (i : X.Star v) (k : Fin st.numMarks)
    (hk : (st.marks k).p ∈ simplex i.val.val) :
    contactDefect X i.val (st.extMap i.val) (st.marks k) (X.chart i.val v) < 0 :=
  st.active_in_min_face i.val ⟨{v},hv⟩ (st.star_not_mem hvS i)
    (Finset.singleton_subset_iff.mpr i.property) v (vertex_mem_simplex (by simp))
    (st.vertex_admissible hv hvS i) k hk
    (fun h => st.mark_ne_vertex hv hvS k (simplex_singleton_iff.mp h))

end Local

theorem Finite.exists_real_bound {α : Type*} [Finite α] (g : α → ℝ) : ∃ M : ℝ, ∀ a, g a ≤ M := by
  obtain ⟨M,hM⟩ := (Set.finite_range g).bddAbove
  exact ⟨M,fun a => hM (mem_range_self a)⟩

instance (X : Polyhedron n) (v : PL.𝔼 X.m) : Finite (X.Star v) := by
  haveI := X.finite.to_subtype
  infer_instance

theorem SkeletonState.star_smooth (st : SkeletonState X N) {v : PL.𝔼 X.m} (hv : {v} ∈ X.K.faces)
    (hvS : {v} ∉ st.S) (i : X.Star v) :
    ContDiffAt ℝ 2 (st.extMap i.val) (X.chart i.val v) :=
  (st.extMap_smooth _ (st.star_not_mem hvS i)).contDiffAt
    ((st.extDom_open _ (st.star_not_mem hvS i)).mem_nhds (st.vertex_mem_dom hv hvS i))

/-- Chart lengths agree on common tangent directions. -/
theorem Polyhedron.sector_norm_agree (X : Polyhedron n) {v : PL.𝔼 X.m} (i j : X.Star v)
    (w : PL.𝔼 X.m) (hw : w ∈ tangentSector i.val.val v) (hw' : w ∈ tangentSector j.val.val v) :
    ‖(X.chart i.val).linear w‖ = ‖(X.chart j.val).linear w‖ := by
  obtain ⟨ε,hε,h⟩ := hw
  obtain ⟨δ,hδ,h'⟩ := hw'
  let t := min ε δ/2
  have hm := lt_min hε hδ
  have ht : 0 < t := half_pos hm
  have h1 := h t ⟨ht,(half_lt_self hm).trans_le (min_le_left _ _)⟩
  have h2 := h' t ⟨ht,(half_lt_self hm).trans_le (min_le_right _ _)⟩
  have h3 := X.compatible i.val j.val (v+t • w) ⟨h1,h2⟩ v
    ⟨vertex_mem_simplex i.property,vertex_mem_simplex j.property⟩
  rw [dist_eq_norm,dist_eq_norm,chart_sub,chart_sub,add_sub_cancel_left,map_smul,map_smul,
    norm_smul,norm_smul] at h3
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr ht.ne') h3

set_option maxHeartbeats 800000 in
/-- The fan of the exterior derivatives at an unprocessed vertex. -/
theorem SkeletonState.exists_vertexFan (st : SkeletonState X N) {v : PL.𝔼 X.m}
    (hv : {v} ∈ X.K.faces) (hvS : {v} ∉ st.S) :
    ∃ V : VertexFan (X.Star v) (PL.𝔼 X.m) (PL.𝔼 n) (PL.𝔼 N),
      (∀ i, V.T i = tangentSector i.val.val v) ∧
      (∀ i u, V.ℓ i u = (X.chart i.val).linear u) ∧
      (∀ i, V.h i = fderiv ℝ (st.extMap i.val) (X.chart i.val v)) := by
  classical
  have hmem (i : X.Star v) : v ∈ simplex i.val.val := vertex_mem_simplex i.property
  have hreg (i : X.Star v) : X.chart i.val v ∈ regularExterior X none i.val (st.extDom i.val) :=
    st.vertex_mem_dom hv hvS i
  let h (i : X.Star v) := fderiv ℝ (st.extMap i.val) (X.chart i.val v)
  let ℓ (i : X.Star v) : PL.𝔼 X.m →L[ℝ] PL.𝔼 n := (X.chart i.val).linear.toContinuousLinearMap
  -- uniform contraction
  have hs (i : X.Star v) : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ z, ‖h i z‖ ≤ c*‖z‖ := by
    obtain ⟨c,hc0,hc1,hc⟩ := st.extMap_strict_short _ (st.star_not_mem hvS i)
    refine ⟨c,hc0,hc1,fun z => ?_⟩
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine norm_fderiv_le_of_lip' ℝ hc0 ?_
    filter_upwards [(st.extDom_open _ (st.star_not_mem hvS i)).mem_nhds
      (st.vertex_mem_dom hv hvS i)] with y hy
    simpa [dist_eq_norm] using hc y hy _ (st.vertex_mem_dom hv hvS i)
  choose c hc0 hc1 hc using hs
  obtain ⟨c₀,hc₀0,hc₀1,hc₀⟩ : ∃ c₀ : ℝ, 0 ≤ c₀ ∧ c₀ < 1 ∧ ∀ i, c i ≤ c₀ := by
    haveI : Nonempty (X.Star v) := ⟨⟨⟨{v},hv⟩,by simp⟩⟩
    obtain ⟨i,hi⟩ := Finite.exists_max c
    exact ⟨c i,hc0 i,hc1 i,hi⟩
  have hsingle (i : X.Star v) : ∃ K : ℝ, ∀ z, ‖z‖ ≤ K*‖h i z‖ := by
    have hinj : Function.Injective (h i) := st.extMap_imm _ (st.star_not_mem hvS i) _ (hreg i)
    obtain ⟨K,_,hK⟩ := (h i).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨K,fun z => ?_⟩
    have := hK.le_mul_dist z 0
    simpa [dist_eq_norm] using this
  choose K₁ hK₁ using hsingle
  obtain ⟨M₁,hM₁⟩ := Finite.exists_real_bound K₁
  obtain ⟨M₂,hM₂⟩ := Finite.exists_real_bound fun i => ‖ℓ i‖
  obtain ⟨cx,hcx,hx⟩ := st.incident_secant_lower v
  have hsplit (p : X.Star v × X.Star v) : ∃ C : ℝ, ∀ u ∈ tangentSector p.1.val.val v,
      ∀ w ∈ tangentSector p.2.val.val v, ∃ z, z ∈ tangentSector p.1.val.val v ∧
        z ∈ tangentSector p.2.val.val v ∧ ‖u-z‖+‖w-z‖ ≤ C*‖u-w‖ := by
    obtain ⟨C,_,hC⟩ := cone_pair_bounded_representatives
      (fun x : p.1.val.val => x.val-v) (fun x : p.2.val.val => x.val-v)
    refine ⟨C,fun u hu w hw => ?_⟩
    rw [tangentSector_eq_cone _ _ (hmem p.1)] at hu ⊢
    rw [tangentSector_eq_cone _ _ (hmem p.2)] at hw ⊢
    obtain ⟨u',_,w',_,z,hz,hu',hw',h'⟩ := hC u hu w hw
    refine ⟨z,hz.1,hz.2,?_⟩
    rwa [show u-z = u' by rw [hu']; abel,show w-z = w' by rw [hw']; abel]
  choose K₂ hK₂ using hsplit
  obtain ⟨M₃,hM₃⟩ := Finite.exists_real_bound K₂
  let K := max 1 (max (max M₁ M₂) (max cx⁻¹ M₃))
  have k1 : M₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have k2 : M₂ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have k3 : cx⁻¹ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have k4 : M₃ ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨{
    T := fun i => tangentSector i.val.val v
    ℓ := ℓ
    h := h
    K := K
    one_le := le_max_left _ _
    c₀ := c₀
    c₀_nonneg := hc₀0
    c₀_lt := hc₀1
    cone := fun i u hu a ha => tangentSector_smul hu a ha
    short := fun i z => (hc i z).trans (mul_le_mul_of_nonneg_right (hc₀ i) (norm_nonneg _))
    single := fun i z => (hK₁ i z).trans
      (mul_le_mul_of_nonneg_right ((hM₁ i).trans k1) (norm_nonneg _))
    chart_le := fun i u => ((ℓ i).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hM₂ i).trans k2) (norm_nonneg _))
    cross := fun i j u hu w hw => by
      have h1 := hx i.val j.val (st.star_not_mem hvS i) (st.star_not_mem hvS j) (hmem i) (hmem j)
        (st.vertex_admissible hv hvS i) (st.vertex_admissible hv hvS j) (hreg i) (hreg j)
        u hu w hw
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hcx).le
      rw [← mul_assoc,inv_mul_cancel₀ hcx.ne',one_mul] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right k3 (norm_nonneg _))
    split := fun i j u hu w hw => by
      obtain ⟨z,hz,hz',h'⟩ := hK₂ (i,j) u hu w hw
      exact ⟨z,hz,hz',h'.trans (mul_le_mul_of_nonneg_right ((hM₃ (i,j)).trans k4) (norm_nonneg _))⟩
    norm_agree := fun i j w hw hw' => X.sector_norm_agree i j w hw hw'
    map_agree := fun i j w hw hw' => st.incident_deriv_agree i.val j.val (st.star_not_mem hvS i)
      (st.star_not_mem hvS j) v (hmem i) (hmem j) (hreg i) (hreg j) w hw hw' },
    fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

/-- The exterior maps relative to the vertex. -/
def SkeletonState.starMap (st : SkeletonState X N) (v : PL.𝔼 X.m) (A : PL.𝔼 N) (i : X.Star v)
    (z : PL.𝔼 n) : PL.𝔼 N := st.extMap i.val (X.chart i.val v+z)-A

theorem VertexFan.norm_le_chart {ι E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (V : VertexFan ι E E' F) (i : ι) (u : E) (hu : u ∈ V.T i)
    (h0 : (0:E) ∈ V.T i) : ‖u‖ ≤ V.K*‖V.ℓ i u‖ := by
  have h := V.cross i i u hu 0 h0
  rw [map_zero,map_zero,sub_zero,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (V.h_le i _) V.K_pos.le)

/-- For small radii the exterior maps satisfy the hypotheses of the abstract
deformation. -/
theorem SkeletonState.starMap_input (st : SkeletonState X N) {v : PL.𝔼 X.m}
    (hv : {v} ∈ X.K.faces) (hvS : {v} ∉ st.S) (hsp : v ∈ X.K.space)
    (V : VertexFan (X.Star v) (PL.𝔼 X.m) (PL.𝔼 n) (PL.𝔼 N))
    (hT : ∀ i, V.T i = tangentSector i.val.val v)
    (hℓ : ∀ i u, V.ℓ i u = (X.chart i.val).linear u)
    (hh : ∀ i, V.h i = fderiv ℝ (st.extMap i.val) (X.chart i.val v)) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      V.GermInput ε ρ (st.starMap v (st.P ⟨v,hsp⟩)) ∧
      ∀ i : X.Star v, closedBall (X.chart i.val v) ρ ⊆ st.extDom i.val := by
  classical
  have hK : 0 < 3*V.K^3 := by linarith [V.one_le_cube]
  have hloc (i : X.Star v) : ∃ r : ℝ, 0 < r ∧ ball (X.chart i.val v) r ⊆ st.extDom i.val ∧
      (∀ z z', ‖z‖ < r → ‖z'‖ < r →
        ‖(st.starMap v (st.P ⟨v,hsp⟩) i z-V.h i z)-
          (st.starMap v (st.P ⟨v,hsp⟩) i z'-V.h i z')‖ ≤ ε*‖z-z'‖) ∧
      ∀ w ∈ V.T i, ‖V.ℓ i w‖ < r → v+w ∈ simplex i.val.val := by
    have hstrict := (st.star_smooth hv hvS i).hasStrictFDerivAt_fderiv (by norm_num)
    rw [← hh i] at hstrict
    obtain ⟨s,hs,ha⟩ := hstrict.approximates_deriv_on_nhds (c := ⟨ε,hε.le⟩) (Or.inr hε)
    obtain ⟨r₁,hr₁,h1⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨r₂,hr₂,h2⟩ := Metric.mem_nhds_iff.mp
      ((st.extDom_open _ (st.star_not_mem hvS i)).mem_nhds (st.vertex_mem_dom hv hvS i))
    obtain ⟨d,hd,h3⟩ := vertex_cone_local X.K i.val.property i.property
    refine ⟨min r₁ (min r₂ (d/V.K)),lt_min hr₁ (lt_min hr₂ (div_pos hd V.K_pos)),?_,?_,?_⟩
    · exact (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans h2
    · intro z z' hz hz'
      have m (y : PL.𝔼 n) (hy : ‖y‖ < min r₁ (min r₂ (d/V.K))) : X.chart i.val v+y ∈ s := by
        apply h1
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
        exact hy.trans_le (min_le_left _ _)
      have h4 := ha _ (m z hz) _ (m z' hz')
      rw [add_sub_add_left_eq_sub,map_sub] at h4
      have e : (st.starMap v (st.P ⟨v,hsp⟩) i z-V.h i z)-
          (st.starMap v (st.P ⟨v,hsp⟩) i z'-V.h i z') =
          st.extMap i.val (X.chart i.val v+z)-st.extMap i.val (X.chart i.val v+z')-
            (V.h i z-V.h i z') := by
        unfold starMap; abel
      rw [e]; exact h4
    · intro w hw hwr
      have h0 : (0:PL.𝔼 X.m) ∈ V.T i := by
        rw [hT]; simpa using sub_mem_tangentSector (vertex_mem_simplex i.property)
          (vertex_mem_simplex i.property)
      have h5 := V.norm_le_chart i w hw h0
      rw [hT] at hw
      apply h3 w hw
      have h6 : ‖V.ℓ i w‖ < d/V.K := hwr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [lt_div_iff₀ V.K_pos,mul_comm] at h6
      exact h5.trans_lt h6
  choose r hr hdom hlip hsec using hloc
  haveI : Nonempty (X.Star v) := ⟨⟨⟨{v},hv⟩,by simp⟩⟩
  obtain ⟨i₀,hi₀⟩ := Finite.exists_min r
  have hr₀ := hr i₀
  refine ⟨r i₀/(2*(3*V.K^3)),div_pos hr₀ (by linarith),fun ρ hρ hρ' => ?_⟩
  have h7 : 3*V.K^3*ρ < r i₀ := by
    rw [le_div_iff₀ (by linarith)] at hρ'
    have : 0 < 3*V.K^3*ρ := mul_pos hK hρ
    linarith
  have h8 : ρ < r i₀ := (V.le_three hρ.le le_rfl).trans_lt h7
  refine ⟨⟨fun i => ?_,fun i z z' hz hz' => ?_,fun i j w hw hw' hwr => ?_⟩,fun i => ?_⟩
  · unfold starMap; rw [add_zero,st.vertex_value hv hvS hsp i,sub_self]
  · exact hlip i z z' (hz.trans_lt (h7.trans_le (hi₀ i))) (hz'.trans_lt (h7.trans_le (hi₀ i)))
  · have hwr' : ‖V.ℓ j w‖ ≤ 3*V.K^3*ρ := by rwa [← V.norm_agree i j w hw hw']
    have m1 := hsec i w hw (hwr.trans_lt (h7.trans_le (hi₀ i)))
    have m2 := hsec j w hw' (hwr'.trans_lt (h7.trans_le (hi₀ j)))
    have e (k : X.Star v) : X.chart k.val v+V.ℓ k w = X.chart k.val (v+w) := by
      have h9 := chart_sub X k.val (v+w) v
      rw [add_sub_cancel_left] at h9
      rw [hℓ,← h9]; abel
    have d1 (k : X.Star v) (hk : ‖V.ℓ k w‖ ≤ 3*V.K^3*ρ) :
        X.chart k.val (v+w) ∈ st.extDom k.val := by
      apply hdom k
      rw [← e,mem_ball,dist_eq_norm,add_sub_cancel_left]
      exact hk.trans_lt (h7.trans_le (hi₀ k))
    unfold starMap
    rw [e,e,st.extMap_compat i.val j.val (st.star_not_mem hvS i) (st.star_not_mem hvS j) (v+w)
      m1 m2 (d1 i hwr) (d1 j hwr')]
  · intro y hy
    apply hdom i
    rw [mem_ball]
    exact (mem_closedBall.mp hy).trans_lt (h8.trans_le (hi₀ i))

end PL

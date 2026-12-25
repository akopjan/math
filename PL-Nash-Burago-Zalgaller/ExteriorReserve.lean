module

public import UniformFan
public import OldFaceCoverage

@[expose] public section

noncomputable section
open Set Metric Topology Geometry
open scoped BigOperators Classical
namespace PL

/-- An admissible point of a minimal unprocessed face lies in the
relative interior of its Euclidean chart simplex. The chart need not
be injective on the entire realization. -/
theorem SkeletonState.admissible_chart_intrinsicInterior
    {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}
    (st : SkeletonState X N axis) (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (y : PL.𝔼 n) (hy : y ∈ st.extAdm σ) :
    y ∈ intrinsicInterior ℝ (X.chart σ '' simplex σ.val) := by
  have hy' := hy
  rw [st.extAdm_eq σ hσ] at hy'
  obtain ⟨x,hx,rfl⟩ := hy'.2.1
  obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull'.mp hx
  have hpos (v) (hv : v ∈ σ.val) : 0 < w v := by
    by_contra! hn
    have hz : w v = 0 := le_antisymm hn (hw v hv)
    let ω := σ.val.erase v
    have hsω : ∑ i ∈ ω, w i = 1 := by
      have h := Finset.sum_erase_add σ.val w hv
      change (∑ i ∈ ω,w i)+w v = ∑ i ∈ σ.val,w i at h
      rw [hz,add_zero,hs] at h
      exact h
    have heω : ∑ i ∈ ω, w i • i = x := by
      have h := Finset.sum_erase_add σ.val (fun i => w i • i) hv
      change (∑ i ∈ ω,w i • i)+w v • v = ∑ i ∈ σ.val,w i • i at h
      rw [hz,zero_smul,add_zero,he] at h
      exact h
    have hxω : x ∈ simplex ω := Finset.mem_convexHull'.mpr
      ⟨w,fun i hi => hw i (Finset.mem_of_mem_erase hi),hsω,heω⟩
    have hωne : ω.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hxω⟩)
    have hωface := X.K.down_closed σ.property (Finset.erase_subset v σ.val) hωne
    exact st.extAdm_disjoint_S σ hσ x hx hy ω (hbdry ω (Finset.erase_ssubset hv) hωface) hxω
  let f := X.chart σ
  let τ := σ.val.image f
  have hinj : Set.InjOn f (σ.val : Set (PL.𝔼 X.m)) := fun a ha b hb =>
    X.faithful σ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
  let inv (z : PL.𝔼 n) : PL.𝔼 X.m := if hz : z ∈ τ then
    (Finset.mem_image.mp hz).choose else 0
  have hinv (v : PL.𝔼 X.m) (hv : v ∈ σ.val) : inv (f v) = v := by
    have hz : f v ∈ τ := Finset.mem_image_of_mem _ hv
    simp only [inv,dif_pos hz]
    exact hinj (Finset.mem_image.mp hz).choose_spec.1 hv (Finset.mem_image.mp hz).choose_spec.2
  let w' := w ∘ inv
  have hw' (v : PL.𝔼 n) (hv : v ∈ τ) : 0 < w' v := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    simpa [w',hinv u hu] using hpos u hu
  have hs' : ∑ v ∈ τ, w' v = 1 := by
    rw [Finset.sum_image (fun a ha b hb he => hinj ha hb he)]
    exact (Finset.sum_congr rfl fun v hv => by simp [w',hinv v hv]).trans hs
  have he' : ∑ v ∈ τ, w' v • v = f x := by
    rw [Finset.sum_image (fun a ha b hb he => hinj ha hb he)]
    have hmap := Finset.map_affineCombination (s := σ.val) id w hs f
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,
      Finset.affineCombination_eq_linear_combination _ _ _ hs] at hmap
    simp only [id_eq,Function.comp_apply] at hmap
    rw [he] at hmap
    exact (Finset.sum_congr rfl fun v hv => by simp [w',hinv v hv]).trans hmap.symm
  have hτne : τ.Nonempty := (X.K.nonempty_of_mem_faces σ.property).image _
  have hrel := positive_weights_intrinsicInterior τ hτne w' hw' hs'
  rw [he'] at hrel
  have hset : simplex τ = f '' simplex σ.val := by
    unfold simplex τ
    rw [Finset.coe_image,AffineMap.image_convexHull]
  exact hset ▸ hrel

/-- A compact reserve for the maximal-face exterior and its relatively
open core. It lies strictly outside all already processed faces. -/
theorem SkeletonState.exists_exterior_relative_reserve
    {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}
    (st : SkeletonState X N axis) (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) :
    ∃ K O : Set (PL.𝔼 n), IsCompact K ∧ IsOpen O ∧
      K ⊆ (X.chart σ '' simplex σ.val) ∩ st.extDom σ ∧
      st.extAdm σ ⊆ O ∧
      O ∩ (affineSpan ℝ (X.chart σ '' simplex σ.val) : Set (PL.𝔼 n)) ⊆ K ∧
      ∀ y ∈ K, ∃ x ∈ simplex σ.val, X.chart σ x = y ∧
        (∀ ω ∈ st.S, x ∉ simplex ω) ∧ y ∈ st.extDom σ := by
  let C := X.chart σ '' simplex σ.val
  let L := affineSpan ℝ C
  obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp
    (isOpen_interior (s := ((↑) ⁻¹' C : Set L)))
  let B : Set (PL.𝔼 n) := ⋃ ω ∈ st.S, X.chart σ '' (simplex σ.val ∩ simplex ω)
  have hB : IsClosed B := isClosed_biUnion_finset fun ω _ =>
    ((σ.val.finite_toSet.isCompact_convexHull ℝ).inter_right
      (ω.finite_toSet.isCompact_convexHull ℝ).isClosed).image
        (X.chart σ).continuous_of_finiteDimensional |>.isClosed
  let W := V ∩ st.extDom σ ∩ Bᶜ
  have hW : IsOpen W := (hV.inter (st.extDom_open σ hσ)).inter hB.isOpen_compl
  have hAdm : st.extAdm σ ⊆ W := by
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_intrinsicInterior.mp (st.admissible_chart_intrinsicInterior σ hσ hbdry y hy)
    have hzV : z.val ∈ V := by rw [← hVe] at hz; exact hz
    refine ⟨⟨hzy ▸ hzV,st.extAdm_sub σ hσ hy⟩,?_⟩
    intro h
    obtain ⟨ω,hω,w,hw,hwval⟩ := mem_iUnion₂.mp h
    exact st.extAdm_disjoint_S σ hσ w hw.1 (hwval.symm ▸ hy) ω hω hw.2
  obtain ⟨r,hr,hrW⟩ := (st.extAdm_compact σ hσ).exists_cthickening_subset_open hW hAdm
  let K := cthickening r (st.extAdm σ) ∩ (L : Set (PL.𝔼 n))
  let O := thickening r (st.extAdm σ)
  have hK : IsCompact K := ((st.extAdm_compact σ hσ).cthickening).inter_right L.isClosed_of_finiteDimensional
  have hKO : K ⊆ C ∩ st.extDom σ := by
    intro y hy
    have hw := hrW hy.1
    let z : L := ⟨y,hy.2⟩
    have hz : z ∈ ((↑) ⁻¹' V : Set L) := hw.1.1
    rw [hVe] at hz
    exact ⟨(show z ∈ ((↑) ⁻¹' C : Set L) from interior_subset hz), hw.1.2⟩
  refine ⟨K,O,hK,isOpen_thickening,hKO, self_subset_thickening hr _,
    fun y hy => ⟨thickening_subset_cthickening _ _ hy.1,hy.2⟩,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (hKO hy).1
  refine ⟨x,hx,hxy,?_,(hKO hy).2⟩
  intro ω hω hxω
  exact (hrW hy.1).2 (mem_iUnion₂.mpr ⟨ω,hω,x,⟨hx,hxω⟩,hxy⟩)

end PL

module

public import BiLipschitzExtension.Geometry.Moving

@[expose] public section
noncomputable section
open Set AffineMap
namespace BiLipschitzExtension

/-- A segment from an interior point to an exterior point meets the frontier. -/
theorem segment_frontier {n : ℕ} (U : Set (E n)) (ho : IsOpen U)
    (x y : E n) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ z ∈ closure U, z ∉ U ∧ dist x z + dist z y = dist x y := by
  let I := Icc (0:ℝ) 1
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let g : I → E n := fun t => lineMap x y t.val
  have hg : Continuous g := by
    unfold g
    simp only [lineMap_apply_module']
    fun_prop
  let V := g ⁻¹' U
  have hV : IsOpen V := ho.preimage hg
  have h0 : (⟨0,le_rfl,zero_le_one⟩ : I) ∈ V := by simpa [V,g] using hx
  have h1 : (⟨1,zero_le_one,le_rfl⟩ : I) ∉ V := by simpa [V,g] using hy
  obtain ⟨t,ht⟩ := nonempty_frontier_iff.mpr
    ⟨⟨_,h0⟩, fun he => h1 (he.symm ▸ mem_univ _)⟩
  have hcl : g t ∈ closure U := by
    apply closure_mono (image_preimage_subset g U)
    exact image_closure_subset_closure_image hg ⟨t,frontier_subset_closure ht,rfl⟩
  have htV : g t ∉ U := fun ht' =>
    Set.notMem_empty t (hV.inter_frontier_eq ▸ ⟨ht',ht⟩)
  refine ⟨g t,hcl,htV,?_⟩
  change dist x (lineMap x y t.val) + dist (lineMap x y t.val) y = _
  rw [dist_left_lineMap,dist_lineMap_right,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg t.property.1, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  ring

theorem fixes_compl_symm {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) (U : Set X)
    (h : EqOn T id Uᶜ) : EqOn T.symm id Uᶜ := by
  intro x hx
  exact T.injective (by simpa using (h hx).symm)

theorem mem_support_iff {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) (U : Set X)
    (h : EqOn T id Uᶜ) (x : X) : T x ∈ U ↔ x ∈ U := by
  classical
  constructor
  · intro ht
    by_contra hn
    have he : T x = x := h hn
    exact hn (he ▸ ht)
  · intro hx
    by_contra hn
    have he : x = T x := by simpa using fixes_compl_symm T U h hn
    exact hn (he ▸ hx)

theorem pasted_upper {n : ℕ} {ι : Type} (U : ι → Set (E n))
    (T : ι → E n → E n) (V : E n → E n) (K : ℝ) (hK : 1 ≤ K)
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hT : ∀ i x y, dist (T i x) (T i y) ≤ K * dist x y)
    (hfix : ∀ i, EqOn (T i) id (U i)ᶜ)
    (hV : ∀ i, EqOn V (T i) (U i)) (hV₀ : EqOn V id (⋃ i, U i)ᶜ)
    (x y : E n) : dist (V x) (V y) ≤ K * dist x y := by
  classical
  by_cases hx : x ∈ ⋃ i, U i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases hyi : y ∈ U i
    · rw [hV i hi,hV i hyi]
      exact hT i x y
    by_cases hy : y ∈ ⋃ i, U i
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      have hij : i ≠ j := fun h => hyi (h ▸ hj)
      obtain ⟨z,hz,hz',he⟩ := segment_frontier (U i) (ho i) x y hi hyi
      have hzj : z ∉ U j := by
        intro hjz
        have hs : U i ⊆ (U j)ᶜ := disjoint_left.mp (hd hij)
        exact (closure_minimal hs (ho j).isClosed_compl hz) hjz
      rw [hV i hi,hV j hj]
      calc
        _ ≤ dist (T i x) z + dist z (T j y) := dist_triangle _ _ _
        _ = dist (T i x) (T i z) + dist (T j z) (T j y) := by rw [hfix i hz',hfix j hzj]; rfl
        _ ≤ K * dist x z + K * dist z y := add_le_add (hT i x z) (hT j z y)
        _ = _ := by rw [← mul_add,he]
    · simpa only [hV i hi,hV₀ hy,hfix i hyi,id_eq] using hT i x y
  · by_cases hy : y ∈ ⋃ i, U i
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      have hxj : x ∉ U j := fun h => hx (mem_iUnion.mpr ⟨j,h⟩)
      simpa only [hV₀ hx,hV j hj,hfix j hxj,id_eq] using hT j x y
    · simp only [hV₀ hx,hV₀ hy,id_eq]
      exact le_mul_of_one_le_left dist_nonneg hK

theorem paste {n : ℕ} {ι : Type} (U : ι → Set (E n)) (T : ι → E n ≃ₜ E n)
    (K : ℝ) (hK : 1 ≤ K) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (ht : ∀ i, BL K univ (T i) ∧ EqOn (T i) id (U i)ᶜ) :
    ∃ V : E n ≃ₜ E n, BL K univ V ∧ (∀ i, EqOn V (T i) (U i)) ∧
      EqOn V id (⋃ i, U i)ᶜ := by
  classical
  let G := fun (f : ι → E n → E n) (x : E n) =>
    if hx : ∃ i, x ∈ U i then f hx.choose x else x
  have hG₁ (f : ι → E n → E n) (i : ι) : EqOn (G f) (f i) (U i) := by
    intro x hx
    have he : ∃ i, x ∈ U i := ⟨i,hx⟩
    have hi : he.choose = i := by
      by_contra hne
      exact disjoint_left.mp (hd hne) he.choose_spec hx
    simp [G,he,hi]
  have hG₀ (f : ι → E n → E n) : EqOn (G f) id (⋃ i, U i)ᶜ := by
    intro x hx
    have he : ¬ ∃ i, x ∈ U i := fun h => hx (mem_iUnion.mpr h)
    simp [G,he]
  let f := fun i => (T i : E n → E n)
  let g := fun i => ((T i).symm : E n → E n)
  have hL : ∀ x y, dist (G f x) (G f y) ≤ K * dist x y :=
    pasted_upper U f (G f) K hK ho hd (fun i x y => ((ht i).1 x (mem_univ _) y (mem_univ _)).2)
      (fun i => (ht i).2) (hG₁ f) (hG₀ f)
  have hR : ∀ x y, dist (G g x) (G g y) ≤ K * dist x y :=
    pasted_upper U g (G g) K hK ho hd
      (fun i x y => (bl_symm (T i) (ht i).1 x (mem_univ _) y (mem_univ _)).2)
      (fun i => fixes_compl_symm (T i) (U i) (ht i).2) (hG₁ g) (hG₀ g)
  have hleft (x : E n) : G g (G f x) = x := by
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hxi : f i x ∈ U i := (mem_support_iff (T i) (U i) (ht i).2 x).mpr hi
      rw [hG₁ f i hi,hG₁ g i hxi]
      exact (T i).symm_apply_apply x
    · rw [hG₀ f hx]
      exact hG₀ g hx
  have hright (x : E n) : G f (G g x) = x := by
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hxi : g i x ∈ U i :=
        (mem_support_iff (T i).symm (U i) (fixes_compl_symm (T i) (U i) (ht i).2) x).mpr hi
      rw [hG₁ g i hi,hG₁ f i hxi]
      exact (T i).apply_symm_apply x
    · rw [hG₀ g hx]
      exact hG₀ f hx
  have hbl : BL K univ (G f) := by
    intro x _ y _
    exact ⟨by simpa only [hleft] using hR (G f x) (G f y),hL x y⟩
  exact ⟨homeomorphOfBL (by linarith) hbl (fun y => ⟨G g y,hright y⟩),hbl,hG₁ f,hG₀ f⟩

end BiLipschitzExtension
end

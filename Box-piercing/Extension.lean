module

public import Numerical

@[expose] public section
namespace BoxPiercing

/-- Extend a point by zero on unused coordinates. -/
noncomputable def extendPoint {I J : Type*} (e : I ↪ J) (x : I → ℝ) : J → ℝ := by
  classical
  exact fun j => if h : ∃ i, e i = j then x (Classical.choose h) else 0

theorem extendPoint_apply {I J : Type*} (e : I ↪ J) (x : I → ℝ) (i : I) :
    extendPoint e x (e i) = x i := by
  classical
  unfold extendPoint
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [dif_pos h]
  rw [e.injective (Classical.choose_spec h)]

theorem extendPoint_injective {I J : Type*} (e : I ↪ J) :
    Function.Injective (extendPoint e) := by
  intro x y h
  funext i
  have hh := congrFun h (e i)
  rwa [extendPoint_apply,extendPoint_apply] at hh

theorem extendPoint_box {I J : Type*} (e : I ↪ J) (a b : I → ℝ) (hab : a ≤ b) :
    (extendPoint e) '' Set.Icc a b =
      Set.Icc (extendPoint e a) (extendPoint e b) := by
  classical
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    constructor <;> intro j
    · unfold extendPoint
      split
      · exact hy.1 _
      · exact le_rfl
    · unfold extendPoint
      split
      · exact hy.2 _
      · exact le_rfl
  · intro hx
    let y : I → ℝ := fun i => x (e i)
    have hy : y ∈ Set.Icc a b := by
      constructor <;> intro i
      · simpa [y,extendPoint_apply] using hx.1 (e i)
      · simpa [y,extendPoint_apply] using hx.2 (e i)
    refine ⟨y,hy,?_⟩
    funext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      simp [extendPoint_apply,y]
    · have h₁ := hx.1 j
      have h₂ := hx.2 j
      change extendPoint e a j ≤ x j at h₁
      change x j ≤ extendPoint e b j at h₂
      simp [extendPoint,hj] at h₁ h₂ ⊢
      exact le_antisymm h₁ h₂

/-- The packing and piercing estimates survive adding zero coordinates. -/
theorem extend_family {I J : Type*} (e : I ↪ J)
    (k N D : ℕ) (F : Set (Set (I → ℝ))) (hF : F.Finite)
    (hbox : ∀ B ∈ F, ∃ a b : I → ℝ, a ≤ b ∧ B = Set.Icc a b)
    (hpack : ∀ G : Set (Set (I → ℝ)), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ k)
    (hpierce : ∀ P : Finset (I → ℝ), (∀ B ∈ F, ∃ x ∈ P, x ∈ B) → N ≤ P.card*D) :
    ∃ F' : Set (Set (J → ℝ)), F'.Finite ∧
      (∀ B ∈ F', ∃ a b : J → ℝ, a ≤ b ∧ B = Set.Icc a b) ∧
      (∀ G : Set (Set (J → ℝ)), G ⊆ F' → G.Pairwise Disjoint → G.ncard ≤ k) ∧
      ∀ P : Finset (J → ℝ), (∀ B ∈ F', ∃ x ∈ P, x ∈ B) → N ≤ P.card*D := by
  classical
  let E := extendPoint e
  let imageBox (B : Set (I → ℝ)) := E '' B
  have hE : Function.Injective E := extendPoint_injective e
  have hIB : Function.Injective imageBox := Set.image_injective.mpr hE
  let F' := imageBox '' F
  refine ⟨F',hF.image _,?_,?_,?_⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := hB
    obtain ⟨a,b,hab,rfl⟩ := hbox A hA
    refine ⟨E a,E b,?_,extendPoint_box e a b hab⟩
    intro j
    unfold E extendPoint
    split
    · exact hab _
    · exact le_rfl
  · intro G hG hdis
    let S := F ∩ imageBox ⁻¹' G
    have hS : S ⊆ F := Set.inter_subset_left
    have hIm : imageBox '' S = G := by
      ext B
      constructor
      · rintro ⟨A,hA,rfl⟩
        exact hA.2
      · intro hB
        obtain ⟨A,hA,rfl⟩ := hG hB
        exact ⟨A,⟨hA,hB⟩,rfl⟩
    have hSdis : S.Pairwise Disjoint := by
      intro A hA B hB hne
      rw [Set.disjoint_left]
      intro x hx hy
      exact Set.disjoint_left.mp (hdis hA.2 hB.2 (fun h => hne (hIB h)))
        ⟨x,hx,rfl⟩ ⟨x,hy,rfl⟩
    rw [←hIm,Set.ncard_image_of_injective _ hIB]
    exact hpack S hS hSdis
  · intro P hP
    let pr (x : J → ℝ) : I → ℝ := fun i => x (e i)
    have hp : ∀ B ∈ F, ∃ x ∈ P.image pr, x ∈ B := by
      intro B hB
      obtain ⟨x,hx,hxB⟩ := hP (imageBox B) ⟨B,hB,rfl⟩
      obtain ⟨y,hy,rfl⟩ := hxB
      have he : pr (E y) = y := funext (extendPoint_apply e y)
      exact ⟨y,Finset.mem_image.mpr ⟨E y,hx,he⟩,hy⟩
    exact (hpierce _ hp).trans (Nat.mul_le_mul_right D Finset.card_image_le)

end BoxPiercing

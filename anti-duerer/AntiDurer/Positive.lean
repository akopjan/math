module

public import AntiDurer.FacetDimension
public import AntiDurer.Minimum

public section

namespace AntiDurer

open Classical FlatDurer

theorem facets_nonempty {S : Finset E3} (hS : IsPolyhedron S) : (facets S).Nonempty := by
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact convexHull_nonempty_iff.mp ⟨x, interior_subset hx⟩
  obtain ⟨n, hn⟩ := exists_ne (0 : E3)
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun x => inner ℝ n x) hSne
  let F : Finset E3 := S.filter fun x => inner ℝ n x = inner ℝ n p
  have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hF : Supported S F := by
    refine ⟨⟨p, hpF⟩, Finset.filter_subset _ _, n, inner ℝ n p, ?_, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx hxF
      exact lt_of_le_of_ne (hmax x hx) (fun heq => hxF (Finset.mem_filter.mpr ⟨hx, heq⟩))
  have hproper : F ≠ S := by
    intro heq
    obtain ⟨q, hq, hqne⟩ := exists_inner_sub_ne_zero hS hp hn
    apply hqne
    rw [inner_sub_right]
    have hqF : q ∈ F := heq.symm ▸ hq
    have hval : inner ℝ n q = inner ℝ n p := (Finset.mem_filter.mp hqF).2
    exact sub_eq_zero.mpr hval
  let C : Finset (Finset E3) := S.powerset.filter fun G => Supported S G ∧ G ≠ S
  have hFC : F ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF.2.1, hF, hproper⟩
  obtain ⟨G, hGC, hGmax⟩ := C.exists_max_image Finset.card ⟨F, hFC⟩
  obtain ⟨_, hG, hGproper⟩ := Finset.mem_filter.mp hGC
  refine ⟨G, mem_facets.mpr ⟨hG, hGproper, ?_⟩⟩
  intro H hH hHproper hGH
  apply Finset.eq_of_subset_of_card_le hGH
  exact hGmax H (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH.2.1, hH, hHproper⟩)

/-- Every nondegenerate polyhedron needs at least one sheet. -/
theorem K_pos {S : Finset E3} (hS : IsPolyhedron S) : 0 < K S := by
  apply not_hasAtMostSheets_iff_lt_K.mp
  rintro ⟨k, hk, part, _, _, _, hcover, _⟩
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  obtain ⟨F, hF⟩ := facets_nonempty hS
  obtain ⟨i, _⟩ := hcover F hF
  have hi := i.isLt
  omega

end AntiDurer

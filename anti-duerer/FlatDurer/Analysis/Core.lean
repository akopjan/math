module

public import FlatDurer.Analysis.HubWitness

public section

/-!
# Analysis: the core statement for layouts
-/

namespace FlatDurer
namespace Analysis

open Complex

/-- Transport an overlap of frame tiles to the layout. -/
theorem overlapC_of_frames {hp : HParams} {t : ℝ} {par : ℕ → ℕ} {Q : ℕ × ℕ × ℕ → ℕ → ℂ}
    (F : Frames hp t par) {ρ₀ τ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hQ : ∀ f ∈ templateFaces, ∀ i, tmem i f → Q f i = ρ₀ * F.X f (Pc i) + τ₀)
    {f g : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) (hg : g ∈ templateFaces)
    (hfg : ∃ i, tmem i f ∧ ¬ tmem i g) {y : ℂ} (h1 : F.InTile f y) (h2 : F.InTile g y) :
    OverlapC Q := by
  refine ⟨f, hf, g, hg, hfg, ρ₀ * y + τ₀, ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := tmem_corners f
    rw [hQ f hf _ a, hQ f hf _ b, hQ f hf _ c, insideTri_motion hρ₀]; exact h1
  · obtain ⟨a, b, c⟩ := tmem_corners g
    rw [hQ g hg _ a, hQ g hg _ b, hQ g hg _ c, insideTri_motion hρ₀]; exact h2

theorem core_overlap_pos (hp : HParams) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    {par : ℕ → ℕ} (hpar : IsRimForest par) {Q : ℕ × ℕ × ℕ → ℕ → ℂ} (hL : Layout hp t par Q)
    (hpos : ∀ f ∈ templateFaces, 0 < tileOrient Q f)
    (hwit : (∃ x, tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par) : OverlapC Q := by
  obtain ⟨F, ρ₀, τ₀, hρ₀, hQ⟩ := hL.frames ht0 ht hpar hpos
  rcases hwit with ⟨x, hx, hq⟩ | hw
  · obtain ⟨y, h1, h2⟩ := F.edge_overlap ht0 ht hpar hx hq
    have hxy : tIntEdgeB x (par x) = true := tIntEdgeB_of_interior hx.1 (hpar.1 x hx).1
    have E := edgeFacts_of_int hxy
    refine overlapC_of_frames F hρ₀ hQ E.memL E.memR ⟨succIn (par x) (leftFace x (par x)),
      tmem_succIn _ _, ?_⟩ h1 h2
    rw [← tmemB_iff]; simp [E.thirdL]
  · obtain ⟨y, h1, h2⟩ := F.hub_overlap ht0 ht hpar hw
    exact overlapC_of_frames F hρ₀ hQ (by decide +kernel) (by decide +kernel)
      ⟨0, by simp [tmem], by simp [tmem]⟩ h1 h2

/-- A layout of a cell, hinged along the non-parent edges of a rim forest with a witness, has two
overlapping tiles. -/
theorem core_overlap (hp : HParams) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    {par : ℕ → ℕ} (hpar : IsRimForest par) {Q : ℕ × ℕ × ℕ → ℕ → ℂ} (hL : Layout hp t par Q)
    (hwit : (∃ x, tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par) : OverlapC Q := by
  rcases hL.orient_cases ht0.le hpar with h | h | h
  · exact h
  · exact core_overlap_pos hp ht0 ht hpar hL h hwit
  · apply OverlapC.of_conj
    apply core_overlap_pos hp ht0 ht hpar hL.conj _ hwit
    intro f hf
    have := h f hf
    unfold tileOrient at this ⊢
    rw [← map_sub, ← map_sub, cdet_conj]
    linarith

end Analysis
end FlatDurer

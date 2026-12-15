module

public import FlatDurer.Certificate.RobustMain
public import FlatDurer.AllAxes.Proof_cell_overlap_of_forest_linear
public import FlatDurer.AllAxes.Proof_facesConnected_of_isConnected_gen
public import FlatDurer.AllAxes.Proof_ax_protected_final
public import FlatDurer.AllAxes.Proof_ax_cell_inj
public import FlatDurer.Forest.Main

public section

/-!
# Local obstruction furnished by Barish's template

This file extracts the local no-net theorem already used inside the all-axes
construction.  It does not assert the anti-Duerer conjecture.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

/-- Every connected development of an injectively placed good template overlaps. -/
theorem good_cell_overlaps
    (L : E3 →ₗ[ℝ] E3) (o : E3)
    (hL : GoodCellMap L εA τA)
    (hinj : ∀ i, i < 71 → ∀ j, j < 71 → cellPt o L i = cellPt o L j → i = j)
    (φ : Finset E3 → E3 → E2)
    (hdev : IsDevelopment (genCellFaces (cellPt o L)) φ)
    (hcon : IsConnected (genCellFaces (cellPt o L)) φ) :
    Overlaps (genCellFaces (cellPt o L)) φ := by
  have hFC := facesConnected_of_isConnected_gen_proof (cellPt o L) hinj φ hcon
  obtain ⟨par, hpar, hhinge⟩ := forest_rimForest_of_connected _ hFC
  have hhinge' : ∀ a b, tIntEdgeB a b = true → ¬ IsParentEdge par a b →
      HingedGen (cellPt o L) φ a b := by
    intro a b hab hnp
    rcases hhinge a b hab hnp with h | h
    · exact h
    · intro f hf g hg hfg haf hbf hag hbg
      exact h f hf g hg hfg hbf haf hbg hag
  exact cell_overlap_of_forest_linear_proof L o hL φ hdev par hpar hhinge'
    (cert_template_witness_robust par hpar)

/-- An injectively placed good template has no non-overlapping connected development. -/
theorem no_net_good_cell
    (L : E3 →ₗ[ℝ] E3) (o : E3)
    (hL : GoodCellMap L εA τA)
    (hinj : ∀ i, i < 71 → ∀ j, j < 71 → cellPt o L i = cellPt o L j → i = j)
    (φ : Finset E3 → E3 → E2) :
    ¬ IsNet (genCellFaces (cellPt o L)) φ := by
  rintro ⟨hdev, hcon, hno⟩
  exact hno (good_cell_overlaps L o hL hinj φ hdev hcon)

/-- Every cell in the protected region of an axis is a local obstruction after every
positive squeeze of factor at most one.  The cells and their coarse interfaces are
chosen once, independently of the squeeze and of the development. -/
theorem exists_protected_ten_cells {u : E3} (hu : ‖u‖ = 1) :
    ∃ X : Fin 10 → CellIdx, (∀ k, X k ∈ cellIdx) ∧
      (∀ k l, k ≠ l → Disjoint (genCellFaces (cellPoint (X k)))
        (genCellFaces (cellPoint (X l)))) ∧
      (∃ T ∈ axFaces, ∀ k, T ∉ genCellFaces (cellPoint (X k))) ∧
      (∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k,
        GoodCellMap ((squeezeLin u s).comp (cellL (X k))) εA τA) ∧
      (∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k,
        ∀ φ : Finset E3 → E3 → E2,
          ¬ IsNet (genCellFaces (fun t => squeeze u s (cellPoint (X k) t))) φ) ∧
      ∃ E : Finset (Finset E3), E.card < 20 ∧
        (∀ k, ∀ A ∈ genCellFaces (cellPoint (X k)), ∀ B ∈ axFaces,
          B ∉ genCellFaces (cellPoint (X k)) → ∀ p q,
          p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E) ∧
        (∀ e ∈ E, (axFaces.filter fun T => e ⊆ T).card ≤ 2) := by
  classical
  obtain ⟨X, hmem, hdisj, hout, hgood, E, hcard, hcross, htwo⟩ := ax_protected_proof hu
  refine ⟨X, hmem, hdisj, hout, hgood, ?_, E, by simpa using hcard, hcross, htwo⟩
  intro s hs0 hs1 k φ
  let o : E3 := squeeze u s (cenPt (X k).1.1 (X k).1.2)
  let L : E3 →ₗ[ℝ] E3 := (squeezeLin u s).comp (cellL (X k))
  have hq : (fun t => squeeze u s (cellPoint (X k) t)) = cellPt o L := by
    funext t
    show squeezeLin u s (cellPt (cenPt (X k).1.1 (X k).1.2) (cellL (X k)) t) =
      cellPt o L t
    rw [cellPt_comp]
    rfl
  have hinj : ∀ i, i < 71 → ∀ j, j < 71 →
      cellPt o L i = cellPt o L j → i = j := by
    intro i hi j hj h
    rw [← hq] at h
    have hEq : cellPoint (X k) i = cellPoint (X k) j :=
      (squeezeEquiv hu hs0.ne').injective h
    exact ax_cell_inj_proof (X k) (hmem k) i hi j hj hEq
  rw [hq]
  exact no_net_good_cell L o (hgood s hs0 hs1 k) hinj φ

/-- In particular there is one ten-cell block protected under all vertical squeezes. -/
theorem exists_vertical_ten_cells :
    ∃ X : Fin 10 → CellIdx, (∀ k, X k ∈ cellIdx) ∧
      (∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k,
        ∀ φ : Finset E3 → E3 → E2,
          ¬ IsNet (genCellFaces (fun t => squeeze e₃ s (cellPoint (X k) t))) φ) := by
  have hunit : ‖e₃‖ = 1 := by simp [e₃]
  obtain ⟨X, hmem, _, _, _, hno, _⟩ := exists_protected_ten_cells hunit
  exact ⟨X, hmem, hno⟩

end AntiDurer

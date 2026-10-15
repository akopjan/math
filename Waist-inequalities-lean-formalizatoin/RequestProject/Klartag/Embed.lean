module

public import RequestProject.Klartag.Defs

/-!
# Isometric embeddings of `ℝˡ` covering a given subspace

Linear-algebra helpers: every subspace of `ℝⁿ` of dimension `≤ ℓ ≤ n` is covered by the image of a
linear isometric embedding `ℝˡ → ℝⁿ`, and every affine subspace by an affine one.
-/

@[expose] public section

noncomputable section

namespace Klartag

open Module

theorem exists_le_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) {m : ℕ} (h1 : finrank ℝ W ≤ m) (h2 : m ≤ finrank ℝ V) :
    ∃ W' : Submodule ℝ V, W ≤ W' ∧ finrank ℝ W' = m := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  induction k generalizing W with
  | zero => exact ⟨W, le_rfl, by omega⟩
  | succ k ih =>
    have hlt : W < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by omega)
    obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt hlt
    have hv0 : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
    have hdisj : W ⊓ (ℝ ∙ v) = ⊥ :=
      disjoint_iff.1 (Submodule.disjoint_span_singleton.2 fun h => absurd h hv)
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)
    rw [hdisj, finrank_bot, finrank_span_singleton hv0] at hfin
    obtain ⟨W', hW', hW'f⟩ := ih (W ⊔ ℝ ∙ v) (by omega) (by omega)
    exact ⟨W', le_sup_left.trans hW', hW'f⟩

theorem exists_linearIsometry_cover {n ℓ : ℕ} (W : Submodule ℝ (EE n))
    (h1 : finrank ℝ W ≤ ℓ) (h2 : ℓ ≤ n) :
    ∃ L : EE ℓ →ₗᵢ[ℝ] EE n, ∀ w ∈ W, ∃ s, L s = w := by
  obtain ⟨W', hWW', hW'⟩ := exists_le_finrank_eq W h1 (by simpa using h2)
  set b := (stdOrthonormalBasis ℝ W').reindex (finCongr hW')
  refine ⟨W'.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, fun w hw =>
    ⟨b.repr ⟨w, hWW' hw⟩, ?_⟩⟩
  simp

theorem exists_affineIsometry_cover {n ℓ : ℕ} (W : Submodule ℝ (EE n)) (z₀ : EE n)
    (h1 : finrank ℝ W ≤ ℓ) (h2 : ℓ ≤ n) :
    ∃ e : EE ℓ →ᵃⁱ[ℝ] EE n, ∀ z, z - z₀ ∈ W → ∃ s, e s = z := by
  obtain ⟨L, hL⟩ := exists_linearIsometry_cover W h1 h2
  refine ⟨(AffineIsometryEquiv.vaddConst ℝ z₀).toAffineIsometry.comp L.toAffineIsometry,
    fun z hz => ?_⟩
  obtain ⟨s, hs⟩ := hL _ hz
  exact ⟨s, by simp [hs]⟩

end Klartag

end

module

public import FlatDurer.AllAxes.Proof_LinearCell
public import FlatDurer.AllAxes.Proof_LinearLemmaP
public import FlatDurer.AllAxes.Proof_LinearCore

public section

/-!
# `cell_overlap_of_forest_linear`

Normal form of the cell (`goodCell_normal`), Lemma P (`LinCell.surf`), the general core
(`gen_core`), and the transfer back to tiles in `E2`, exactly as in `Analysis/Main.lean`.
-/

namespace FlatDurer
namespace AllAxes

open Analysis Lin Complex

theorem tmem_of_dedge' {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {u v : ℕ}
    (h : hasDEdge f u v = true) {i : ℕ} (hi : tmem i f) : i = u ∨ i = v ∨ i = succIn v f :=
  (face_rot_iff hf h (fun a b c => i = a ∨ i = b ∨ i = c) (fun a b c => by tauto)).mp hi

theorem cell_overlap_of_forest_linear_proof (L : E3 →ₗ[ℝ] E3) (o : E3) (hL : GoodCellMap L εA τA)
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (genCellFaces (cellPt o L)) φ)
    (par : ℕ → ℕ) (hpar : IsRimForest par)
    (hhinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v → HingedGen (cellPt o L) φ u v)
    (hwit : (∃ x, tInterior x ∧ edgeScoreR δR par x < 0) ∨ hubWitnessR δR par) :
    Overlaps (genCellFaces (cellPt o L)) φ := by
  classical
  obtain ⟨σ, hσ, C, hd⟩ := goodCell_normal L o hL
  obtain ⟨S, hSP, hSH, hE, hH⟩ := C.surf
  set t := C.τ ^ 2 with htdef
  have ht0 : 0 < t := by have := C.hτ0; positivity
  have ht : t ≤ (1 / 2) ^ 65536 := by
    have h1 : t ≤ ((1 / 2 : ℝ) ^ 65530) ^ 2 := pow_le_pow_left₀ C.hτ0.le C.hτ 2
    rw [← pow_mul] at h1
    exact h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num))
  set q : ℕ → E3 := cellPt o L with hqdef
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  let Q : ℕ × ℕ × ℕ → ℕ → ℂ := fun f i => toC (φ (genCellFaceSet q f) (q i)) / σ
  have hmemF : ∀ f ∈ templateFaces, genCellFaceSet q f ∈ genCellFaces q := by
    intro f hf; simp only [genCellFaces, List.mem_toFinset, List.mem_map]; exact ⟨f, hf, rfl⟩
  have hpT : ∀ f : ℕ × ℕ × ℕ, ∀ i, tmem i f → q i ∈ genCellFaceSet q f := by
    intro f i hi; rcases hi with rfl | rfl | rfl <;> simp [genCellFaceSet]
  have hTp : ∀ f : ℕ × ℕ × ℕ, ∀ p ∈ genCellFaceSet q f, ∃ i, tmem i f ∧ p = q i := by
    intro f p hp
    simp only [genCellFaceSet, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h
    · exact ⟨f.1, Or.inl rfl, h⟩
    · exact ⟨f.2.1, Or.inr (Or.inl rfl), h⟩
    · exact ⟨f.2.2, Or.inr (Or.inr rfl), h⟩
  have pinj : ∀ i j, i < 71 → j < 71 → q i = q j → i = j := by
    intro i j hi hj h
    have h0 := hd i j
    rw [h, dist_self] at h0
    have hσ2 : 0 < σ ^ 2 := by positivity
    have hn : normSq (C.P i - C.P j) = 0 := by
      have a := normSq_nonneg (C.P i - C.P j)
      have b : 0 ≤ C.τ ^ 2 * (((tZ i : ℚ) : ℝ) - ((tZ j : ℚ) : ℝ)) ^ 2 := by positivity
      have : σ ^ 2 * (normSq (C.P i - C.P j) +
          C.τ ^ 2 * (((tZ i : ℚ) : ℝ) - ((tZ j : ℚ) : ℝ)) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    have := sub_eq_zero.mp (normSq_eq_zero.mp hn)
    rw [← hSP] at this
    exact S.hinj i hi j hj this
  have hL' : GLayout S t par Q := by
    constructor
    · intro f hf i j hi hj
      have hdv := hdev _ (hmemF f hf) _ (hpT f i hi) _ (hpT f j hj)
      show Complex.normSq (toC _ / σ - toC _ / σ) = _
      rw [div_sub_div_same, map_div₀, Complex.normSq_ofReal, ← Complex.sq_norm,
        ← dist_eq_norm_toC, hdv, hd i j, hSP, hSH]
      have : σ * σ ≠ 0 := by positivity
      field_simp
    · intro u v he hnp
      have E := edgeFacts_of_int he
      have hthird : ¬ tmem (succIn v (leftFace u v)) (leftFace v u) := by
        rw [← tmemB_iff]; simp [E.thirdL]
      have hne : leftFace u v ≠ leftFace v u := by
        intro h; apply hthird; rw [← h]; exact tmem_succIn _ _
      obtain ⟨tuL, tvL⟩ := tmem_of_hasDEdge E.dL
      obtain ⟨tvR, tuR⟩ := tmem_of_hasDEdge E.dR
      obtain ⟨p0, q0, hpq, hp0L, hq0L, hp0R, hq0R, e1, e2⟩ :=
        hhinge u v he hnp _ E.memL _ E.memR hne tuL tvL tuR tvR
      have key : ∀ p, p ∈ genCellFaceSet q (leftFace u v) → p ∈ genCellFaceSet q (leftFace v u) →
          p = q u ∨ p = q v := by
        intro p hpL hpR
        obtain ⟨i, hiL, rfl⟩ := hTp _ p hpL
        obtain ⟨j, hjR, hij⟩ := hTp _ _ hpR
        have := pinj i j (corner_lt E.memL hiL) (corner_lt E.memR hjR) hij
        subst this
        rcases tmem_of_dedge' E.memL E.dL hiL with h | h | h
        · left; rw [h]
        · right; rw [h]
        · exact absurd (h ▸ hjR) hthird
      rcases key p0 hp0L hp0R with h1 | h1 <;> rcases key q0 hq0L hq0R with h2 | h2
      · exact absurd (h1.trans h2.symm) hpq
      · subst h1 h2
        exact ⟨congrArg (fun z => toC z / (σ : ℂ)) e1, congrArg (fun z => toC z / (σ : ℂ)) e2⟩
      · subst h1 h2
        exact ⟨congrArg (fun z => toC z / (σ : ℂ)) e2, congrArg (fun z => toC z / (σ : ℂ)) e1⟩
      · exact absurd (h1.trans h2.symm) hpq
  have hwit' : (∃ x, tInterior x ∧ S.edgeQ par x ≤ - μL) ∨ S.HubQ par μL := by
    rcases hwit with ⟨x, hx, hq⟩ | hw
    · exact Or.inl ⟨x, hx, hE par x hx hq⟩
    · exact Or.inr (hH par hw)
  obtain ⟨f, hf, g, hg, ⟨i, hif, hig⟩, y, h1, h2⟩ := gen_core S ht0 ht hpar hL' hwit'
  have hscale : ∀ f : ℕ × ℕ × ℕ, InsideTri (Q f f.1) (Q f f.2.1) (Q f f.2.2) y →
      InsideTri (toC (φ (genCellFaceSet q f) (q f.1))) (toC (φ (genCellFaceSet q f) (q f.2.1)))
        (toC (φ (genCellFaceSet q f) (q f.2.2))) (σ * y) := by
    intro f h
    have := (insideTri_motion (ρ := (σ : ℂ)) (τ := 0) hσC).mpr h
    simp only [Q, add_zero] at this
    rwa [mul_div_cancel₀ _ hσC, mul_div_cancel₀ _ hσC, mul_div_cancel₀ _ hσC] at this
  refine ⟨_, hmemF f hf, _, hmemF g hg, ?_, ofC (σ * y), ?_, ?_⟩
  · intro h
    have := hpT f i hif
    rw [h] at this
    obtain ⟨j, hjg, hj⟩ := hTp g _ this
    have := pinj i j (corner_lt hf hif) (corner_lt hg hjg) hj
    subst this; exact hig hjg
  · simp only [tile, genCellFaceSet, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton]
    apply interior_of_insideTri
    rw [toC_ofC]; exact hscale f h1
  · simp only [tile, genCellFaceSet, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton]
    apply interior_of_insideTri
    rw [toC_ofC]; exact hscale g h2

end AllAxes
end FlatDurer

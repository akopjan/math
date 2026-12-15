module

public import FlatDurer.AllAxes.Robust
public import FlatDurer.Reduction.Cells

public section

/-!
# Proof of `facesConnected_of_isConnected_gen`

The argument of `Reduction.red_facesConnected_of_isConnected` for an arbitrary placement `q` of the
template rows, injective on the rows `< 71`: a hinge between two faces of the cell shares two
points, which are images of two distinct template rows common to both template faces; at most two
template faces contain an edge (`Reduction.edge_two`), so the hinge is the `HingedGen` hinge of
that edge.
-/

namespace FlatDurer
namespace AllAxes

theorem axr_mem_genCellFaceSet {q : ℕ → E3} {f : ℕ × ℕ × ℕ} {x : E3} :
    x ∈ genCellFaceSet q f ↔ x = q f.1 ∨ x = q f.2.1 ∨ x = q f.2.2 := by
  simp [genCellFaceSet]

theorem axr_mem_genCellFaces {q : ℕ → E3} {T : Finset E3} :
    T ∈ genCellFaces q ↔ ∃ f ∈ templateFaces, genCellFaceSet q f = T := by
  simp [genCellFaces]

theorem axr_genCellFaceSet_mem {q : ℕ → E3} {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    genCellFaceSet q f ∈ genCellFaces q :=
  axr_mem_genCellFaces.mpr ⟨f, hf, rfl⟩

theorem axr_point_of_mem {q : ℕ → E3} {f : ℕ × ℕ × ℕ} {x : E3} (h : x ∈ genCellFaceSet q f) :
    ∃ u, tmem u f ∧ x = q u := by
  rw [axr_mem_genCellFaceSet] at h
  rcases h with h | h | h
  · exact ⟨_, Or.inl rfl, h⟩
  · exact ⟨_, Or.inr (Or.inl rfl), h⟩
  · exact ⟨_, Or.inr (Or.inr rfl), h⟩

theorem axr_point_mem {q : ℕ → E3} {f : ℕ × ℕ × ℕ} {u : ℕ} (hu : tmem u f) :
    q u ∈ genCellFaceSet q f := by
  rw [axr_mem_genCellFaceSet]
  rcases hu with rfl | rfl | rfl <;> simp

theorem axr_tmem_of_point {q : ℕ → E3} (hq : ∀ i, i < 71 → ∀ j, j < 71 → q i = q j → i = j)
    {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {u : ℕ} (hu : u < 71)
    (h : q u ∈ genCellFaceSet q f) : tmem u f := by
  obtain ⟨h1, h2, h3, -⟩ := Reduction.goodTri_spec (Reduction.tF_good hf)
  rw [axr_mem_genCellFaceSet] at h
  rcases h with h | h | h
  · exact Or.inl (hq _ hu _ h1 h)
  · exact Or.inr (Or.inl (hq _ hu _ h2 h))
  · exact Or.inr (Or.inr (hq _ hu _ h3 h))

theorem axr_genCellFaceSet_inj {q : ℕ → E3} (hq : ∀ i, i < 71 → ∀ j, j < 71 → q i = q j → i = j)
    {a b : ℕ × ℕ × ℕ} (ha : a ∈ templateFaces) (hb : b ∈ templateFaces)
    (h : genCellFaceSet q a = genCellFaceSet q b) : a = b := by
  have hc : ∀ u, tmem u a → tmem u b := fun u hu =>
    axr_tmem_of_point hq hb (Reduction.tmem_lt (Reduction.tF_good ha) hu) (h ▸ axr_point_mem hu)
  have h1 := List.all_eq_true.mp Reduction.templateFaces_distinct a ha
  have h1 := List.all_eq_true.mp h1 b hb
  by_contra hne
  have h3 : (tmemB a.1 b && tmemB a.2.1 b && tmemB a.2.2 b) = true := by
    simp only [Bool.and_eq_true, tmemB_iff]
    exact ⟨⟨hc _ (Or.inl rfl), hc _ (Or.inr (Or.inl rfl))⟩, hc _ (Or.inr (Or.inr rfl))⟩
  rw [h3] at h1
  simp [hne] at h1

theorem facesConnected_of_isConnected_gen_proof (q : ℕ → E3)
    (hq : ∀ i, i < 71 → ∀ j, j < 71 → q i = q j → i = j)
    (φ : Finset E3 → E3 → E2) (hcon : IsConnected (genCellFaces q) φ) :
    FacesConnectedBy (fun u v => HingedGen q φ u v) := by
  intro f hf g hg
  let Rt := fun a b => a ∈ templateFaces ∧ b ∈ templateFaces ∧
    ∃ u v, u ≠ v ∧ tmem u a ∧ tmem v a ∧ tmem u b ∧ tmem v b ∧ HingedGen q φ u v
  have step : ∀ c ∈ templateFaces, ∀ b ∈ templateFaces,
      Hinged φ (genCellFaceSet q c) (genCellFaceSet q b) → Relation.ReflTransGen Rt c b := by
    intro c hc b hb hh
    by_cases hcb : c = b
    · rw [hcb]
    have hh' := hh
    obtain ⟨p, p', hpq, hpc, hqc, hpb, hqb, -, -⟩ := hh'
    obtain ⟨u, huc, rfl⟩ := axr_point_of_mem hpc
    obtain ⟨v, hvc, rfl⟩ := axr_point_of_mem hqc
    have hu := Reduction.tmem_lt (Reduction.tF_good hc) huc
    have hv := Reduction.tmem_lt (Reduction.tF_good hc) hvc
    have hub := axr_tmem_of_point hq hb hu hpb
    have hvb := axr_tmem_of_point hq hb hv hqb
    have huv : u ≠ v := by rintro rfl; exact hpq rfl
    refine Relation.ReflTransGen.single ⟨hc, hb, u, v, huv, huc, hvc, hub, hvb, ?_⟩
    intro f' hf' g' hg' hfg hu1 hv1 hu2 hv2
    rcases Reduction.edge_two huv hc hb hf' huc hvc hub hvb hu1 hv1 hcb with rfl | rfl <;>
    rcases Reduction.edge_two huv hc hb hg' huc hvc hub hvb hu2 hv2 hcb with rfl | rfl
    · exact absurd rfl hfg
    · exact hh
    · exact Reduction.hinged_symm hh
    · exact absurd rfl hfg
  have main : ∀ B, Relation.ReflTransGen
      (fun A B => A ∈ genCellFaces q ∧ B ∈ genCellFaces q ∧ Hinged φ A B)
      (genCellFaceSet q f) B → ∀ b ∈ templateFaces, B = genCellFaceSet q b →
        Relation.ReflTransGen Rt f b := by
    intro B h
    induction h with
    | refl =>
      intro b hb hB
      obtain rfl := axr_genCellFaceSet_inj hq hf hb hB
      exact .refl
    | @tail C D _ hCD ih =>
      intro b hb hD
      obtain ⟨c, hc, rfl⟩ := axr_mem_genCellFaces.mp hCD.1
      have h2 := hCD.2.2
      rw [hD] at h2
      exact (ih c hc rfl).trans (step c hc b hb h2)
  exact main _ (hcon _ (axr_genCellFaceSet_mem hf) _ (axr_genCellFaceSet_mem hg)) g hg rfl

end AllAxes
end FlatDurer

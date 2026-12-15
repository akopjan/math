module

public import FlatDurer.Certificate.Inputs
public import FlatDurer.Certificate.Replay

public section

/-!
# The template lemma

Every rim forest of the template has an edge witness or the hub witness
(`FlatDurer.cert_template_witness`, the statement of `template_witness` in `Blueprint.lean`).

Proof: otherwise the valuation `nu par` of the forest makes every input clause of the certificate
true (`inputs_true`: structural clauses by the meaning of the variables, inequality clauses by
their integer worst case bounds), hence every clause derived by the LRAT replay (`replay_all`),
including the last one, which is empty (`last_clause`).
-/

namespace FlatDurer.Cert

open FlatDurer

theorem last_clause : clauseOf G (nClause - 1) = [] := by decide +kernel

theorem no_forest_without_witness {par : ℕ → ℕ} (hpar : IsRimForest par)
    (hE : ∀ x, tInterior x → 0 ≤ edgeScore par x) (hH : ¬ hubWitness par) : False := by
  have h := replay_all (nu par) (inputs_true hpar hE hH) (nClause - 1) (by decide)
  rw [last_clause] at h
  exact clauseTrue_nil h

end FlatDurer.Cert

namespace FlatDurer

/-- `Certificate`: every rim-rooted forest has a witness (the statement `template_witness`). -/
theorem cert_template_witness (par : ℕ → ℕ) (hpar : IsRimForest par) :
    (∃ x, tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par := by
  by_contra h
  push Not at h
  exact Cert.no_forest_without_witness hpar h.1 h.2

end FlatDurer

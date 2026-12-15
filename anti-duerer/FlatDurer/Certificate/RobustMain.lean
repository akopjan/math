module

public import FlatDurer.Certificate.RobustInputs00
public import FlatDurer.Certificate.RobustInputs01
public import FlatDurer.Certificate.RobustInputs02
public import FlatDurer.Certificate.RobustInputs03
public import FlatDurer.Certificate.RobustInputs04
public import FlatDurer.Certificate.RobustInputs05
public import FlatDurer.Certificate.Inputs

public section

/-!
# The robust template lemma

`cert_template_witness_robust`: every rim forest of the template has a robust edge witness or the
robust hub witness at tolerance `δR = 2⁻⁷⁴`.  Same certificate as `cert_template_witness`: the input
clauses are true for a forest without robust witness (`inputs_trueR`), so the replay derives a true
empty clause.
-/

namespace FlatDurer.Cert

open FlatDurer AllAxes

theorem inputs_trueR {par : ℕ → ℕ} (hpar : IsRimForest par)
    (hE : ∀ x, tInterior x → 0 ≤ edgeScoreR δR par x) (hH : ¬ hubWitnessR δR par) :
    ∀ j, j < nInput → ClauseTrue (nu par) (clauseOf G j) := by
  intro j hj
  have s := robust_block G hpar hE hH
  have hn : nInput = 17382 := rfl
  rw [hn] at hj
  by_cases h0 : j < 3708
  · exact s tags0 0 inputs0 ineqR0 j (by omega) (by rw [tags0_length]; omega)
  by_cases h1 : j < 8708
  · exact s tags1 3708 inputs1 ineqR1 j (by omega) (by rw [tags1_length]; omega)
  by_cases h2 : j < 13708
  · exact s tags2 8708 inputs2 ineqR2 j (by omega) (by rw [tags2_length]; omega)
  by_cases h3 : j < 16580
  · exact s tags3 13708 inputs3 ineqR3 j (by omega) (by rw [tags3_length]; omega)
  by_cases h4 : j < 16622
  · exact s tags4 16580 inputs4 ineqR4 j (by omega) (by rw [tags4_length]; omega)
  by_cases h5 : j < 16664
  · exact s tags5 16622 inputs5 ineqR5 j (by omega) (by rw [tags5_length]; omega)
  by_cases h6 : j < 16706
  · exact s tags6 16664 inputs6 ineqR6 j (by omega) (by rw [tags6_length]; omega)
  by_cases h7 : j < 16748
  · exact s tags7 16706 inputs7 ineqR7 j (by omega) (by rw [tags7_length]; omega)
  by_cases h8 : j < 16790
  · exact s tags8 16748 inputs8 ineqR8 j (by omega) (by rw [tags8_length]; omega)
  by_cases h9 : j < 16832
  · exact s tags9 16790 inputs9 ineqR9 j (by omega) (by rw [tags9_length]; omega)
  by_cases h10 : j < 16874
  · exact s tags10 16832 inputs10 ineqR10 j (by omega) (by rw [tags10_length]; omega)
  by_cases h11 : j < 16916
  · exact s tags11 16874 inputs11 ineqR11 j (by omega) (by rw [tags11_length]; omega)
  by_cases h12 : j < 16958
  · exact s tags12 16916 inputs12 ineqR12 j (by omega) (by rw [tags12_length]; omega)
  by_cases h13 : j < 17000
  · exact s tags13 16958 inputs13 ineqR13 j (by omega) (by rw [tags13_length]; omega)
  by_cases h14 : j < 17042
  · exact s tags14 17000 inputs14 ineqR14 j (by omega) (by rw [tags14_length]; omega)
  by_cases h15 : j < 17084
  · exact s tags15 17042 inputs15 ineqR15 j (by omega) (by rw [tags15_length]; omega)
  by_cases h16 : j < 17126
  · exact s tags16 17084 inputs16 ineqR16 j (by omega) (by rw [tags16_length]; omega)
  by_cases h17 : j < 17168
  · exact s tags17 17126 inputs17 ineqR17 j (by omega) (by rw [tags17_length]; omega)
  by_cases h18 : j < 17210
  · exact s tags18 17168 inputs18 ineqR18 j (by omega) (by rw [tags18_length]; omega)
  by_cases h19 : j < 17252
  · exact s tags19 17210 inputs19 ineqR19 j (by omega) (by rw [tags19_length]; omega)
  by_cases h20 : j < 17294
  · exact s tags20 17252 inputs20 ineqR20 j (by omega) (by rw [tags20_length]; omega)
  by_cases h21 : j < 17336
  · exact s tags21 17294 inputs21 ineqR21 j (by omega) (by rw [tags21_length]; omega)
  by_cases h22 : j < 17378
  · exact s tags22 17336 inputs22 ineqR22 j (by omega) (by rw [tags22_length]; omega)
  by_cases h23 : j < 17382
  · exact s tags23 17378 inputs23 ineqR23 j (by omega) (by rw [tags23_length]; omega)
  omega

theorem no_forest_without_robust_witness {par : ℕ → ℕ} (hpar : IsRimForest par)
    (hE : ∀ x, tInterior x → 0 ≤ edgeScoreR δR par x) (hH : ¬ hubWitnessR δR par) : False := by
  have h := replay_all (nu par) (inputs_trueR hpar hE hH) (nClause - 1) (by decide)
  rw [last_clause] at h
  exact clauseTrue_nil h

end FlatDurer.Cert

namespace FlatDurer

/-- The robust template lemma (needed by the all-axes theorem). -/
theorem cert_template_witness_robust (par : ℕ → ℕ) (hpar : IsRimForest par) :
    (∃ x, tInterior x ∧ AllAxes.edgeScoreR AllAxes.δR par x < 0) ∨
      AllAxes.hubWitnessR AllAxes.δR par := by
  by_contra h
  push Not at h
  exact Cert.no_forest_without_robust_witness hpar h.1 h.2

end FlatDurer

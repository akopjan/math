module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace BoxPiercing

/-- The primary label comes from an integer polynomial with p bounded coefficients. -/
noncomputable def labelPolynomial {p n : ℕ} (a : Fin p → Fin n) : Polynomial ℤ :=
  ∑ i : Fin p, Polynomial.C (a i : ℤ) * Polynomial.X ^ (i : ℕ)

theorem labelPolynomial_coeff {p n : ℕ} (a : Fin p → Fin n) (j : Fin p) :
    (labelPolynomial a).coeff j = (a j : ℤ) := by
  classical
  simp only [labelPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ h
    have hn : (b : ℕ) ≠ (j : ℕ) := fun e => h (Fin.ext e)
    simp [hn, Ne.symm hn]
  · simp

theorem labelPolynomial_injective {p n : ℕ} :
    Function.Injective (labelPolynomial (p := p) (n := n)) := by
  intro a b h
  funext j
  apply Fin.ext
  have he := congrArg (fun f : Polynomial ℤ => f.coeff j) h
  simpa only [labelPolynomial_coeff, Int.ofNat_inj] using he

theorem labelPolynomial_degree {p n : ℕ} (hp : 0 < p) (a : Fin p → Fin n) :
    (labelPolynomial a).natDegree < p := by
  classical
  change (∑ i : Fin p, Polynomial.C (a i : ℤ) * Polynomial.X ^ (i : ℕ)).natDegree < p
  have H : (∑ i : Fin p, Polynomial.C (a i : ℤ) * Polynomial.X ^ (i : ℕ)).natDegree ≤ p-1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
  omega

/-- Equality at p distinct integer evaluation points forces equality of words. -/
theorem labels_separate {p n : ℕ} (hp : 0 < p) {I : Type*}
    (t : I → ℤ) (ht : Function.Injective t)
    (a b : Fin p → Fin n) (J : Finset I) (hJ : p ≤ J.card)
    (he : ∀ j ∈ J, (labelPolynomial a).eval (t j) = (labelPolynomial b).eval (t j)) :
    a = b := by
  classical
  apply labelPolynomial_injective
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ (J.image t)
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact he j hj
  · rw [Finset.card_image_of_injective _ ht]
    exact (max_lt (labelPolynomial_degree hp a) (labelPolynomial_degree hp b)).trans_le hJ

/-- Bounded polynomial evaluations used as finite primary labels. -/
theorem label_eval_bounds {p n : ℕ} (hp : 0 < p)
    (a : Fin p → Fin n) (i : ℕ) :
    0 ≤ (labelPolynomial a).eval (i : ℤ) ∧
      (labelPolynomial a).eval (i : ℤ) < (n*p*(i+1)^p+1 : ℕ) := by
  classical
  simp only [labelPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  constructor
  · exact Finset.sum_nonneg (fun j _ => by positivity)
  · have h (j : Fin p) : (a j : ℤ)*(i : ℤ)^(j : ℕ) ≤
        (n : ℤ)*((i:ℤ)+1)^p := by
      have h₁ : (a j : ℤ) ≤ n := by exact_mod_cast (Nat.le_of_lt (a j).isLt)
      have h₂ : (i : ℤ)^(j : ℕ) ≤ ((i:ℤ)+1)^p := by
        have hj := j.isLt
        calc
          _ ≤ ((i:ℤ)+1)^(j : ℕ) := by gcongr; omega
          _ ≤ _ := by gcongr <;> omega
      exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
    calc
      _ ≤ ∑ j : Fin p, (n : ℤ)*((i:ℤ)+1)^p := Finset.sum_le_sum (fun j _ => h j)
      _ < _ := by simp; push_cast; nlinarith

/-- Each slot receives a different integer evaluation point in a finite
alphabet of size n*p*(card I+1)^p+1. -/
noncomputable def finitePrimary {I : Type*} [Fintype I] {p n : ℕ} (hp : 0 < p)
    (i : I) (a : Fin p → Fin n) :
    Fin (n*p*(Fintype.card I+1)^p+1) := by
  classical
  let z := (labelPolynomial a).eval ((Fintype.equivFin I i : ℕ) : ℤ)
  have hz := label_eval_bounds hp a (Fintype.equivFin I i)
  refine ⟨z.toNat,?_⟩
  have h : z.toNat < n*p*((Fintype.equivFin I i : ℕ)+1)^p+1 := by
    have hh : (z.toNat : ℤ) < ((n*p*((Fintype.equivFin I i : ℕ)+1)^p+1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hz.1]
      exact hz.2
    exact_mod_cast hh
  exact h.trans_le (by gcongr; exact Nat.le_of_lt (Fintype.equivFin I i).isLt)

/-- Separation for finite labels. -/
theorem finitePrimary_separate {I : Type*} [Fintype I] [DecidableEq I]
    {p n : ℕ} (hp : 0 < p) (a b : Fin p → Fin n) (J : Finset I)
    (hJ : p ≤ J.card)
    (he : ∀ i ∈ J, finitePrimary hp i a = finitePrimary hp i b) : a = b := by
  classical
  apply labels_separate hp (fun i : I => ((Fintype.equivFin I i : ℕ) : ℤ))
    (fun i j h => (Fintype.equivFin I).injective (Fin.ext (Int.ofNat_inj.mp h))) a b J hJ
  intro i hi
  have H := congrArg Fin.val (he i hi)
  change ((labelPolynomial a).eval ((Fintype.equivFin I i : ℕ) : ℤ)).toNat =
    ((labelPolynomial b).eval ((Fintype.equivFin I i : ℕ) : ℤ)).toNat at H
  have H' := congrArg (fun n : ℕ => (n : ℤ)) H
  rwa [Int.toNat_of_nonneg (label_eval_bounds hp a (Fintype.equivFin I i)).1,
    Int.toNat_of_nonneg (label_eval_bounds hp b (Fintype.equivFin I i)).1] at H' 

end BoxPiercing

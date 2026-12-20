module

public import HamSandwich.Theorems.OddDegree
public import HamSandwich.Theorems.BorsukUlam
public import HamSandwich.Theorems.HamSandwich
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false

open scoped RealInnerProductSpace

-- ==================================================================
-- 1. SphereOddDegree.odd_degree_of_odd_sphere_self_map
-- ==================================================================

#check SphereOddDegree.odd_degree_of_odd_sphere_self_map
#print SphereOddDegree.odd_degree_of_odd_sphere_self_map
#print axioms SphereOddDegree.odd_degree_of_odd_sphere_self_map

def ExpectedOddDegreeStatement : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (f : C(SphereOddDegree.Sphere n, SphereOddDegree.Sphere n)) (hf : SphereOddDegree.IsOddMap f),
    Odd (SphereOddDegree.degreeOfIso (SphereOddDegree.sphereTopHomologyIso_unconditional n hn) f)

example : ExpectedOddDegreeStatement :=
  fun n hn f hf => SphereOddDegree.odd_degree_of_odd_sphere_self_map hn f hf


-- ==================================================================
-- 2. SphereOddDegree.odd_canonical_degree_of_odd_sphere_self_map
-- ==================================================================

#check SphereOddDegree.odd_canonical_degree_of_odd_sphere_self_map
#print SphereOddDegree.odd_canonical_degree_of_odd_sphere_self_map
#print axioms SphereOddDegree.odd_canonical_degree_of_odd_sphere_self_map

def ExpectedCanonicalDegreeStatement : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (f : C(SphereOddDegree.Sphere n, SphereOddDegree.Sphere n)) (hf : SphereOddDegree.IsOddMap f),
    Odd (SphereOddDegree.final_sphereOrientationPos.degree hn f)

example : ExpectedCanonicalDegreeStatement :=
  fun n hn f hf => SphereOddDegree.odd_canonical_degree_of_odd_sphere_self_map hn f hf


-- ==================================================================
-- 3. SphereOddDegree.borsuk_ulam
-- ==================================================================

#check SphereOddDegree.borsuk_ulam
#print SphereOddDegree.borsuk_ulam
#print axioms SphereOddDegree.borsuk_ulam

def ExpectedBorsukUlamStatement : Prop :=
  ∀ (n : ℕ) (f : C(SphereOddDegree.Sphere (n + 1), EuclideanSpace ℝ (Fin (n + 1)))),
    ∃ x : SphereOddDegree.Sphere (n + 1), f x = f (-x)

example : ExpectedBorsukUlamStatement :=
  fun n f => SphereOddDegree.borsuk_ulam f


-- ==================================================================
-- 4. SphereOddDegree.HamSandwich.ham_sandwich_measure_hyperplane_null
-- ==================================================================

#check SphereOddDegree.HamSandwich.ham_sandwich_measure_hyperplane_null
#print SphereOddDegree.HamSandwich.ham_sandwich_measure_hyperplane_null
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_measure_hyperplane_null

def ExpectedMeasureHyperplaneNullStatement : Prop :=
  ∀ (n : ℕ) (μ : Fin (n + 1) → MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ (j : Fin (n + 1)), MeasureTheory.IsFiniteMeasure (μ j)]
    (hnull : ∀ (j : Fin (n + 1)) (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → (μ j) {x | inner ℝ w x = c} = 0),
    ∃ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 ∧
      ∀ (j : Fin (n + 1)), (μ j) {x | inner ℝ w x ≤ c} = (μ j) {x | c ≤ inner ℝ w x}

example : ExpectedMeasureHyperplaneNullStatement :=
  fun n μ _ hnull => SphereOddDegree.HamSandwich.ham_sandwich_measure_hyperplane_null μ hnull


-- ==================================================================
-- 5. SphereOddDegree.HamSandwich.ham_sandwich_measure
-- ==================================================================

#check SphereOddDegree.HamSandwich.ham_sandwich_measure
#print SphereOddDegree.HamSandwich.ham_sandwich_measure
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_measure

def ExpectedMeasureStatement : Prop :=
  ∀ (n : ℕ) (μ : Fin (n + 1) → MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ (j : Fin (n + 1)), MeasureTheory.IsFiniteMeasure (μ j)]
    (hnull : ∀ (j : Fin (n + 1)) (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → (μ j) {x | inner ℝ w x = c} = 0)
    (hne : ∃ j, μ j ≠ 0),
    ∃ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 ∧
      ∀ (j : Fin (n + 1)), (μ j) {x | inner ℝ w x ≤ c} = (μ j) {x | c ≤ inner ℝ w x}

example : ExpectedMeasureStatement :=
  fun n μ _ hnull hne => SphereOddDegree.HamSandwich.ham_sandwich_measure μ hnull hne


-- ==================================================================
-- 6. SphereOddDegree.HamSandwich.ham_sandwich_measure_param
-- ==================================================================

#check SphereOddDegree.HamSandwich.ham_sandwich_measure_param
#print SphereOddDegree.HamSandwich.ham_sandwich_measure_param
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_measure_param

def ExpectedMeasureParamStatement : Prop :=
  ∀ (n : ℕ) (μ : Fin (n + 1) → MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ (j : Fin (n + 1)), MeasureTheory.IsFiniteMeasure (μ j)]
    (hnull : ∀ (j : Fin (n + 1)) (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → (μ j) {x | inner ℝ w x = c} = 0)
    (hne : ∃ j, μ j ≠ 0),
    ∃ p : SphereOddDegree.Sphere (n + 1), SphereOddDegree.HamSandwich.spatial p.val ≠ 0 ∧
      ∀ (j : Fin (n + 1)), (μ j) (SphereOddDegree.HamSandwich.posHalf p.val) = (μ j) {x | SphereOddDegree.HamSandwich.affFun p.val x ≤ 0}

example : ExpectedMeasureParamStatement :=
  fun n μ _ hnull hne => SphereOddDegree.HamSandwich.ham_sandwich_measure_param μ hnull hne


-- ==================================================================
-- 7. SphereOddDegree.HamSandwich.ham_sandwich_point_set
-- ==================================================================

#check SphereOddDegree.HamSandwich.ham_sandwich_point_set
#print SphereOddDegree.HamSandwich.ham_sandwich_point_set
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_point_set

def ExpectedPointSetStatement : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Finset (EuclideanSpace ℝ (Fin (n + 1))))
    (hne : ∃ j, (A j).Nonempty),
    ∃ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 ∧
      ∀ (j : Fin (n + 1)),
        2 * ((A j).filter (fun x => c < inner ℝ w x)).card ≤ (A j).card ∧
        2 * ((A j).filter (fun x => inner ℝ w x < c)).card ≤ (A j).card

example : ExpectedPointSetStatement :=
  fun n A hne => SphereOddDegree.HamSandwich.ham_sandwich_point_set A hne


-- ==================================================================
-- 8. SphereOddDegree.HamSandwich.ham_sandwich_point_set_all
-- ==================================================================

#check SphereOddDegree.HamSandwich.ham_sandwich_point_set_all
#print SphereOddDegree.HamSandwich.ham_sandwich_point_set_all
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_point_set_all

def ExpectedPointSetAllStatement : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Finset (EuclideanSpace ℝ (Fin (n + 1)))),
    ∃ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 ∧
      ∀ (j : Fin (n + 1)),
        2 * ((A j).filter (fun x => c < inner ℝ w x)).card ≤ (A j).card ∧
        2 * ((A j).filter (fun x => inner ℝ w x < c)).card ≤ (A j).card

example : ExpectedPointSetAllStatement :=
  fun n A => SphereOddDegree.HamSandwich.ham_sandwich_point_set_all A

module

public import OldActiveNormalization
public import MaximalExteriorCore
public import Mathlib.Data.Nat.Nth

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped BigOperators
namespace PL

/-- All finitely valued choices (face labels, active masks and the
ordering of the masses) can be frozen by one subsequence, using the
product of their finite label types. -/
theorem finite_const_subseq {A : Type*} [Finite A] (f : ℕ → A) :
    ∃ a : A, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, f (k n) = a := by
  classical
  obtain ⟨a,ha⟩ := Finite.exists_infinite_fiber f
  have hi : (Set.ofPred (fun n => f n = a)).Infinite := by
    exact Set.infinite_coe_iff.mp ha
  exact ⟨a,Nat.nth (fun n => f n = a),Nat.nth_strictMono hi,Nat.nth_mem_of_infinite hi⟩

/-- Restriction to the frozen positive support loses no old weight. -/
theorem sum_restrict_support {I E : Type*} [Fintype I] [AddCommMonoid E]
    (J : Finset I) (v : I → E) (hv : ∀ i ∉ J, v i = 0) :
    ∑ i : J,v i.val = ∑ i,v i := by
  classical
  change ∑ i ∈ J.attach,v i.val = ∑ i,v i
  rw [Finset.sum_attach J]
  exact (Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => hv i hi))

set_option maxHeartbeats 1000000 in
/-- The old limit of short exterior formulas on the fixed reserve is
admissible, and every fixed active mark remains an exact contact. -/
theorem MaximalExteriorFamily.limit_old_config {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} (f : MaximalExteriorFamily σ st)
    (hσ : σ.val ∉ st.S) {ι : Type*} [Fintype ι]
    (idx : ι → st.faceMarks σ)
    (y : ℕ → PL.𝔼 n) (Y : ℕ → PL.𝔼 N) (y₀ : PL.𝔼 n)
    (hy : Tendsto y atTop (𝓝 y₀)) (hyD : ∀ k,y k ∈ f.D)
    (hY : Tendsto Y atTop (𝓝 (st.extMap σ y₀)))
    (hshort : ∀ k (i : st.faceMarks σ),
      ‖Y k-(st.marks i.val).q‖ ≤ ‖y k-X.chart σ (st.marks i.val).p‖)
    (hcontact : ∀ k i,
      ‖Y k-(st.marks (idx i).val).q‖ = ‖y k-X.chart σ (st.marks (idx i).val).p‖) :
    ∃ G : OldActiveConfig st σ ι, X.chart σ G.y.val = y₀ ∧
      ∀ i,G.idx i = (idx i).val := by
  classical
  have hy₀ : y₀ ∈ f.D := f.compact.isClosed.mem_of_tendsto hy (Eventually.of_forall hyD)
  obtain ⟨x,hx,hex,_,hdom⟩ := f.located y₀ hy₀
  have hlim (i : st.faceMarks σ) :
      ‖st.extMap σ y₀-(st.marks i.val).q‖ ≤ ‖y₀-X.chart σ (st.marks i.val).p‖ :=
    le_of_tendsto_of_tendsto ((hY.sub tendsto_const_nhds).norm)
      ((hy.sub tendsto_const_nhds).norm) (Eventually.of_forall fun k => hshort k i)
  have hadm : y₀ ∈ st.extAdm σ := by
    rw [st.extAdm_eq σ hσ]
    refine ⟨hdom,⟨x,hx,hex⟩,?_⟩
    intro i hi
    have h := hlim ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    unfold contactDefect
    rw [dist_eq_norm,dist_eq_norm]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have hc (i : ι) : contactDefect X σ (st.extMap σ) (st.marks (idx i).val) y₀ = 0 := by
    let q := (st.marks (idx i).val).q
    let p := X.chart σ (st.marks (idx i).val).p
    have hleft : Tendsto (fun k => ‖Y k-q‖) atTop (𝓝 ‖st.extMap σ y₀-q‖) :=
      (hY.sub tendsto_const_nhds).norm
    have hright : Tendsto (fun k => ‖y k-p‖) atTop (𝓝 ‖y₀-p‖) :=
      (hy.sub tendsto_const_nhds).norm
    have he : (fun k => ‖Y k-q‖) = (fun k => ‖y k-p‖) := funext fun k => hcontact k i
    rw [he] at hleft
    have h := tendsto_nhds_unique hleft hright
    change ‖st.extMap σ y₀-(st.marks (idx i).val).q‖ =
      ‖y₀-X.chart σ (st.marks (idx i).val).p‖ at h
    unfold contactDefect
    rw [dist_eq_norm,dist_eq_norm]
    rw [h]
    ring
  let G : OldActiveConfig st σ ι := {
    unprocessed := hσ
    y := ⟨x,X.K.convexHull_subset_space σ.property hx⟩
    y_face := hx
    y_adm := by rw [hex]; exact hadm
    idx := fun i => (idx i).val
    mark_face := fun i => (Finset.mem_filter.mp (idx i).property).2
    mark_active := fun i => by rw [hex]; exact hc i }
  exact ⟨G,hex,fun _ => rfl⟩

end PL

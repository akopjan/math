module

public import ExteriorPLApprox

@[expose] public section

noncomputable section
open Set Metric
namespace PL

/-- A graph of a short map need not have a full domain. -/
def ShortGraph {n N : ℕ} (s : Set (PL.𝔼 n × PL.𝔼 N)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, dist a.2 b.2 ≤ dist a.1 b.1

/-- The one-point extension property follows from finite metric
interpolation and the finite intersection property of compact balls. -/
theorem ShortGraph.exists_value {n N : ℕ} (hn : 0 < n) (hle : n ≤ N)
    {s : Set (PL.𝔼 n × PL.𝔼 N)} (hs : ShortGraph s) (x : PL.𝔼 n) :
    ∃ y : PL.𝔼 N, ∀ a ∈ s, dist y a.2 ≤ dist x a.1 := by
  classical
  by_cases hempty : s.Nonempty
  · obtain ⟨a,ha⟩ := hempty
    let B (i : s) : Set (PL.𝔼 N) := closedBall i.val.2 (dist x i.val.1)
    have hF (I : Finset s) : ((closedBall a.2 (dist x a.1)) ∩ ⋂ i ∈ I, B i).Nonempty := by
      let J := insert ⟨a,ha⟩ I
      have hp (i) (hi : i ∈ J) (j) (hj : j ∈ J) :
          ‖i.val.2-j.val.2‖ ≤ ‖i.val.1-j.val.1‖ := by
        simpa only [← dist_eq_norm] using hs i.val i.property j.val j.property
      obtain ⟨R,hR,W,hW,hI,_⟩ := finite_short_interpolation hn hle J
        (fun i => i.val.1) (fun i => i.val.2) hp (‖x‖+1) (by positivity)
      have hx : x ∈ closedBall 0 R := by
        rw [mem_closedBall,dist_zero_right]; linarith
      have hball (i : s) (hi : i ∈ J) : W x ∈ B i := by
        change dist (W x) i.val.2 ≤ dist x i.val.1
        rw [← (hI i hi).1]
        simpa using hW.dist_le_mul x hx i.val.1 (hI i hi).2
      refine ⟨W x,?_,?_⟩
      · exact hball ⟨a,ha⟩ (Finset.mem_insert_self ..)
      · exact mem_iInter₂.mpr fun i hi => hball i (Finset.mem_insert_of_mem hi)
    obtain ⟨y,_,hy⟩ := (isCompact_closedBall a.2 (dist x a.1)).inter_iInter_nonempty
      B (fun _ => isClosed_closedBall) hF
    exact ⟨y,fun i hi => mem_iInter.mp hy ⟨i,hi⟩⟩
  · exact ⟨0,fun a ha => (hempty ⟨a,ha⟩).elim⟩

/-- A short map on any subset extends to a globally short map without
changing its values on the subset. This makes it possible to use a
controlled-slope approximation on a relative reserve in the coverage
theorem, instead of rebuilding it by unconstrained interpolation. -/
theorem extend_short_on_subset {n N : ℕ} (hn : 0 < n) (hle : n ≤ N)
    (D : Set (PL.𝔼 n)) (f : PL.𝔼 n → PL.𝔼 N) (hf : LipschitzOnWith 1 f D) :
    ∃ U : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 U ∧ EqOn U f D := by
  classical
  let r : Set (PL.𝔼 n × PL.𝔼 N) := (fun x => (x,f x)) '' D
  have hr : ShortGraph r := by
    rintro a ⟨x,hx,rfl⟩ b ⟨y,hy,rfl⟩
    simpa using hf.dist_le_mul x hx y hy
  let S : Set (Set (PL.𝔼 n × PL.𝔼 N)) := {s | ShortGraph s}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hlin hne
    refine ⟨⋃₀ c,?_,fun s hs => subset_sUnion_of_mem hs⟩
    rintro a ⟨s,hs,ha⟩ b ⟨t,ht,hb⟩
    rcases hlin.total hs ht with hst | hts
    · exact hc ht a (hst ha) b hb
    · exact hc hs a ha b (hts hb)
  obtain ⟨m,hrm,hm⟩ := zorn_subset_nonempty S hchain r hr
  have hms : ShortGraph m := hm.prop
  have htotal (x : PL.𝔼 n) : ∃ y : PL.𝔼 N, (x,y) ∈ m := by
    obtain ⟨y,hy⟩ := hms.exists_value hn hle x
    have hnew : insert (x,y) m ∈ S := by
      intro a ha b hb
      rcases mem_insert_iff.mp ha with rfl | ha
      · rcases mem_insert_iff.mp hb with rfl | hb
        · simp
        · exact hy b hb
      · rcases mem_insert_iff.mp hb with rfl | hb
        · rw [dist_comm a.2 y,dist_comm a.1 x]
          exact hy a ha
        · exact hms a ha b hb
    exact ⟨y,hm.eq_of_le hnew (subset_insert _ _) ▸ mem_insert _ _⟩
  let U (x : PL.𝔼 n) := (htotal x).choose
  have hU (x) : (x,U x) ∈ m := (htotal x).choose_spec
  refine ⟨U,?_,?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa using hms (x,U x) (hU x) (y,U y) (hU y)
  · intro x hx
    have h := hms (x,U x) (hU x) (x,f x) (hrm ⟨x,hx,rfl⟩)
    simpa using h

end PL

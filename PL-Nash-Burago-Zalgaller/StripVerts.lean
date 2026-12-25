module

public import StripRun
public import StripMarks
public import StripFull

@[expose] public section

/-! The new marks of the strip run (§8) and their number near one point (§13, Step 1).
The marks are the vertices of the exact cells in the face plane. All marks which are
active at one strip point are exact from a common point of the run, so their affine
formulas occur in one list whose length depends only on the dimensions. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace
namespace PL
variable {d N s : ℕ} {ι : Type} [Fintype ι] {F : PL.𝔼 d → PL.𝔼 N} {D : Set (PL.𝔼 d)} {e : ℝ}

/-- Exact chords of an approximation of a strictly short map are short. -/
theorem StripRun.chord_lt (u : StripRun F D s e) {c r : ℝ} (hc : c < 1)
    (hF : ∀ x ∈ D, ∀ y ∈ D, ‖F x-F y‖ ≤ c*‖x-y‖) (hr : 2*e < (1-c)*r) {x y : PL.𝔼 d}
    (hx : x ∈ D) (hy : y ∈ D) (h : dist (u.U x) (u.U y) = dist x y) : dist x y < r := by
  have h1 := hF x hx y hy
  have h2 := u.close x hx
  have h3 := u.close y hy
  have h4 : u.U x-u.U y = (F x-F y)+(u.U x-F x)-(u.U y-F y) := by abel
  have h5 : dist (u.U x) (u.U y) ≤ c*dist x y+2*e := by
    rw [dist_eq_norm,dist_eq_norm,h4]
    have h6 := norm_sub_le ((F x-F y)+(u.U x-F x)) (u.U y-F y)
    have h7 := norm_add_le (F x-F y) (u.U x-F x)
    linarith
  rw [h] at h5
  have h1c : 0 < 1-c := by linarith
  refine lt_of_mul_lt_mul_left ?_ h1c.le
  linarith

/-- The run as a map with exact cells in the slice `H`. -/
def StripRun.exactRun (u : StripRun F D s e) (hD : IsCompact D) (p : ι → PL.𝔼 d) (q : ι → PL.𝔼 N)
    (H : Submodule ℝ (PL.𝔼 d)) {c r : ℝ} (hc : c < 1) (hr0 : 0 < r)
    (hF : ∀ x ∈ D, ∀ y ∈ D, ‖F x-F y‖ ≤ c*‖x-y‖) (hr : 2*e < (1-c)*r)
    (hball : ∀ x ∈ D, x ∈ H → (∀ i, ‖u.U x-q i‖ ≤ ‖x-p i‖) → closedBall x r ⊆ D) :
    ExactRun d N ι where
  U := u.U
  D := D
  num := u.num
  Q := fun a => u.Q a ∩ D
  B := u.B
  closed := fun a => (u.closed a).inter hD.isClosed
  isom := u.isom
  formula := fun a x hx => u.formula a x hx.1 hx.2
  cover := fun x hx => by
    obtain ⟨a,ha⟩ := mem_iUnion.mp (u.cover hx)
    exact mem_iUnion.mpr ⟨a,ha,hx⟩
  compact := hD
  short := fun x _ y _ => by simpa using u.lip.dist_le_mul x y
  p := p
  q := q
  H := H
  r := r
  r_pos := hr0
  ball := hball
  chord := fun _ hx _ _ _ hy _ _ h => u.chord_lt hc hF hr hx hy h

/-- The vertices of the exact cells are new marks. -/
theorem ExactRun.newMarks (R : ExactRun d N ι) {Z : ContactCenter d N ι} (hp : Z.p = R.p)
    (hq : Z.q = R.q) {ν : PL.𝔼 d} (hH : ∀ x, x ∈ R.H ↔ ⟪ν,x⟫ = 0) {K : Set (PL.𝔼 d)}
    (hK : K ⊆ R.D) : Z.NewMarks ν R.U K R.verts_finite.toFinset where
  plane := fun a ha => (hH a).mp ((R.verts_finite.mem_toFinset.mp ha).1.2.1)
  adm := fun a ha i => by
    rw [hp,hq]; exact (R.verts_finite.mem_toFinset.mp ha).1.2.2 i
  exact := fun x hx hνx hadm => by
    rw [hp,hq] at hadm
    have hxa : x ∈ R.adm := ⟨hK hx,(hH x).mpr hνx,hadm⟩
    have h1 : (R.verts ∩ R.cell x).Nonempty := by
      rw [← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨x,R.mem_hull hxa⟩
    obtain ⟨a,ha,hac⟩ := h1
    refine ⟨a,R.verts_finite.mem_toFinset.mpr ha,?_,fun i hi => ?_⟩
    · filter_upwards [R.exact_near hxa] with z hz using hz a hac
    · rw [hp,hq] at hi ⊢
      exact hac.2.2 hi

/-- New marks which are exact from one point of the run have boundedly many formulas. -/
theorem StripRun.vert_card (u : StripRun F D s e) (R : ExactRun d N ι) (hU : R.U = u.U) {c r : ℝ}
    (hc : c < 1) (hF : ∀ x ∈ D, ∀ y ∈ D, ‖F x-F y‖ ≤ c*‖x-y‖) (hr : 2*e < (1-c)*r)
    (hRD : R.D = D) {y : PL.𝔼 d} (hy : y ∈ D) (hyb : closedBall y r ⊆ D) (S : Set (PL.𝔼 d))
    (hS : S ⊆ R.verts) (hex : ∀ a ∈ S, ‖u.U y-u.U a‖ = ‖y-a‖) (I : Finset ι)
    (hI : ∀ a ∈ S, R.act a ⊆ I) : S.Finite ∧ S.ncard ≤ 2^(s+I.card) := by
  classical
  obtain ⟨ℬ,hℬ,_,hform⟩ := u.forms y hy
  have h1 : ∀ a ∈ S, R.forms a ⊆ ℬ := by
    intro a ha
    have haD : a ∈ D := hRD ▸ (hS ha).1.1
    have hd : dist (u.U y) (u.U a) = dist y a := by
      rw [dist_eq_norm,dist_eq_norm]; exact hex a ha
    have hlt := u.chord_lt hc hF hr hy haD hd
    have hr0 : 0 ≤ r := dist_nonneg.trans hlt.le
    have hseg : segment ℝ y a ⊆ D :=
      ((convex_closedBall y r).segment_subset (mem_closedBall_self hr0)
        (by rw [mem_closedBall,dist_comm]; exact hlt.le)).trans hyb
    apply R.forms_sub_of_near
    rw [hU]
    refine hform a haD hseg fun z hz => ?_
    have h3 := dist_add_dist_of_mem_segment hz
    have h4 := dist_triangle (u.U y) (u.U z) (u.U a)
    have h5 : dist (u.U y) (u.U z) ≤ dist y z := by simpa using u.lip.dist_le_mul y z
    have h6 : dist (u.U z) (u.U a) ≤ dist z a := by simpa using u.lip.dist_le_mul z a
    exact le_antisymm h5 (by linarith)
  obtain ⟨h2,h3⟩ := R.vert_count S hS ℬ h1 I hI
  exact ⟨h2,h3.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

end PL

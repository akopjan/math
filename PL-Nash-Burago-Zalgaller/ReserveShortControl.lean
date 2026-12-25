module

public import ControlledExterior
public import CompactShort

@[expose] public section

noncomputable section
open Set Metric
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A locally rigid finite approximation of a uniformly strictly short
map is short on the whole reserve. The reserve need not be convex:
nearby pairs use the flat approximation on the surrounding ball, and
distant pairs use the strict margin of the old map. -/
theorem short_on_reserve_of_local_rigid
    (D K : Set E) (r c e : ℝ) (hr : 0 < r) (hc : c < 1)
    (he : 2*e ≤ (1-c)*r)
    (hball : ∀ x ∈ D, closedBall x r ⊆ K)
    (U G : E → F)
    (hG : ∀ x ∈ D, ∀ y ∈ D, dist (G x) (G y) ≤ c*dist x y)
    (hclose : ∀ x ∈ D, dist (U x) (G x) ≤ e)
    (hcont : ContinuousOn U K)
    {k : ℕ} (Q : Fin k → Set E) (hQ : ∀ i, IsClosed (Q i))
    (hcov : K ⊆ ⋃ i,Q i)
    (hrigid : ∀ i, ∀ x ∈ Q i ∩ K, ∀ y ∈ Q i ∩ K, ‖U x-U y‖ ≤ ‖x-y‖) :
    LipschitzOnWith 1 U D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one,one_mul]
  by_cases hxy : dist x y ≤ r
  · have hsub := hball x hx
    have hloc := lipschitzOn_of_finite_closed_cover (convex_closedBall x r)
      (hcont.mono hsub) hQ (hsub.trans hcov)
      (fun i a ha b hb => hrigid i a ⟨ha.1,hsub ha.2⟩ b ⟨hb.1,hsub hb.2⟩)
    rw [dist_eq_norm,dist_eq_norm]
    exact hloc x (mem_closedBall_self hr.le) y (by rwa [mem_closedBall,dist_comm])
  · have h1 := dist_triangle (U x) (G x) (U y)
    have h2 := dist_triangle (G x) (G y) (U y)
    rw [dist_comm (G y) (U y)] at h2
    have h3 := hG x hx y hy
    have h4 := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hxy)) (sub_nonneg.mpr hc.le)
    linarith [hclose x hx,hclose y hy]

/-- A flat-lemma approximation on a thickened reserve becomes an actual
checked candidate for D, retaining its affine formulas on that reserve.
In particular the required global short extension does not modify the
controlled approximation. -/
theorem MaximalExteriorFamily.approx_of_rigid_neighborhood {n N : ℕ}
    {X : Polyhedron n} {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} (f : MaximalExteriorFamily σ st)
    (hn : 0 < n) (hle : n ≤ N) (δ r e : ℝ) (hr : 0 < r)
    (he : 2*e ≤ (1-f.c)*r)
    (K : Set (PL.𝔼 n)) (hball : ∀ x ∈ f.D, closedBall x r ⊆ K)
    (W : PL.𝔼 n → PL.𝔼 N)
    (hcont : ContinuousOn W K)
    {k : ℕ} (Q : Fin k → Set (PL.𝔼 n)) (hQ : ∀ i, IsClosed (Q i))
    (hcov : K ⊆ ⋃ i,Q i)
    (hiso : ∀ i, ∀ x ∈ Q i ∩ K, ∀ y ∈ Q i ∩ K, ‖W x-W y‖ = ‖x-y‖)
    (hclose : ∀ x ∈ f.D, ‖W x-st.extMap σ x‖ ≤ e)
    (hκ : e < f.κ) (hδ : e ≤ δ/2*Real.sqrt (1-f.c^2)) :
    ∃ a : f.Approx δ, EqOn a.U W f.D ∧ a.numPieces = k := by
  have hDK : f.D ⊆ K := fun x hx => hball x hx (mem_closedBall_self hr.le)
  have hdom : f.D ⊆ st.extDom σ := fun x hx => (f.located x hx).choose_spec.2.2.2
  have hW : LipschitzOnWith 1 W f.D :=
    short_on_reserve_of_local_rigid f.D K r f.c e hr f.c_lt he hball W (st.extMap σ)
      (fun x hx y hy => f.old_short x (hdom hx) y (hdom hy))
      (fun x hx => by rw [dist_eq_norm]; exact hclose x hx)
      hcont Q hQ hcov (fun i x hx y hy => (hiso i x hx y hy).le)
  exact f.approx_of_short_on_reserve hn hle δ W hW k Q (hDK.trans hcov)
    (fun i x hx y hy => hiso i x ⟨hx.1,hDK hx.2⟩ y ⟨hy.1,hDK hy.2⟩)
    (fun x hx => (hclose x hx).trans_lt hκ) (fun x hx => (hclose x hx).trans hδ)

end PL

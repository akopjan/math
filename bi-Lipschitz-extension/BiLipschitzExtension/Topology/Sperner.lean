module

public import BiLipschitzExtension.Topology.BallImage
public import BiLipschitzExtension.Topology.Sperner.brouwer

@[expose] public section
noncomputable section

open Set

namespace BiLipschitzExtension

/-- A retraction of the Euclidean unit ball onto its unit sphere would give
a fixed-point-free self-map of the ball after composition with the antipodal
map. The fixed-point theorem used here follows from cubical Sperner. -/
theorem noRetraction (n : ℕ) (_hn : 1 ≤ n) :
    ¬ ∃ r : E n → E n, ContinuousOn r (Metric.closedBall 0 1) ∧
      MapsTo r (Metric.closedBall 0 1) (Metric.sphere 0 1) ∧
      EqOn r id (Metric.sphere 0 1) := by
  rintro ⟨r, hr, hm, he⟩
  let B := Metric.closedBall (0 : E n) 1
  let S := Metric.sphere (0 : E n) 1
  have hnorm (x : B) : ‖r x.val‖ = 1 := by
    have h : r x.val ∈ S := hm x.property
    simpa [S, Metric.mem_sphere, dist_zero_right] using h
  have hmaps (x : B) : -r x.val ∈ B := by
    change dist (-r x.val) 0 ≤ 1
    simp [dist_zero_right, hnorm x]
  let f : C(B,B) :=
    ⟨fun x => ⟨-r x.val, hmaps x⟩, (continuousOn_iff_continuous_domRestrict.mp hr).neg.subtype_mk hmaps⟩
  obtain ⟨x, hx⟩ := SpernerUpstream.brouwer_fixed_point B
    (convex_closedBall (0 : E n) 1)
    (isCompact_closedBall (0 : E n) 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ f
  have hx' : -r x.val = x.val := congrArg Subtype.val hx
  have hSx : x.val ∈ S := by
    change dist x.val 0 = 1
    rw [← hx', dist_zero_right, norm_neg, hnorm]
  have hrx : r x.val = x.val := he hSx
  rw [hrx] at hx'
  have hz : x.val = 0 := by
    have h : (2 : ℝ) • x.val = 0 := by
      rw [two_smul]
      calc
        x.val + x.val = -x.val + x.val := congrArg (fun v => v + x.val) hx'.symm
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hn : ‖x.val‖ = 1 := by
    simpa [S, Metric.mem_sphere, dist_zero_right] using hSx
  simp [hz] at hn

theorem ballImage (n : ℕ) (hn : 1 ≤ n) : BallImage n :=
  ballImage_of_noRetraction n (noRetraction n hn)

end BiLipschitzExtension
end

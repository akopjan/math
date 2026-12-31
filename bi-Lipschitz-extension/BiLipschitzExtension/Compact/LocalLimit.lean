module

public import BiLipschitzExtension.Contracts

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

/-- Compactness for maps with vanishing additive metric error on expanding balls. -/
theorem localLimit {n : ℕ} (H : ℝ) (hH : 1 ≤ H)
    (f : ℕ → E n → E n) (d : ℕ → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (h0 : ∀ i, f i 0 = 0)
    (hl : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ∀ x ∈ Metric.closedBall (0 : E n) R, ∀ y ∈ Metric.closedBall (0 : E n) R,
        dist x y / H - d i ≤ dist (f i x) (f i y) ∧
        dist (f i x) (f i y) ≤ H * dist x y + d i) :
    ∃ (φ : ℕ → ℕ) (g : E n → E n), StrictMono φ ∧ BL H univ g ∧
      ∀ R : ℝ, 0 < R → TendstoUniformlyOn (fun i => f (φ i)) g atTop
        (Metric.closedBall 0 R) := by
  classical
  have hHp : 0 < H := by linarith
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (E n)
  let R := fun j => H * ‖z j‖ + 1
  have hr : ∀ j, 0 < R j := fun j => by dsimp [R]; positivity
  let X := fun j => Metric.closedBall (0 : E n) (R j)
  have hX : ∀ j, ∀ᶠ i in atTop, f i (z j) ∈ X j := by
    intro j
    have a : ∀ᶠ i in atTop, d i < 1 := hd.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [a, hl (‖z j‖+1) (by positivity)] with i hi hb
    have hx' : z j ∈ Metric.closedBall (0:E n) (‖z j‖+1) := by simp
    have hz' : (0:E n) ∈ Metric.closedBall (0:E n) (‖z j‖+1) := by
      simp only [Metric.mem_closedBall,dist_self]
      positivity
    have hh := (hb (z j) hx' 0 hz').2
    rw [h0 i,dist_zero_right,dist_zero_right] at hh
    change dist (f i (z j)) 0 ≤ R j
    rw [dist_zero_right]
    exact hh.trans (by dsimp [R]; linarith)
  let (j : ℕ) : CompactSpace (X j) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a : ℕ → ∀ j, X j := fun i j =>
    if h : f i (z j) ∈ X j then ⟨_,h⟩
    else ⟨0,Metric.mem_closedBall.mpr (by simpa using (hr j).le)⟩
  obtain ⟨a₀,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq a
  let F := fun i => f (φ i)
  let D := fun i => d (φ i)
  have hD : Tendsto D atTop (𝓝 0) := hd.comp hφ.tendsto_atTop
  have hFa : ∀ j, Tendsto (fun i => F i (z j)) atTop (𝓝 (a₀ j).val) := by
    intro j
    have hat := (continuous_subtypeVal.tendsto (a₀ j)).comp (tendsto_pi_nhds.mp ha j)
    refine hat.congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hX j)] with i hi
    change (a (φ i) j).val = _
    simp [a,dite_eq_left hi,F]
  have hF R' (hR : 0 < R') := hφ.tendsto_atTop.eventually (hl R' hR)
  have hci : ∀ x, CauchySeq (fun i => F i x) := by
    intro x
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let η := ε / (8*H)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hz x η hη
    let r := ‖x‖+‖z j‖+1
    have hx : x ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall,dist_zero_right]
      dsimp [r]
      linarith [norm_nonneg (z j)]
    have hxj : z j ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall,dist_zero_right]
      dsimp [r]
      linarith [norm_nonneg x]
    have hDε : ∀ᶠ i in atTop, D i < ε/8 := hD.eventually (gt_mem_nhds (by positivity))
    have hbε := Metric.tendsto_nhds.mp (hFa j) (ε/8) (by positivity)
    have hFr := hF r (by dsimp [r]; positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hFr.and (hDε.and hbε))
    refine ⟨N,?_⟩
    intro i hi k hk
    have het : H * dist x (z j) < ε/8 := by
      have ht := (lt_div_iff₀ (show 0 < 8*H by positivity)).mp hj
      linarith only [ht]
    have hi1 := ((hN i hi).1 x hx (z j) hxj).2
    have hk1 := ((hN k hk).1 x hx (z j) hxj).2
    change H * dist x (z j) + D i ≥ dist (F i x) (F i (z j)) at hi1
    change H * dist x (z j) + D k ≥ dist (F k x) (F k (z j)) at hk1
    have h1 := dist_triangle (F i x) (F i (z j)) (F k x)
    have h2 := dist_triangle (F i (z j)) (a₀ j).val (F k x)
    have h3 := dist_triangle (a₀ j).val (F k (z j)) (F k x)
    rw [dist_comm (F k (z j)) (F k x)] at h3
    have hi2 := (hN i hi).2.1
    have hk2 := (hN k hk).2.1
    have hi3 := (hN i hi).2.2
    have hk3 := (hN k hk).2.2
    rw [dist_comm] at hk3
    change D i < ε/8 at hi2
    change D k < ε/8 at hk2
    linarith
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hci x)
  have hbl : BL H univ g := by
    intro x _ y _
    let r := ‖x‖+‖y‖+1
    have hx : x ∈ Metric.closedBall (0:E n) r := by
      simp only [Metric.mem_closedBall,dist_zero_right,r]
      linarith [norm_nonneg y]
    have hy : y ∈ Metric.closedBall (0:E n) r := by
      simp only [Metric.mem_closedBall,dist_zero_right,r]
      linarith [norm_nonneg x]
    have hpair := (hF r (by dsimp [r]; positivity)).mono (fun i hi => hi x hx y hy)
    have hup := le_of_tendsto_of_tendsto ((hg x).dist (hg y))
      ((tendsto_const_nhds (x:=H*dist x y)).add hD) (hpair.mono fun _ hi => hi.2)
    have hlo := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x:=dist x y/H)).sub hD) ((hg x).dist (hg y))
      (hpair.mono fun _ hi => hi.1)
    exact ⟨by
      have hb := (div_le_iff₀ hHp).mp (by simpa using hlo)
      simpa [mul_comm] using hb,by simpa using hup⟩
  refine ⟨φ,g,hφ,hbl,?_⟩
  intro r hr'
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η := min 1 (ε/(8*H))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hc : Metric.closedBall (0:E n) r ⊆ ⋃ j, Metric.ball (z j) η := by
    intro x _
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hz x η hη
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨J,hJ⟩ := (isCompact_closedBall (0:E n) r).elim_finite_subcover
    (fun j => Metric.ball (z j) η) (fun _ => Metric.isOpen_ball) hc
  have hDε : ∀ᶠ i in atTop, D i < ε/8 := hD.eventually (gt_mem_nhds (by positivity))
  have hGε : ∀ᶠ i in atTop, ∀ j ∈ J, dist (F i (z j)) (g (z j)) < ε/8 :=
    (eventually_all_finset J).mpr fun j _ => Metric.tendsto_nhds.mp (hg _) (ε/8) (by positivity)
  filter_upwards [hDε,hGε,hF (r+1) (by linarith)] with i hi hG hball x hx
  obtain ⟨j,hj,hjx⟩ := Set.mem_iUnion₂.mp (hJ hx)
  have hjx' : dist x (z j) < η := hjx
  have hx' : x ∈ Metric.closedBall (0:E n) (r+1) :=
    Metric.closedBall_subset_closedBall (by linarith) hx
  have hz' : z j ∈ Metric.closedBall (0:E n) (r+1) := by
    rw [Metric.mem_closedBall]
    have ha := dist_triangle (z j) x 0
    rw [dist_comm (z j) x] at ha
    have hb := Metric.mem_closedBall.mp hx
    have hc : η ≤ 1 := min_le_left _ _
    linarith
  have hHη : H * dist x (z j) < ε/8 := by
    have hh := hjx'.trans_le (min_le_right _ _)
    have h := (lt_div_iff₀ (show 0 < 8*H by positivity)).mp hh
    linarith only [h]
  have hA := (hbl x (mem_univ _) (z j) (mem_univ _)).2
  have hB := (hball x hx' (z j) hz').2
  change dist (F i x) (F i (z j)) ≤ H * dist x (z j) + D i at hB
  have hC := hG j hj
  have h1 := dist_triangle (g x) (g (z j)) (F i x)
  have h2 := dist_triangle (g (z j)) (F i (z j)) (F i x)
  rw [dist_comm (g (z j)) (F i (z j)),dist_comm (F i (z j)) (F i x)] at h2
  change dist (g x) (F i x) < ε
  linarith

end BiLipschitzExtension
end

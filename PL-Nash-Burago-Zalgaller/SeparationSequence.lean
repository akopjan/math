module

public import MaximalExteriorCore
public import MathlibImports

@[expose] public section

noncomputable section
open Set Filter Metric Topology
namespace PL

/-- The compactness step in the local-injectivity proof: if distinct
colliding pairs cannot converge to the same point as the accuracy index
goes to infinity, one uniform positive local separation radius works
for all sufficiently large indices. -/
theorem uniform_separation_of_no_limit_collision
    {X Y : Type*} [MetricSpace X] [CompactSpace X] (g : ℕ → X → Y)
    (hno : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
      ∀ (a b : ℕ → X) (z : X), Tendsto a atTop (𝓝 z) → Tendsto b atTop (𝓝 z) →
        (∀ n, a n ≠ b n ∧ g (k n) (a n) = g (k n) (b n)) → False) :
    ∃ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y, dist x y < r → g n x = g n y → x = y := by
  by_contra hn
  push_neg at hn
  have hseq (n : ℕ) : ∃ k ≥ n, ∃ a b : X,
      dist a b < 1/((n:ℝ)+1) ∧ g k a = g k b ∧ a ≠ b := by
    obtain ⟨k,hk,a,b,hab,he,hn⟩ := hn (1/((n:ℝ)+1)) (by positivity) n
    exact ⟨k,hk,a,b,hab,he,hn⟩
  choose k hk a b hab he hne using hseq
  obtain ⟨z,_,φ,hφ,haz⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (a n))
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hlim : Tendsto (fun n : ℕ => 1/((φ n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ'
  have hbz : Tendsto (b ∘ φ) atTop (𝓝 z) := by
    rw [Metric.tendsto_nhds] at haz ⊢
    intro ε hε
    have h1 := haz (ε/2) (half_pos hε)
    have h2 := hlim.eventually_lt_const (half_pos hε)
    filter_upwards [h1,h2] with n h1 h2
    have hdist := dist_triangle (b (φ n)) (a (φ n)) z
    rw [dist_comm (b (φ n)) (a (φ n))] at hdist
    change dist (b (φ n)) z < ε
    change dist (a (φ n)) z < ε/2 at h1
    linarith [hab (φ n)]
  exact hno (k ∘ φ) (hk'.comp hφ') (a ∘ φ) (b ∘ φ) z haz hbz
    (fun n => ⟨hne (φ n), he (φ n)⟩)

/-- Increasing the permissible error never changes the exterior formula,
its coverage, or its separation property. -/
def MaximalExteriorFamily.Approx.weaken {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} {f : MaximalExteriorFamily σ st} {δ ε : ℝ}
    (a : f.Approx δ) (h : δ ≤ ε) : f.Approx ε :=
  by
    refine ⟨a.U, a.short, a.numPieces, a.Q, a.rigid, a.pieces_cover, a.approxκ, ?_⟩
    intro x hx
    exact (a.approxδ x hx).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h (by norm_num)) (Real.sqrt_nonneg _))

/-- In D the common injectivity cover need not be guessed in advance.
Choose the approximating sequence first. A sequential local noncollision
argument produces the cover and the required approximation for every
positive tolerance. -/
theorem MaximalExteriorFamily.separation_from_sequence {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} (f : MaximalExteriorFamily σ st)
    (a : ∀ k : ℕ, f.Approx (1/((k:ℝ)+1)))
    (W : ℕ → PL.𝔼 n → PL.𝔼 N)
    (hW : ∀ k (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (a k).U),
      J.y ∈ f.D → J.point ∈ X.chart σ '' simplex σ.val → W k J.point = J.image)
    (hno : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
      ∀ (u v : ℕ → X) (z : X), Tendsto u atTop (𝓝 z) → Tendsto v atTop (𝓝 z) →
        (∀ i, u i ≠ v i ∧
          faceReplacement st.P σ (W (k i)) (u i) = faceReplacement st.P σ (W (k i)) (v i)) → False) :
    ∃ O : X → Set X, (∀ x, IsOpen (O x)) ∧ (∀ x, x ∈ O x) ∧
      (∀ x, (O x).InjOn st.P) ∧
      ∀ δ : ℝ, 0 < δ → ∃ a' : f.Approx δ, a'.Separates O := by
  classical
  obtain ⟨r,hr,N,hN⟩ := uniform_separation_of_no_limit_collision
    (fun k => faceReplacement st.P σ (W k)) hno
  choose V hVopen hVself hVinj using st.P_locInj
  let O (x : X) := V x ∩ ball x (r/2)
  refine ⟨O,fun x => (hVopen x).inter isOpen_ball,
    fun x => ⟨hVself x,mem_ball_self (half_pos hr)⟩,
    fun x => (hVinj x).mono inter_subset_left,?_⟩
  intro δ hδ
  have hlim : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hkN,hkδ⟩ : ∃ k : ℕ, N ≤ k ∧ 1/((k:ℝ)+1) ≤ δ :=
    ((eventually_ge_atTop N).and (hlim.eventually_le_const hδ)).exists
  refine ⟨(a k).weaken hkδ,?_⟩
  intro Z hZ i x y hx hy hface he
  have hZW (t : PL.𝔼 n) (ht : t ∈ X.chart σ '' simplex σ.val) : Z t = W k t := by
    obtain ⟨J,hJ,hpt⟩ := f.covered (a k).U (a k).short (a k).approxκ t ht
    rw [← hpt]
    exact (hZ J hJ (hpt ▸ ht)).trans (hW k J hJ (hpt ▸ ht)).symm
  have hrep (x : X) : faceReplacement st.P σ Z x = faceReplacement st.P σ (W k) x := by
    by_cases hx : x.val ∈ simplex σ.val
    · simp only [faceReplacement,hx,if_true]
      exact hZW _ (mem_image_of_mem _ hx)
    · simp [faceReplacement,hx]
  rw [hrep x,hrep y] at he
  have hd : dist x y < r := by
    have hx' := mem_ball.mp hx.2
    have hy' := mem_ball.mp hy.2
    have ht := dist_triangle x i y
    rw [dist_comm i y] at ht
    linarith
  exact hN k hkN x y hd he

end PL

module

public import JoinCompact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

open Set Metric Topology
namespace PL

section GraphProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A graph projection Id + v with a perturbation of Lipschitz constant
strictly below one has a quantitative inverse estimate. -/
theorem graph_projection_lower (v : E → E) (c : NNReal)
    (hv : LipschitzWith c v) (x y : E) :
    (1-(c:ℝ))*‖x-y‖ ≤ ‖(x+v x)-(y+v y)‖ := by
  have h := hv.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h
  have he : x-y = ((x+v x)-(y+v y))-(v x-v y) := by abel
  have ht := norm_sub_le ((x+v x)-(y+v y)) (v x-v y)
  rw [← he] at ht
  nlinarith

omit [NormedSpace ℝ E] in
/-- Projection of a small Lipschitz graph is globally bijective. The existence
part is Banach's contraction theorem, not an assumption about the graph.
This is the inverse-projection operation needed for the flat construction. -/
theorem graph_projection_bijective [CompleteSpace E] (v : E → E)
    (c : NNReal) (hc : c < 1) (hv : LipschitzWith c v) :
    Function.Bijective (fun x : E => x+v x) := by
  constructor
  · intro x y hxy
    change x+v x = y+v y at hxy
    have h := graph_projection_lower v c hv x y
    rw [hxy, sub_self, norm_zero] at h
    have hc' : (c:ℝ) < 1 := by exact_mod_cast hc
    by_contra hn
    have hp := mul_pos (sub_pos.mpr hc') (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    linarith
  · intro y
    let T : E → E := fun x => y-v x
    have hT : ContractingWith c T := by
      refine ⟨hc, LipschitzWith.of_dist_le_mul ?_⟩
      intro a b
      have h := hv.dist_le_mul a b
      change dist (y-v a) (y-v b) ≤ (c:ℝ)*dist a b
      rw [dist_eq_norm]
      have he : y-v a-(y-v b) = -(v a-v b) := by abel
      rw [he, norm_neg, ← dist_eq_norm]
      exact h
    let x := ContractingWith.fixedPoint T hT
    have hx : T x = x := hT.fixedPoint_isFixedPt
    refine ⟨x,?_⟩
    change y-v x = x at hx
    change x+v x = y
    exact (sub_eq_iff_eq_add.mp hx).symm

end GraphProjection

section CompactInjectivity

variable {X Y : Type*} [MetricSpace X] [CompactSpace X]

/-- Uniform local injection on a common cover yields a single positive
separation radius, independent of the approximant. -/
theorem common_cover_radius {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (univ : Set X) ⊆ ⋃ i, U i) :
    ∃ δ > (0:ℝ), ∀ x y : X, dist x y < δ → ∃ i, x ∈ U i ∧ y ∈ U i := by
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcover
  refine ⟨δ,hδ,?_⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := hball x (mem_univ x)
  exact ⟨i,hi (mem_ball_self hδ),hi (by simpa [dist_comm] using hxy)⟩

omit [CompactSpace X] in
/-- Injection on the members of any open cover implies local injection. -/
theorem local_injection_of_cover {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (univ : Set X) ⊆ ⋃ i, U i)
    (g : X → Y) (hg : ∀ i, (U i).InjOn g) :
    IsLocallyInjective g := by
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
  exact ⟨U i,hopen i,hi,hg i⟩

variable [MetricSpace Y]

/-- The compactness step of §12: if the construction retains injectivity on
a common open cover then all sufficiently close approximants of an embedding
are embeddings. The radius is chosen before the approximant. -/
theorem embedding_of_close_cover {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (univ : Set X) ⊆ ⋃ i, U i)
    (f : X → Y) (hf : Continuous f) (hi : Function.Injective f) :
    ∃ ε > (0:ℝ), ∀ g : X → Y, Continuous g →
      (∀ x, dist (g x) (f x) < ε) → (∀ i, (U i).InjOn g) → IsEmbedding g := by
  obtain ⟨δ,hδ,hpair⟩ := common_cover_radius U hopen hcover
  obtain ⟨ε,hε,hclose⟩ := compact_injective_perturbation f hf hi δ hδ
  refine ⟨ε,hε,?_⟩
  intro g hg hdist hinj
  have hgi : Function.Injective g := by
    apply hclose g hdist
    intro x y hxy he
    obtain ⟨i,hxi,hyi⟩ := hpair x y hxy
    exact hinj i hxi hyi he
  exact (hg.isClosedEmbedding hgi).isEmbedding

end CompactInjectivity
end PL

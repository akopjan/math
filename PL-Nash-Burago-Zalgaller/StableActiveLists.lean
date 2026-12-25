module

public import MaximalExteriorCore

@[expose] public section

noncomputable section
open Set Metric Topology Filter
open scoped ENNReal
namespace PL

/-- Uniform open property on admissible nearby graphs of a compact
reserve; no quantitative lower bound for individual strict inequalities
is needed. -/
theorem uniform_open_admissible_property
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {ι : Type*} [Fintype ι] (p : ι → E) (q : ι → F)
    (K : Set E) (hK : IsCompact K) (U : E → F) (hU : ContinuousOn U K)
    (G : Set (E × F)) (hG : IsOpen G)
    (hreg : ∀ y ∈ K, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → (y,U y) ∈ G) :
    ∃ ε > 0, ∀ y ∈ K, ∀ Y : F, ‖Y-U y‖ < ε →
      (∀ i, ‖Y-q i‖ ≤ ‖y-p i‖) → (y,Y) ∈ G := by
  let graph : Set (E × F) := (fun y => (y,U y)) '' K
  let B : Set (E × F) := (⋂ i : ι, {z | ‖z.2-q i‖ ≤ ‖z.1-p i‖}) ∩ Gᶜ
  have hgraph : IsCompact graph := hK.image_of_continuousOn (continuousOn_id.prodMk hU)
  have hB : IsClosed B := (isClosed_iInter fun i => by
    apply isClosed_le <;> fun_prop).inter hG.isClosed_compl
  have hd : Disjoint graph B := by
    rw [Set.disjoint_left]
    rintro z ⟨y,hy,rfl⟩ ⟨ha,hn⟩
    exact hn (hreg y hy (fun i => mem_iInter.mp ha i))
  obtain ⟨r,hr,hsep⟩ := exists_pos_forall_lt_edist hgraph hB hd
  refine ⟨r,by exact_mod_cast hr,?_⟩
  intro y hy Y hY ha
  by_contra h
  have hbad : (y,Y) ∈ B := ⟨mem_iInter.mpr ha,h⟩
  have hdist : (r:ℝ≥0∞) < edist (y,U y) (y,Y) :=
    hsep _ (mem_image_of_mem _ hy) _ hbad
  rw [Prod.edist_eq,edist_self,zero_max,edist_dist,dist_eq_norm,norm_sub_rev] at hdist
  exact (not_lt_of_ge (by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hY.le)) hdist

/-- Every actual contact list of a sufficiently close exterior
approximation is contained in an arbitrarily nearby old exact contact
list. Only exact old lists need be prescribed to the flat lemma. -/
theorem MaximalExteriorFamily.uniform_old_active_list {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} (f : MaximalExteriorFamily σ st) (hσ : σ.val ∉ st.S)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ y ∈ f.D, ∀ Y : PL.𝔼 N,
      ‖Y-st.extMap σ y‖ < ε →
      (∀ i : st.faceMarks σ, ‖Y-(st.marks i.val).q‖ ≤ ‖y-X.chart σ (st.marks i.val).p‖) →
      ∃ z ∈ st.extAdm σ, dist y z < ρ ∧ ∀ i : st.faceMarks σ,
        ‖Y-(st.marks i.val).q‖ = ‖y-X.chart σ (st.marks i.val).p‖ →
        contactDefect X σ (st.extMap σ) (st.marks i.val) z = 0 := by
  classical
  let ι := st.faceMarks σ
  let p : ι → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : ι → PL.𝔼 N := fun i => (st.marks i.val).q
  let F := st.extMap σ
  let G : Set (PL.𝔼 n × PL.𝔼 N) := {w | ∃ z ∈ st.extAdm σ, dist w.1 z < ρ ∧
    ∀ i : ι, contactDefect X σ F (st.marks i.val) z ≠ 0 → ‖w.2-q i‖ < ‖w.1-p i‖}
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨z,hz,hd,hgap⟩ := hw
    have hdist : ∀ᶠ v : PL.𝔼 n × PL.𝔼 N in 𝓝 w, dist v.1 z < ρ :=
      (continuous_fst.dist continuous_const).continuousAt.eventually_lt continuousAt_const hd
    have hstrict : ∀ᶠ v : PL.𝔼 n × PL.𝔼 N in 𝓝 w,
      ∀ i : ι, contactDefect X σ F (st.marks i.val) z ≠ 0 → ‖v.2-q i‖ < ‖v.1-p i‖ := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : contactDefect X σ F (st.marks i.val) z = 0
      · exact Filter.Eventually.of_forall fun _ h => (h hi).elim
      · have h1 : Continuous (fun v : PL.𝔼 n × PL.𝔼 N => ‖v.2-q i‖) := by fun_prop
        have h2 : Continuous (fun v : PL.𝔼 n × PL.𝔼 N => ‖v.1-p i‖) := by fun_prop
        exact (h1.continuousAt.eventually_lt h2.continuousAt (hgap i hi)).mono fun _ h _ => h
    filter_upwards [hdist,hstrict] with v hv hs
    exact ⟨z,hz,hv,hs⟩
  have hdom : f.D ⊆ st.extDom σ := fun y hy => (f.located y hy).choose_spec.2.2.2
  have hF : ContinuousOn F f.D := by
    exact (show LipschitzOnWith (⟨f.c,f.c_nonneg⟩ : NNReal) F f.D from
      LipschitzOnWith.of_dist_le_mul (fun a ha b hb => f.old_short a (hdom ha) b (hdom hb))).continuousOn
  have hreg : ∀ y ∈ f.D, (∀ i, ‖F y-q i‖ ≤ ‖y-p i‖) → (y,F y) ∈ G := by
    intro y hy hd
    obtain ⟨x,hx,he,_,hdy⟩ := f.located y hy
    have ha : y ∈ st.extAdm σ := by
      rw [st.extAdm_eq σ hσ]
      refine ⟨hdy,⟨x,hx,he⟩,?_⟩
      intro i hi
      have hh := hd ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      change ‖F y-(st.marks i).q‖ ≤ ‖y-X.chart σ (st.marks i).p‖ at hh
      unfold contactDefect
      rw [dist_eq_norm,dist_eq_norm]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2]
    refine ⟨y,ha,by simpa using hρ,fun i hi => lt_of_le_of_ne (hd i) ?_⟩
    intro hh
    apply hi
    change ‖F y-(st.marks i.val).q‖ = ‖y-X.chart σ (st.marks i.val).p‖ at hh
    simp [contactDefect,dist_eq_norm,hh]
  obtain ⟨ε,hε,h⟩ := uniform_open_admissible_property p q f.D f.compact F hF G hG hreg
  refine ⟨ε,hε,?_⟩
  intro y hy Y hY ha
  obtain ⟨z,hz,hd,hgap⟩ := h y hy Y hY ha
  refine ⟨z,hz,hd,fun i hi => ?_⟩
  by_contra hn
  exact (ne_of_lt (hgap i hn)) hi

end PL

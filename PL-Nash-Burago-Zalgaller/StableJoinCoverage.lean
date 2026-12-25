module

public import SmoothGlobal
public import JoinLimit
public import SmoothShortApprox

@[expose] public section

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal
namespace PL

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

/-- A contact configuration has a regular neighborhood if all possible
active marks belong to one allowed list, its affine span excludes the
exterior point, and that point lies in the interior of the compact
exterior reserve. The inequalities for other marks are strict. -/
def JoinRegular (p : ι → E) (q : ι → F) (O : Set E)
    (ok : Finset ι → Prop) (z : E × F) : Prop :=
  z.1 ∈ O ∧ ∃ I : Finset ι, ok I ∧
    (∀ i, i ∉ I → ‖z.2-q i‖ < ‖z.1-p i‖) ∧
    ∃ (ell : E →L[ℝ] ℝ) (a : ℝ), (∀ i ∈ I, ell (p i) = a) ∧ ell z.1 ≠ a

theorem isOpen_joinRegular (p : ι → E) (q : ι → F) (O : Set E) (hO : IsOpen O)
    (ok : Finset ι → Prop) : IsOpen {z | JoinRegular p q O ok z} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz,I,hI,hgap,ell,a,he,ha⟩
  have hK : ∀ᶠ w : E × F in 𝓝 z, w.1 ∈ O :=
    continuous_fst.continuousAt (hO.mem_nhds hz)
  have hg : ∀ᶠ w : E × F in 𝓝 z, ∀ i, i ∉ I → ‖w.2-q i‖ < ‖w.1-p i‖ := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ I
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · have h1 : Continuous (fun w : E × F => ‖w.2-q i‖) := by fun_prop
      have h2 : Continuous (fun w : E × F => ‖w.1-p i‖) := by fun_prop
      exact (h1.continuousAt.eventually_lt h2.continuousAt (hgap i hi)).mono fun _ h _ => h
  have hn : ∀ᶠ w : E × F in 𝓝 z, ell w.1 ≠ a := by
    have ho : IsOpen {w : E × F | ell w.1 ≠ a} :=
      (isClosed_eq (ell.continuous.comp continuous_fst) continuous_const).isOpen_compl
    exact ho.mem_nhds ha
  filter_upwards [hK,hg,hn] with w hw hg hn
  exact ⟨hw,I,hI,hg,ell,a,he,hn⟩

/-- The graph of a continuous function on a compact reserve has a
uniform distance from all admissible but nonregular configurations. -/
theorem uniform_admissible_regular (p : ι → E) (q : ι → F)
    (K : Set E) (hK : IsCompact K) (U : E → F) (hU : ContinuousOn U K)
    (O : Set E) (hO : IsOpen O) (ok : Finset ι → Prop)
    (hreg : ∀ y ∈ K, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → JoinRegular p q O ok (y,U y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ∀ Y : F, ‖Y-U y‖ < ε →
      (∀ i, ‖Y-q i‖ ≤ ‖y-p i‖) → JoinRegular p q O ok (y,Y) := by
  let G : Set (E × F) := (fun y => (y,U y)) '' K
  let B : Set (E × F) := (⋂ i : ι, {z | ‖z.2-q i‖ ≤ ‖z.1-p i‖}) ∩
    {z | JoinRegular p q O ok z}ᶜ
  have hG : IsCompact G := hK.image_of_continuousOn (continuousOn_id.prodMk hU)
  have hB : IsClosed B := (isClosed_iInter fun i => by
    apply isClosed_le <;> fun_prop).inter (isOpen_joinRegular p q O hO ok).isClosed_compl
  have hd : Disjoint G B := by
    rw [Set.disjoint_left]
    rintro z ⟨y,hy,rfl⟩ ⟨ha,hn⟩
    exact hn (hreg y hy (fun i => mem_iInter.mp ha i))
  obtain ⟨r,hr,hsep⟩ := exists_pos_forall_lt_edist hG hB hd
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

/-- Coverage by simultaneous marked joins is stable under smoothing and
then passing back to an arbitrary nonexpansive exterior formula.
The allowed lists are rigid and their convex combinations avoid the
unprocessed stratum. Unlike the PL contact-inverse proof, this result
imposes no slope condition on any piece of the final exterior map. -/
theorem join_coverage_without_contact_inverse
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ι → E) (q : ι → F)
    (U : E → F) (hU : LipschitzWith 1 U)
    (K : Set E) (hK : IsCompact K)
    (S : Set E) (hS : IsPreconnected S)
    (O : Set E) (hO : IsOpen O)
    (hreturn : ∀ (V : E → F) (J : MarkedJoin p q V),
      J.y ∈ O → J.point ∈ S → 0 < J.weight none → J.y ∈ K)
    (ok : Finset ι → Prop)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hrigid : ∀ I, ok I → ∀ i ∈ I, ∀ j ∈ I, ‖p i-p j‖ = ‖q i-q j‖)
    (havoid : ∀ I, ok I → ∀ w : ι → ℝ,
      (∀ i, 0 ≤ w i) → (∑ i,w i)=1 → (∀ i, i ∉ I → w i=0) →
      (∑ i,w i • p i) ∉ S)
    (hreg : ∀ y ∈ K, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → JoinRegular p q O ok (y,U y))
    (b : E) (hbK : b ∈ K) (hbS : b ∈ S)
    (β : ℝ) (hβ : 0 < β)
    (hbase : ∀ B : F, ‖B-U b‖ < β → ∀ i, ‖B-q i‖ ≤ ‖b-p i‖) :
    ∀ x ∈ closure S, ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x := by
  classical
  obtain ⟨δ,hδ,hrun⟩ := uniform_admissible_regular p q K hK U hU.continuous.continuousOn O hO ok hreg
  intro x hx
  apply markedJoin_limit_of_approximate_coverage p q U K hK hU.continuous.continuousOn x
  intro ε hε
  obtain ⟨V,c,hc,hV,hVlip,herr⟩ := smooth_strict_short_approximation μ U hU K hK
    (min ε (min δ β)) (lt_min hε (lt_min hδ hβ))
  have hδV (y : E) (hy : y ∈ K) : ‖V y-U y‖ < δ :=
    (herr y hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hβV : ‖V b-U b‖ < β :=
    (herr b hbK).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let J₀ : MarkedJoin p q V :=
    { y := b
      weight := fun i => i.elim 1 (fun _ => 0)
      nonneg := fun i => by cases i <;> norm_num
      total := by rw [Fintype.sum_option]; simp
      admissible := hbase (V b) hβV
      contact := fun i hi => (lt_irrefl _ hi).elim
      rigid := fun i j hi _ => (lt_irrefl _ hi).elim }
  have hJ₀ : J₀.point = b := by simp [J₀,MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]
  have hVshort : LipschitzOnWith 1 V K := (hVlip.weaken hc.le).lipschitzOnWith
  obtain ⟨_,_,hcov,_⟩ := lemma3_relative_extension hmarks K hK hVshort S hS
    ⟨J₀,hbK,hJ₀.symm ▸ hbS⟩ (by
      intro J hJy hJx
      obtain ⟨hKint,I,hI,hgap,ell,a,he,ha⟩ := hrun J.y hJy (V J.y) (hδV J.y hJy) J.admissible
      have hin (i : ι) (h : ‖V J.y-q i‖ = ‖J.y-p i‖) : i ∈ I := by
        by_contra hn; exact (hgap i hn).ne h
      have hzero (i : ι) (hi : i ∉ I) : J.weight (some i) = 0 := by
        by_contra hn
        exact hi (hin i (J.contact i (lt_of_le_of_ne (J.nonneg _) (Ne.symm hn))))
      have hρ : 0 < J.weight none := by
        by_contra hn
        have hz : J.weight none = 0 := le_antisymm (le_of_not_gt hn) (J.nonneg _)
        have hsum := J.total
        rw [Fintype.sum_option,hz,zero_add] at hsum
        have hno := havoid I hI (fun i => J.weight (some i)) (fun i => J.nonneg _) hsum hzero
        rw [← J.projection_eq] at hJx
        dsimp [joinProjection] at hJx
        rw [hz,zero_smul,zero_add] at hJx
        exact hno hJx
      have hderiv : HasStrictFDerivAt V (fderiv ℝ V J.y) J.y :=
        hV.contDiffAt.hasStrictFDerivAt_fderiv (by norm_num)
      have hnorm : ‖fderiv ℝ V J.y‖ < 1 := by
        apply lt_of_le_of_lt _ (by exact_mod_cast hc)
        apply norm_fderiv_le_of_lip' ℝ c.coe_nonneg
        exact Eventually.of_forall fun z => by simpa [dist_eq_norm] using hVlip.dist_le_mul z J.y
      let l : E →ₗ[ℝ] ℝ := (a-ell J.y)⁻¹ • ell.toLinearMap
      have hl (i : ι) (hi : ‖V J.y-q i‖ = ‖J.y-p i‖) : l (p i-J.y) = 1 := by
        change (a-ell J.y)⁻¹ * ell (p i-J.y) = 1
        rw [map_sub,he i (hin i hi),inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm ha))]
      obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hO J.y hKint
      obtain ⟨d,hd,hex⟩ := J.smooth_local_exists_rigid hρ _ hderiv hnorm
        (fun i j hi hj => hrigid I hI i (hin i hi) j (hin j hj)) l hl
        (ball J.y R) R hR (fun y hy _ => hy)
      refine ⟨ball J.point d,isOpen_ball,mem_ball_self hd,?_⟩
      intro z hz
      obtain ⟨L,hLy,hLρ,hLz⟩ := hex z hz.2
      exact ⟨L,hreturn V L (hball hLy) (hLz.symm ▸ hz.1) hLρ,hLz⟩)
  obtain ⟨J,hJy,hJx⟩ := hcov x hx
  exact ⟨V,J,hJy,hJx,(herr J.y hJy).trans_le (min_le_left _ _)⟩

/-- Positive exterior mass cannot leave the affine span containing all
marks and the joined point. This permits relative-dimensional faces in
the ambient version of the local continuation theorem. -/
theorem MarkedJoin.exterior_mem_affineSubspace
    {p : ι → E} {q : ι → F} {U : E → F} (J : MarkedJoin p q U)
    (L : AffineSubspace ℝ E) (hx : J.point ∈ L) (hp : ∀ i, p i ∈ L)
    (hρ : 0 < J.weight none) : J.y ∈ L := by
  have hsum := J.total
  rw [Fintype.sum_option] at hsum
  have hsum' : ∑ i, J.weight (some i) = 1-J.weight none := by linarith
  have hdir : ∑ i, J.weight (some i) • (p i-J.point) ∈ L.direction :=
    L.direction.sum_mem (fun i _ => L.direction.smul_mem _ (L.vsub_mem_direction (hp i) hx))
  have he : J.weight none • (J.y-J.point) =
      -(∑ i, J.weight (some i) • (p i-J.point)) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum',sub_smul,one_smul]
    have hJ : J.weight none • J.y + ∑ i, J.weight (some i) • p i = J.point :=
      J.projection_eq
    rw [show (∑ i,J.weight (some i) • p i) = J.point-J.weight none • J.y from by
      rw [← hJ,add_sub_cancel_left]]
    abel
  have hd : J.weight none • (J.y-J.point) ∈ L.direction := by rw [he]; exact L.direction.neg_mem hdir
  have hd' := L.direction.smul_mem (J.weight none)⁻¹ hd
  rw [smul_smul,inv_mul_cancel₀ hρ.ne',one_smul] at hd'
  have hh := L.vadd_mem_of_mem_direction hd' hx
  simpa using hh

end PL

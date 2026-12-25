module

public import ExteriorSequence
public import ExteriorReplacement
public import FaceCoverageNoInverse
public import FaceNormalization

@[expose] public section

/-! Coverage of an unprocessed face by joins of a nearby exterior map, when
the face may have unprocessed boundary faces. The admissible set then touches
the relative boundary, and the exterior points are first allowed to leave the
face in its affine span. Barycentric coordinates show afterwards that they do
not. -/

noncomputable section
open Set Metric Topology MeasureTheory Geometry Filter
open scoped BigOperators
namespace PL

/-- Barycentric coordinates of an affinely independent family, extended to the
whole space. -/
theorem affine_coords {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (p : ι → E) (h : AffineIndependent ℝ p) :
    ∃ c : ι → (E →ᵃ[ℝ] ℝ), (∀ w : ι → ℝ, ∑ i,w i = 1 → ∀ i, c i (∑ j,w j • p j) = w i) ∧
      ∀ y ∈ affineSpan ℝ (range p), ∑ i,c i y = 1 ∧ ∑ i,c i y • p i = y := by
  classical
  let q : ι → E × ℝ := fun i => (p i,1)
  have hq : LinearIndependent ℝ q := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∑ i,g i • p i = 0 := by
      have := congrArg Prod.fst hg
      simpa [q,Prod.fst_sum] using this
    have h2 : ∑ i,g i = 0 := by
      have := congrArg Prod.snd hg
      simpa [q,Prod.snd_sum] using this
    have := (affineIndependent_iff.mp h) Finset.univ g h2 h1
    exact fun i => this i (Finset.mem_univ i)
  let b := Module.Basis.span hq
  choose f hf using fun i => LinearMap.exists_extend (b.coord i)
  have hfq (i j) : f i (q j) = if i = j then 1 else 0 := by
    have h1 := LinearMap.congr_fun (hf i) (b j)
    have h2 : ((b j : Submodule.span ℝ (range q)) : E × ℝ) = q j := by
      simp only [b,Module.Basis.span_apply]
    rw [LinearMap.comp_apply,Submodule.subtype_apply,h2] at h1
    rw [h1,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  let l : E →ᵃ[ℝ] E × ℝ := (AffineMap.id ℝ E).prod (AffineMap.const ℝ E 1)
  have hl (y) : l y = (y,1) := rfl
  let c : ι → (E →ᵃ[ℝ] ℝ) := fun i => (f i).toAffineMap.comp l
  have hc (w : ι → ℝ) (hw : ∑ i,w i = 1) (i) : c i (∑ j,w j • p j) = w i := by
    change f i (l _) = _
    have h1 : l (∑ j,w j • p j) = ∑ j,w j • q j := by
      rw [hl]
      ext
      · simp [q,Prod.fst_sum]
      · simp [q,Prod.snd_sum,hw]
    rw [h1,map_sum]
    simp only [map_smul,hfq,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
      if_true]
  refine ⟨c,hc,fun y hy => ?_⟩
  obtain ⟨w,hw,rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hy
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [hc w hw]
  exact ⟨hw,trivial⟩

section Coverage
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

/-- An open condition at the points of a compact graph holds uniformly near
this graph. -/
theorem uniform_near_graph (E₀ D : Set E) (hE : IsCompact E₀) (hD : IsOpen D) (hED : E₀ ⊆ D)
    (f : E → F) (hf : ContinuousOn f D) (Q : E × F → Prop)
    (h : ∀ x ∈ E₀, ∀ᶠ z in 𝓝 (x,f x), Q z) :
    ∃ δ > 0, ∀ y ∈ cthickening δ E₀, ∀ Y : F, ‖Y-f y‖ < δ → Q (y,Y) := by
  by_contra hn
  push_neg at hn
  choose y hy Y hY hbad using fun j : ℕ => hn (1/((j:ℝ)+1)) (by positivity)
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hE' : E₀.Nonempty := by
    by_contra hne
    have := hy 0
    rw [not_nonempty_iff_eq_empty.mp hne,cthickening_empty] at this
    exact this
  have hx (j : ℕ) : ∃ x ∈ E₀, dist (y j) x ≤ 1/((j:ℝ)+1) := by
    have h1 := hy j
    rw [hE.cthickening_eq_biUnion_closedBall (by positivity)] at h1
    obtain ⟨x,hx,h2⟩ := mem_iUnion₂.mp h1
    exact ⟨x,hx,h2⟩
  choose x hx hxy using hx
  obtain ⟨x₀,hx₀,φ,hφ,hφl⟩ := hE.tendsto_subseq hx
  have hφ' := hφ.tendsto_atTop
  have hyl : Tendsto (y ∘ φ) atTop (𝓝 x₀) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun j => dist_triangle _ (x (φ j)) _) ?_)
    have h1 : Tendsto (fun j => dist (y (φ j)) (x (φ j))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun j => hxy _) (hlim.comp hφ')
    have := h1.add (tendsto_iff_dist_tendsto_zero.mp hφl)
    rwa [add_zero] at this
  have hfl : Tendsto (fun j => f (y (φ j))) atTop (𝓝 (f x₀)) :=
    (hf.continuousAt (hD.mem_nhds (hED hx₀))).tendsto.comp hyl
  have hYl : Tendsto (Y ∘ φ) atTop (𝓝 (f x₀)) := by
    have h1 : Tendsto (fun j => Y (φ j)-f (y (φ j))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => (hY _).le) (hlim.comp hφ')
    have := h1.add hfl
    rw [zero_add] at this
    exact this.congr fun j => sub_add_cancel _ _
  obtain ⟨j,hj⟩ := ((hyl.prodMk_nhds hYl).eventually (h x₀ hx₀)).exists
  exact hbad (φ j) hj

/-- Coverage by joins, with the regularity of the contact configuration
required only at joins over the stratum `S`. -/
theorem join_coverage_of_regular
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
    (δ : ℝ) (hδ : 0 < δ)
    (hrun : ∀ V : E → F, (∀ y ∈ K, ‖V y-U y‖ < δ) → ∀ J : MarkedJoin p q V, J.y ∈ K →
      J.point ∈ S → JoinRegular p q O ok (J.y,V J.y))
    (b : E) (hbK : b ∈ K) (hbS : b ∈ S)
    (β : ℝ) (hβ : 0 < β)
    (hbase : ∀ B : F, ‖B-U b‖ < β → ∀ i, ‖B-q i‖ ≤ ‖b-p i‖) :
    ∀ x ∈ closure S, ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x := by
  classical
  intro x hx
  apply markedJoin_limit_of_approximate_coverage p q U K hK hU.continuous.continuousOn x
  intro ε hε
  obtain ⟨V,c,hc,hV,hVlip,herr⟩ := smooth_strict_short_approximation μ U hU K hK
    (min ε (min δ β)) (lt_min hε (lt_min hδ hβ))
  have hδV (y : E) (hy : y ∈ K) : ‖V y-U y‖ < δ :=
    (herr y hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hβV : ‖V b-U b‖ < β :=
    (herr b hbK).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let J₀ : MarkedJoin p q V := MarkedJoin.single p q V b (hbase (V b) hβV)
  have hJ₀ : J₀.point = b := MarkedJoin.single_point b _
  have hVshort : LipschitzOnWith 1 V K := (hVlip.weaken hc.le).lipschitzOnWith
  obtain ⟨_,_,hcov,_⟩ := lemma3_relative_extension hmarks K hK hVshort S hS
    ⟨J₀,hbK,hJ₀.symm ▸ hbS⟩ (by
      intro J hJy hJx
      obtain ⟨hKint,I,hI,hgap,ell,a,he,ha⟩ := hrun V hδV J hJy hJx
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

end Coverage

variable {n N : ℕ} {X : Polyhedron n}

/-- The contact lists allowed over an unprocessed face: rigid ones whose hull
misses the unprocessed part of the face. -/
def SkeletonState.okList (st : SkeletonState X N) (σ : X.K.faces)
    (I : Finset (st.faceMarks σ)) : Prop :=
  (∀ i ∈ I, ∀ j ∈ I, ‖X.chart σ (st.marks i.val).p-X.chart σ (st.marks j.val).p‖ =
      ‖(st.marks i.val).q-(st.marks j.val).q‖) ∧
    ∀ w : st.faceMarks σ → ℝ, (∀ i, 0 ≤ w i) → ∑ i,w i = 1 → (∀ i, i ∉ I → w i = 0) →
      ∑ i,w i • X.chart σ (st.marks i.val).p ∉
        X.chart σ '' {x ∈ simplex σ.val | ∀ ω ∈ st.S, x ∉ simplex ω}

/-- The contact configuration at an old admissible point is regular. -/
theorem SkeletonState.regular_at_adm (st : SkeletonState X N) (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (O : Set (PL.𝔼 n)) (y : PL.𝔼 n) (hyO : y ∈ O) (ha : y ∈ st.extAdm σ) :
    JoinRegular (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) O (st.okList σ) (y,st.extMap σ y) := by
  classical
  let ι := st.faceMarks σ
  let p : ι → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : ι → PL.𝔼 N := fun i => (st.marks i.val).q
  let F := st.extMap σ
  have ha' := ha
  rw [st.extAdm_eq σ hσ] at ha'
  have hd (i : ι) : ‖F y-q i‖ ≤ ‖y-p i‖ :=
    contactDefect_nonpos_iff.mp (ha'.2.2 i.val (st.faceMarks_mem σ i))
  let I : Finset ι := Finset.univ.filter (fun i => ‖F y-q i‖ = ‖y-p i‖)
  have hi (i : ι) : i ∈ I ↔ ‖F y-q i‖ = ‖y-p i‖ := by simp [I]
  have hc (i : ι) (h : i ∈ I) : contactDefect X σ F (st.marks i.val) y = 0 :=
    contactDefect_zero_iff.mpr ((hi i).mp h)
  let I' := Finset.univ.filter (fun i : Fin st.numMarks =>
    (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ F (st.marks i) y = 0)
  have hI' (i : ι) (h : i ∈ I) : i.val ∈ I' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,st.faceMarks_mem σ i,hc i h⟩
  have hok : st.okList σ I := by
    by_cases hne : I.Nonempty
    · obtain ⟨i,hi⟩ := hne
      obtain ⟨ω,hω,hωσ,hpos,hpair⟩ := st.active_in_processed_face σ hσ y ha ⟨i.val,hI' i hi⟩
      refine ⟨fun i hi j hj => ?_,?_⟩
      · simpa [p,q,dist_eq_norm] using (hpair i.val (hI' i hi) j.val (hI' j hj)).symm
      · intro w hw hs hz hmem
        let z := ∑ i, w i • (st.marks i.val).p
        have hzσ : z ∈ simplex σ.val := (convex_convexHull ℝ _).sum_mem
          (fun i _ => hw i) hs (fun i _ => st.faceMarks_mem σ i)
        obtain ⟨v,hv⟩ := X.K.nonempty_of_mem_faces (st.S_sub ω hω)
        let P' : ι → PL.𝔼 X.m := fun i => if i ∈ I then (st.marks i.val).p else v
        have hpω (i : ι) : P' i ∈ simplex ω := by
          by_cases hi : i ∈ I
          · simpa [P',hi] using hpos i.val (hI' i hi)
          · simpa [P',hi,simplex] using (subset_convexHull ℝ _ (show v ∈ (ω : Set (PL.𝔼 X.m)) from hv))
        have hsum : ∑ i, w i • P' i = z := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ I
          · simp [P',hi]
          · simp [hz i hi]
        have hzω : z ∈ simplex ω := hsum ▸
          (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs (fun i _ => hpω i)
        have he := Finset.map_affineCombination (s := Finset.univ)
          (fun i : ι => (st.marks i.val).p) w hs (X.chart σ)
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,
          Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
        have hchart : X.chart σ z = ∑ i,w i • p i := he
        obtain ⟨x,hx,hxval⟩ := hmem
        have hsame := X.faithful σ hx.1 hzσ (hxval.trans hchart.symm)
        exact hx.2 ω hω (hsame.symm ▸ hzω)
    · refine ⟨fun i hi => (hne ⟨i,hi⟩).elim,?_⟩
      intro w hw hs hz
      have hsum : ∑ i,w i = 0 := Finset.sum_eq_zero (fun i _ => hz i (fun hi => hne ⟨i,hi⟩))
      linarith
  obtain ⟨ell,hell⟩ := st.active_mass_functional σ hσ y ha
  let l := ell.toContinuousLinearMap
  refine ⟨hyO,I,hok,fun i hn => lt_of_le_of_ne (hd i) (fun h => hn ((hi i).mpr h)),l,l y+1,?_,?_⟩
  · intro i hi
    have h := hell i.val (st.faceMarks_mem σ i) (hc i hi)
    change l (p i-y) = 1 at h
    rw [map_sub] at h
    linarith
  · change l y ≠ l y+1
    linarith

set_option maxHeartbeats 1000000 in
/-- Near an old admissible point `x₀`, an exterior point in the affine span of
the face which represents a point of the face together with contact marks lies
in the face. -/
theorem SkeletonState.exterior_in_face (st : SkeletonState X N) (σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (x₀ : PL.𝔼 n) (hx₀ : x₀ ∈ st.extAdm σ) :
    ∀ᶠ z : PL.𝔼 n × PL.𝔼 N in 𝓝 (x₀,st.extMap σ x₀),
      z.1 ∈ affineSpan ℝ (X.chart σ '' simplex σ.val) →
      ∀ (r : ℝ) (w : st.faceMarks σ → ℝ), 0 < r → (∀ i, 0 ≤ w i) → r+∑ i,w i = 1 →
        (∀ i, 0 < w i → ‖z.2-(st.marks i.val).q‖ = ‖z.1-X.chart σ (st.marks i.val).p‖) →
        r • z.1+∑ i,w i • X.chart σ (st.marks i.val).p ∈ X.chart σ '' simplex σ.val →
        z.1 ∈ X.chart σ '' simplex σ.val := by
  classical
  have hx₀' := hx₀
  rw [st.extAdm_eq σ hσ] at hx₀'
  obtain ⟨x,hx,hxe⟩ := hx₀'.2.1
  let v : σ.val → PL.𝔼 n := fun i => X.chart σ i.val
  have hvi : AffineIndependent ℝ v := X.chart_vertices_independent σ
  obtain ⟨c,hc,hcs⟩ := affine_coords v hvi
  have hspan : affineSpan ℝ (X.chart σ '' simplex σ.val) = affineSpan ℝ (range v) := by
    have h1 : range v = X.chart σ '' (σ.val : Set (PL.𝔼 X.m)) := by
      ext y; constructor
      · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    rw [h1,← AffineSubspace.map_span,← AffineSubspace.map_span,simplex,affineSpan_convexHull]
  -- coordinates of a point of a simplex
  have hcoord (ρ : Finset (PL.𝔼 X.m)) (hρ : ρ ⊆ σ.val) (y) (hy : y ∈ simplex ρ) :
      (∀ i, 0 ≤ c i (X.chart σ y)) ∧ ∀ i : σ.val, i.val ∉ ρ → c i (X.chart σ y) = 0 := by
    obtain ⟨w,hw,hws,hwy⟩ := Finset.mem_convexHull'.mp hy
    let w' : σ.val → ℝ := fun i => if i.val ∈ ρ then w i.val else 0
    have hs (G' : Type) [AddCommGroup G'] [Module ℝ G'] (g : PL.𝔼 X.m → G') :
        ∑ i : σ.val,w' i • g i.val = ∑ i ∈ ρ,w i • g i := by
      rw [Finset.sum_coe_sort σ.val (fun i => (if i ∈ ρ then w i else 0) • g i)]
      rw [← Finset.sum_subset hρ (fun i _ hi => by rw [if_neg hi,zero_smul])]
      exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
    have h1 : ∑ i,w' i = 1 := by
      have := hs ℝ (fun _ => 1)
      simp only [smul_eq_mul,mul_one] at this
      rw [this]; exact hws
    have h2 : X.chart σ y = ∑ i,w' i • v i := by
      have h3 : y = ∑ i : σ.val,w' i • i.val := by rw [hs _ (fun i => i)]; exact hwy.symm
      rw [h3]
      have h := Finset.map_affineCombination (s := Finset.univ) (fun i : σ.val => i.val) w' h1
        (X.chart σ)
      rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
        Finset.affineCombination_eq_linear_combination _ _ _ h1] at h
      exact h
    rw [h2]
    refine ⟨fun i => ?_,fun i hi => ?_⟩
    · rw [hc w' h1]
      dsimp only [w']
      split_ifs with h
      · exact hw _ h
      · exact le_rfl
    · rw [hc w' h1]; exact if_neg hi
  -- the carrier of `x₀`
  let ρ : Finset (PL.𝔼 X.m) := σ.val.filter fun i => ∃ h : i ∈ σ.val, 0 < c ⟨i,h⟩ x₀
  have hρσ : ρ ⊆ σ.val := Finset.filter_subset _ _
  have hρpos (i : σ.val) (hi : i.val ∈ ρ) : 0 < c i x₀ := by
    obtain ⟨_,_,h⟩ := Finset.mem_filter.mp hi; exact h
  have hρz (i : σ.val) (hi : i.val ∉ ρ) : c i x₀ = 0 := by
    refine le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨i.property,i.property,h⟩)) ?_
    rw [← hxe]; exact (hcoord σ.val le_rfl x hx).1 i
  have hx₀s : x₀ ∈ affineSpan ℝ (range v) := by
    rw [← hspan]; exact subset_affineSpan ℝ _ hx₀'.2.1
  obtain ⟨hs1,hs2⟩ := hcs x₀ hx₀s
  have hxρ : x ∈ simplex ρ := by
    have h1 : ∑ i ∈ ρ.attach,c ⟨i.val,hρσ i.property⟩ x₀ = 1 := by
      rw [← hs1]
      refine Finset.sum_of_injOn (fun i : ρ => (⟨i.val,hρσ i.property⟩ : σ.val)) ?_ ?_ ?_ ?_
      · intro a _ b _ h; exact Subtype.ext (congrArg (fun z : σ.val => z.val) h)
      · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro i _ hi
        refine hρz i fun h => hi ⟨⟨i.val,h⟩,Finset.mem_coe.mpr (Finset.mem_attach _ _),rfl⟩
      · intro _ _; rfl
    have h2 : ∑ i ∈ ρ.attach,c ⟨i.val,hρσ i.property⟩ x₀ • i.val ∈ simplex ρ :=
      (convex_convexHull ℝ _).sum_mem (fun i _ => (hρpos ⟨i.val,_⟩ i.property).le) h1
        (fun i _ => subset_convexHull ℝ _ i.property)
    have h3 := X.faithful σ (simplex_mono hρσ h2) hx (by
      rw [hxe]
      have h := Finset.map_affineCombination (s := ρ.attach) (fun i : ρ => i.val)
        (fun i => c ⟨i.val,hρσ i.property⟩ x₀) h1 (X.chart σ)
      rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
        Finset.affineCombination_eq_linear_combination _ _ _ h1] at h
      refine h.trans (Eq.trans ?_ hs2)
      refine Finset.sum_of_injOn (fun i : ρ => (⟨i.val,hρσ i.property⟩ : σ.val)) ?_ ?_ ?_ ?_
      · intro a _ b _ h; exact Subtype.ext (congrArg (fun z : σ.val => z.val) h)
      · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro i _ hi
        rw [hρz i fun h => hi ⟨⟨i.val,h⟩,Finset.mem_coe.mpr (Finset.mem_attach _ _),rfl⟩,zero_smul]
      · intro _ _; rfl)
    exact h3 ▸ h2
  have hρf : ρ ∈ X.K.faces := X.K.down_closed σ.property hρσ
    (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hxρ⟩))
  have hmark (i : st.faceMarks σ)
      (h : ‖st.extMap σ x₀-(st.marks i.val).q‖ = ‖x₀-X.chart σ (st.marks i.val).p‖) :
      (st.marks i.val).p ∈ simplex ρ := by
    by_contra hn
    have := st.active_in_min_face σ ⟨ρ,hρf⟩ hσ hρσ x hxρ (hxe.symm ▸ hx₀) i.val
      (st.faceMarks_mem σ i) hn
    rw [hxe] at this
    exact (contactDefect_neg_iff.mp this).ne h
  have hgap : ∀ᶠ z : PL.𝔼 n × PL.𝔼 N in 𝓝 (x₀,st.extMap σ x₀), ∀ i : st.faceMarks σ,
      ‖z.2-(st.marks i.val).q‖ = ‖z.1-X.chart σ (st.marks i.val).p‖ →
        (st.marks i.val).p ∈ simplex ρ := by
    apply eventually_all.mpr
    intro i
    by_cases h : ‖st.extMap σ x₀-(st.marks i.val).q‖ = ‖x₀-X.chart σ (st.marks i.val).p‖
    · exact Eventually.of_forall fun _ _ => hmark i h
    · have h1 : Continuous fun z : PL.𝔼 n × PL.𝔼 N =>
          ‖z.2-(st.marks i.val).q‖-‖z.1-X.chart σ (st.marks i.val).p‖ := by fun_prop
      have h2 := h1.continuousAt.eventually_ne (x := (x₀,st.extMap σ x₀)) (sub_ne_zero.mpr h)
      filter_upwards [h2] with z hz he
      exact (hz (sub_eq_zero.mpr he)).elim
  have hpos : ∀ᶠ z : PL.𝔼 n × PL.𝔼 N in 𝓝 (x₀,st.extMap σ x₀), ∀ i : σ.val, i.val ∈ ρ →
      0 < c i z.1 := by
    apply eventually_all.mpr
    intro i
    by_cases h : i.val ∈ ρ
    · have h1 : Continuous fun z : PL.𝔼 n × PL.𝔼 N => c i z.1 :=
        (c i).continuous_of_finiteDimensional.comp continuous_fst
      filter_upwards [(h1.tendsto (x₀,st.extMap σ x₀)).eventually_const_lt (hρpos i h)]
        with z hz _ using hz
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  filter_upwards [hgap,hpos] with z h1 h2 hzs r w hr hw hrw hcon hmem
  rw [hspan] at hzs
  obtain ⟨h3,h4⟩ := hcs z.1 hzs
  have hnn (i : σ.val) : 0 ≤ c i z.1 := by
    by_cases hi : i.val ∈ ρ
    · exact (h2 i hi).le
    obtain ⟨u,hu,hue⟩ := hmem
    have h5 := (hcoord σ.val le_rfl u hu).1 i
    rw [hue] at h5
    let p' : Option (st.faceMarks σ) → PL.𝔼 n :=
      fun j => j.elim z.1 (fun j => X.chart σ (st.marks j.val).p)
    let w' : Option (st.faceMarks σ) → ℝ := fun j => j.elim r w
    have hw' : ∑ j,w' j = 1 := by rw [Fintype.sum_option]; exact hrw
    have h6 := Finset.map_affineCombination (s := Finset.univ) p' w' hw' (c i)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw',
      Finset.affineCombination_eq_linear_combination _ _ _ hw'] at h6
    simp only [Fintype.sum_option,Function.comp_apply] at h6
    have h7 : c i (r • z.1+∑ j,w j • X.chart σ (st.marks j.val).p) =
        r*c i z.1+∑ j,w j*c i (X.chart σ (st.marks j.val).p) := h6
    have h8 : ∑ j,w j*c i (X.chart σ (st.marks j.val).p) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases (hw j).eq_or_lt with h0 | hp
      · rw [← h0,zero_mul]
      · rw [(hcoord ρ hρσ _ (h1 j (hcon j hp))).2 i hi,mul_zero]
    rw [h7,h8,add_zero] at h5
    exact nonneg_of_mul_nonneg_right h5 hr
  refine ⟨∑ i : σ.val,c i z.1 • i.val,(convex_convexHull ℝ _).sum_mem (fun i _ => hnn i) h3
    (fun i _ => subset_convexHull ℝ _ i.property),?_⟩
  have h := Finset.map_affineCombination (s := Finset.univ) (fun i : σ.val => i.val)
    (fun i => c i z.1) h3 (X.chart σ)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h3,
    Finset.affineCombination_eq_linear_combination _ _ _ h3] at h
  exact h.trans h4

end PL

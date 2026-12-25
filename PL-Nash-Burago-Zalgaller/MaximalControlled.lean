module

public import FlatContactSequence
public import ExteriorReserveInside
public import FaceStepBase

@[expose] public section

/-! Transport of the flat approximations from intrinsic coordinates of a
maximal face to its chart. -/

noncomputable section
open Matrix Set Filter Topology Metric Geometry
open scoped RealInnerProductSpace
namespace PL

/-- Isometric linear coordinates on a subspace, with their retraction. -/
theorem exists_subspace_coordinates {n : ℕ} (V : Submodule ℝ (PL.𝔼 n)) :
    ∃ (E : PL.𝔼 (Module.finrank ℝ V) →ₗᵢ[ℝ] PL.𝔼 n)
      (R : PL.𝔼 n →L[ℝ] PL.𝔼 (Module.finrank ℝ V)),
      (∀ x, E x ∈ V) ∧ (∀ x, R (E x) = x) ∧ (∀ v ∈ V, E (R v) = v) ∧
      (∀ v, ‖R v‖ ≤ ‖v‖) := by
  let b := (stdOrthonormalBasis ℝ V).repr
  let E : PL.𝔼 (Module.finrank ℝ V) →ₗᵢ[ℝ] PL.𝔼 n := V.subtypeₗᵢ.comp b.symm.toLinearIsometry
  let R : PL.𝔼 n →L[ℝ] PL.𝔼 (Module.finrank ℝ V) :=
    (b.toContinuousLinearEquiv : V →L[ℝ] _).comp V.orthogonalProjectionOnto
  have hE (x) : E x = (b.symm x : PL.𝔼 n) := rfl
  have hR (v) : R v = b (V.orthogonalProjectionOnto v) := rfl
  refine ⟨E,R,fun x => (b.symm x).property,fun x => ?_,fun v hv => ?_,fun v => ?_⟩
  · rw [hE,hR,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,b.apply_symm_apply]
  · rw [hE,hR,b.symm_apply_apply]
    exact Submodule.starProjection_eq_self_iff.mpr hv
  · rw [hR,b.norm_map]
    exact V.norm_orthogonalProjectionOnto_apply_le v

/-- An equality of the contact defect with zero is an equality of the
two distances. -/
theorem contactDefect_eq_zero_iff {n N : ℕ} (X : Polyhedron n) (σ : X.K.faces)
    (F : PL.𝔼 n → PL.𝔼 N) (mk : SkeletonMark X N) (y : PL.𝔼 n) :
    contactDefect X σ F mk y = 0 ↔ ‖F y-mk.q‖ = ‖y-X.chart σ mk.p‖ := by
  unfold contactDefect
  rw [dist_eq_norm,dist_eq_norm]
  constructor
  · intro h
    nlinarith [norm_nonneg (F y-mk.q),norm_nonneg (y-X.chart σ mk.p)]
  · intro h
    rw [h]; ring

/-- The controlled pieces in the chart of the face. -/
def ControlledPieces {n N : ℕ} {ι : Type} (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N)
    (U : PL.𝔼 n → PL.𝔼 N) (D : Set (PL.𝔼 n)) (y₀ : PL.𝔼 n)
    (J₀ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N) (ρ : ℝ) : Prop :=
  ∃ (num : ℕ) (Q : Fin num → Set (PL.𝔼 n)), D ⊆ ⋃ a,Q a ∧
    ∀ a, ∀ y ∈ Q a ∩ D, dist y y₀ < ρ → ∀ I : Finset ι,
      (∀ i ∈ I, ‖U y-q i‖ = ‖y-p i‖) →
      ∃ B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, (∀ x, ‖B.linear x-J₀ x‖ ≤ 1/2*‖x‖) ∧
        (∀ i ∈ I, B (p i)=q i) ∧
        ∀ z ∈ Q a ∩ D, (∀ i ∈ I, ‖U z-q i‖ = ‖z-p i‖) → B z = U z

set_option maxHeartbeats 4000000 in
/-- The approximating sequence at one maximal face for a fixed
intrinsic dimension. -/
theorem maximal_controlled_of_dim {n N : ℕ} (hcodim : n < N) (m k : ℕ) (hk : k ≤ n) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (X : Polyhedron n) (st₀ : SkeletonState X N)
      (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces) (_ : 2 ≤ τ.card)
      {ζ tol : ℝ} (prep : PreparedFaceState X st₀ τ hτ ζ tol),
      0 ≤ ζ → ζ < θ → prep.state.maxActiveMarks ≤ m → prep.state.η₀ < θ →
      τ ∉ prep.state.S → (∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ prep.state.S) →
      Module.finrank ℝ (affineSpan ℝ (X.chart ⟨τ,hτ⟩ '' (τ : Set (PL.𝔼 X.m)))).direction = k →
      ∃ (f : MaximalExteriorFamily ⟨τ,hτ⟩ prep.state)
        (a : ∀ j : ℕ, f.Approx (1/((j:ℝ)+1))) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
        (∀ j, ∀ y ∈ f.D, ‖(a j).U y-prep.state.extMap ⟨τ,hτ⟩ y‖ ≤ ε j) ∧
        ∀ y₀ ∈ prep.state.extAdm ⟨τ,hτ⟩, ∃ J₀ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N, ∃ ρ > 0,
          ∀ᶠ j in atTop, ControlledPieces
            (fun i : prep.state.faceMarks ⟨τ,hτ⟩ => X.chart ⟨τ,hτ⟩ (prep.state.marks i.val).p)
            (fun i : prep.state.faceMarks ⟨τ,hτ⟩ => (prep.state.marks i.val).q)
            (a j).U f.D y₀ J₀ ρ := by
  classical
  obtain ⟨θ,hθ,hflat⟩ := flat_contact_sequence k N m (hk.trans_lt hcodim)
  refine ⟨θ,hθ,?_⟩
  intro X st₀ τ hτ hcard ζ tol prep hζ0 hζ hm hη hnot hbdry hdim
  let st := prep.state
  let σ : X.K.faces := ⟨τ,hτ⟩
  let F := st.extMap σ
  let A := affineSpan ℝ (X.chart σ '' (τ : Set (PL.𝔼 X.m)))
  let Vd := A.direction
  have hAimg : A = affineSpan ℝ (X.chart σ '' simplex τ) := by
    change affineSpan ℝ _ = affineSpan ℝ (X.chart σ '' convexHull ℝ _)
    rw [AffineMap.image_convexHull,affineSpan_convexHull]
  have hsimpA {x : PL.𝔼 X.m} (hx : x ∈ simplex τ) : X.chart σ x ∈ A := by
    rw [hAimg]; exact subset_affineSpan ℝ _ (mem_image_of_mem _ hx)
  have hdimV : Module.finrank ℝ Vd = k := hdim
  subst hdimV
  obtain ⟨E,R,hEV,hRE,hER,hRn⟩ := exists_subspace_coordinates Vd
  obtain ⟨v₀,hv₀⟩ := X.K.nonempty_of_mem_faces hτ
  let o := X.chart σ v₀
  have ho : o ∈ A := subset_affineSpan ℝ _ (mem_image_of_mem _ hv₀)
  let inc (x : PL.𝔼 (Module.finrank ℝ Vd)) : PL.𝔼 n := o+E x
  let ret (z : PL.𝔼 n) : PL.𝔼 (Module.finrank ℝ Vd) := R (z-o)
  have hincA (x) : inc x ∈ A := by
    have h := AffineSubspace.vadd_mem_of_mem_direction (hEV x) ho
    simpa [inc,vadd_eq_add,add_comm] using h
  have hret (z) (hz : z ∈ A) : inc (ret z) = z := by
    have h : z-o ∈ Vd := AffineSubspace.vsub_mem_direction hz ho
    change o+E (R (z-o)) = z
    rw [hER _ h]; abel
  have hri (x) : ret (inc x) = x := by
    change R (o+E x-o) = x
    rw [add_sub_cancel_left,hRE]
  have hincn (x y) : ‖inc x-inc y‖ = ‖x-y‖ := by
    change ‖o+E x-(o+E y)‖ = _
    rw [add_sub_add_left_eq_sub,← map_sub,E.norm_map]
  have hretn (x) (hx : x ∈ A) (y) (hy : y ∈ A) : ‖ret x-ret y‖ = ‖x-y‖ := by
    rw [← hincn,hret x hx,hret y hy]
  have hretc : Continuous ret := R.continuous.comp (continuous_id.sub continuous_const)
  have hincc : Continuous inc := continuous_const.add E.continuous
  have hincI : Isometry inc := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,dist_eq_norm,hincn]
  let ι := st.faceMarks σ
  let p : ι → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : ι → PL.𝔼 N := fun i => (st.marks i.val).q
  have hpA (i : ι) : p i ∈ A := hsimpA (st.faceMarks_mem σ i)
  have hdp (x) (i : ι) : ‖x-ret (p i)‖ = ‖inc x-p i‖ := by
    rw [← hincn,hret _ (hpA i)]
  have hdef (y) (i : ι) : contactDefect X σ F (st.marks i.val) y = 0 ↔ ‖F y-q i‖ = ‖y-p i‖ :=
    contactDefect_eq_zero_iff X σ F _ y
  have hreg : regularExterior X (some τ) σ (st.extDom σ) = st.extDom σ := by
    simp [regularExterior,σ]
  obtain ⟨c,hc,hc1,hshort⟩ := st.extMap_strict_short σ hnot
  have hsmooth : ContDiffOn ℝ 2 F (st.extDom σ) := hreg ▸ st.extMap_smooth σ hnot
  have hEd (x) : HasFDerivAt inc E.toContinuousLinearMap x :=
    E.toContinuousLinearMap.hasFDerivAt.const_add o
  have hopen := st.extDom_open σ hnot
  have hfd (x) (hx : inc x ∈ st.extDom σ) :
      fderiv ℝ (F ∘ inc) x = (fderiv ℝ F (inc x)).comp E.toContinuousLinearMap := by
    have hd : DifferentiableAt ℝ F (inc x) :=
      (hsmooth.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp x (hEd x)).fderiv
  let Z : FlatContactData (Module.finrank ℝ Vd) N ι := {
    p := fun i => ret (p i)
    q := q
    F := F ∘ inc
    Ω := inc ⁻¹' st.extDom σ
    A := inc ⁻¹' st.extAdm σ
    c := c
    η := st.η₀
    ζ := ζ
    m := m
    isOpen := hopen.preimage hincc
    compact := hincI.isClosedEmbedding.isCompact_preimage (st.extAdm_compact σ hnot)
    sub := preimage_mono (st.extAdm_sub σ hnot)
    smooth := hsmooth.comp ((contDiff_const.add E.toContinuousLinearMap.contDiff).contDiffOn)
      (fun x hx => hx)
    c_nonneg := hc
    c_lt := hc1
    short := fun x hx y hy => by
      rw [← hincI.dist_eq x y]
      exact hshort _ hx _ hy
    imm := fun x hx => by
      rw [hfd x hx]
      exact (st.extMap_imm σ hnot (inc x) 
        ((immExterior_off (X := X) (τ := τ) (σ := σ) (fun h => h.ne rfl) _).symm.subset hx)).comp E.injective
    ζ_nonneg := hζ0
    η_nonneg := st.η₀_pos.le
    defect := fun y hy v => by
      rw [hfd y (st.extAdm_sub σ hnot hy)]
      have h := prep.defect_bound (inc y) hy (E v) (hEV v)
      rw [E.norm_map] at h
      exact h
    rigid := fun y hy i j hi hj => by
      rw [hdp] at hi hj
      rw [hretn _ (hpA i) _ (hpA j)]
      let I := Finset.univ.filter (fun i : Fin st.numMarks =>
        (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) (inc y) = 0)
      have hmem (i : ι) (h : ‖F (inc y)-q i‖ = ‖inc y-p i‖) : i.val ∈ I :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,st.faceMarks_mem σ i,(hdef _ i).mpr h⟩
      obtain ⟨_,_,_,_,h⟩ := st.active_in_processed_face σ hnot _ hy ⟨i.val,hmem i hi⟩
      simpa [p,q,dist_eq_norm] using (h _ (hmem i hi) _ (hmem j hj)).symm
    functional := fun y hy => by
      obtain ⟨ell,hell⟩ := st.active_mass_functional σ hnot (inc y) hy
      refine ⟨ell ∘ₗ E.toLinearMap,fun i hi => ?_⟩
      rw [hdp] at hi
      have h := hell i.val (st.faceMarks_mem σ i) ((hdef _ i).mpr hi)
      change ell (E (ret (p i)-y)) = 1
      have he : E (ret (p i)-y) = p i-inc y := by
        have hh := hret _ (hpA i)
        change o+E (ret (p i)) = p i at hh
        rw [map_sub,eq_sub_of_add_eq' hh]
        change _ = p i-(o+E y)
        abel
      rw [he]; exact h
    card := fun y hy => by
      let I := Finset.univ.filter (fun i : Fin st.numMarks =>
        (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) (inc y) = 0)
      have h := (st.activeMarks_card_le σ hnot (inc y) hy).trans hm
      refine le_trans ?_ h
      rw [← ncard_coe_finset,← ncard_image_of_injective _ (Subtype.val_injective : Function.Injective (fun i : ι => i.val))]
      apply ncard_le_ncard _ (Finset.finite_toSet _)
      rintro _ ⟨i,hi,rfl⟩
      have hi' : ‖F (inc y)-q i‖ = ‖y-ret (p i)‖ := hi
      rw [hdp] at hi'
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,st.faceMarks_mem σ i,(hdef _ i).mpr hi'⟩)
    contact := fun y hy I hI hact r L V hrange hmap => by
      have hyD := st.extAdm_sub σ hnot hy
      have hE (i : ι) : E (ret (p i)-y) = p i-inc y := by
        have hh := hret _ (hpA i)
        change o+E (ret (p i)) = p i at hh
        rw [map_sub,eq_sub_of_add_eq' hh]
        change _ = p i-(o+E y)
        abel
      have h := st.diff_contact_cond σ hnot (inc y) hy (hreg.symm ▸ hyD)
        (I.map (Function.Embedding.subtype _)) (hI.map) (by
          intro i hi
          obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
          have h := hact j hj
          rw [hdp] at h
          exact ⟨st.faceMarks_mem σ j,(hdef _ j).mpr h⟩) r (E.comp L) V (by
          change LinearMap.range (E.toLinearMap ∘ₗ L.toLinearMap) = _
          rw [LinearMap.range_comp,hrange,Submodule.map_span]
          congr 1
          ext u
          constructor
          · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
            exact ⟨i.val,Finset.mem_map_of_mem _ hi,hE i⟩
          · rintro ⟨_,hi,rfl⟩
            obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
            exact ⟨_,⟨j,hj,rfl⟩,hE j⟩) (by
          intro i hi u hu
          obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
          apply hmap j hj u
          apply E.injective
          exact hu.trans (hE j).symm)
      rw [hfd y hyD]
      exact ⟨h.defect_bound,h.defect_pos,h.slope_bound⟩ }
  obtain ⟨O,hO,hAO,hOΩ,hseq⟩ := hflat Z rfl hζ hη
  have hAdmA (y) (hy : y ∈ st.extAdm σ) : y ∈ A := by
    rw [st.extAdm_eq σ hnot] at hy
    obtain ⟨x,hx,rfl⟩ := hy.2.1
    exact hsimpA hx
  obtain ⟨f,hfG⟩ := exists_maximal_exterior_family_inside st σ hnot hbdry (ret ⁻¹' O)
    (hO.preimage hretc) (fun y hy => hAO (by
      change inc (ret y) ∈ st.extAdm σ
      rwa [hret y (hAdmA y hy)]))
  have hfA (y) (hy : y ∈ f.D) : y ∈ A := by
    obtain ⟨x,hx,rfl,_⟩ := f.located y hy
    exact hsimpA hx
  have hs : 0 < Real.sqrt (1-f.c^2) :=
    Real.sqrt_pos.mpr (by nlinarith [f.c_nonneg,f.c_lt])
  let e (j : ℕ) : ℝ := min (1/((j:ℝ)+1)) (min (f.κ/2) (1/((j:ℝ)+1)/2*Real.sqrt (1-f.c^2)))
  have he (j) : 0 < e j := lt_min (by positivity) (lt_min (half_pos f.κ_pos) (by positivity))
  have helim : Tendsto e atTop (𝓝 0) :=
    squeeze_zero (fun j => (he j).le) (fun j => min_le_left _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u,hu⟩ := hseq (ret '' f.D) (f.compact.image hretc)
    (by rintro _ ⟨y,hy,rfl⟩; exact hfG hy) e he helim
  have hn : 0 < n := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < τ.card)
    by_contra h0
    have hn0 : n = 0 := by omega
    apply hab
    apply X.faithful σ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
    ext i
    exact (hn0 ▸ i).elim0
  have hclose (j) (y) (hy : y ∈ f.D) : ‖(u j).U (ret y)-F y‖ ≤ e j := by
    have h := (u j).close _ (mem_image_of_mem ret hy)
    change ‖(u j).U (ret y)-F (inc (ret y))‖ ≤ _ at h
    rwa [hret y (hfA y hy)] at h
  have happ (j : ℕ) : ∃ a : f.Approx (1/((j:ℝ)+1)), EqOn a.U ((u j).U ∘ ret) f.D := by
    obtain ⟨a,ha,_⟩ := f.approx_of_short_on_reserve hn hcodim.le (1/((j:ℝ)+1)) ((u j).U ∘ ret)
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        have h := (u j).short.dist_le_mul _ (mem_image_of_mem ret hx) _ (mem_image_of_mem ret hy)
        rwa [dist_eq_norm (ret x),hretn x (hfA x hx) y (hfA y hy),← dist_eq_norm] at h)
      (u j).num (fun i => ret ⁻¹' (u j).Q i) (by
        intro y hy
        obtain ⟨i,hi⟩ := mem_iUnion.mp ((u j).cover (mem_image_of_mem ret hy))
        exact mem_iUnion.mpr ⟨i,hi⟩)
      (fun i x hx y hy => by
        change ‖(u j).U (ret x)-(u j).U (ret y)‖ = _
        rw [(u j).formula i _ hx.1,(u j).formula i _ hy.1,add_sub_add_right_eq_sub,← map_sub,
          show ‖((u j).M i).toEuclideanLin (ret x-ret y)‖ = _ from
            (matrix_isometricLinear _ ((u j).gram i)).norm_map _,hretn x (hfA x hx.2) y (hfA y hy.2)])
      (fun x hx => (hclose j x hx).trans_lt
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self f.κ_pos)))
      (fun x hx => (hclose j x hx).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨a,ha⟩
  choose a ha using happ
  refine ⟨f,a,e,helim,fun j y hy => by rw [ha j hy]; exact hclose j y hy,?_⟩
  intro y₀ hy₀
  have hy₀A := hAdmA y₀ hy₀
  obtain ⟨J₁,ρ,hρ,hev⟩ := hu (ret y₀) (by
    change inc (ret y₀) ∈ st.extAdm σ
    rwa [hret y₀ hy₀A])
  let R' : Vd →ₗᵢ[ℝ] PL.𝔼 (Module.finrank ℝ Vd) :=
    { toLinearMap := R.toLinearMap ∘ₗ Vd.subtype
      norm_map' := fun v => by
        change ‖R (v : PL.𝔼 n)‖ = _
        rw [← E.norm_map,hER _ v.property]
        rfl }
  obtain ⟨J₀,hJ₀⟩ := linearIsometry_extend hcodim.le Vd (J₁.comp R')
  have hJE (x) : J₀ (E x) = J₁ x := by
    have h := hJ₀ ⟨E x,hEV x⟩
    change J₀ (E x) = J₁ (R (E x)) at h
    rwa [hRE] at h
  refine ⟨J₀,ρ,hρ,?_⟩
  filter_upwards [hev] with j hj
  refine ⟨(u j).num,fun i => ret ⁻¹' (u j).Q i,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((u j).cover (mem_image_of_mem ret hy))
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro i y hy hd I hI
    have hcon (z) (hz : z ∈ f.D) (hzI : ∀ i ∈ I, ‖(a j).U z-q i‖ = ‖z-p i‖) :
        ∀ i ∈ I, ‖(u j).U (ret z)-q i‖ = ‖ret z-ret (p i)‖ := by
      intro l hl
      rw [hretn _ (hfA z hz) _ (hpA l),← hzI l hl,ha j hz]
      rfl
    obtain ⟨B,hB1,hB2,hB3⟩ := hj i (ret y) ⟨hy.1,mem_image_of_mem ret hy.2⟩
      (by rwa [dist_eq_norm,hretn _ (hfA y hy.2) _ hy₀A,← dist_eq_norm]) I (hcon y hy.2 hI)
    let Bl : PL.𝔼 n →ₗ[ℝ] PL.𝔼 N := B.linear ∘ₗ R.toLinearMap+
      J₀.toLinearMap ∘ₗ (LinearMap.id-E.toLinearMap ∘ₗ R.toLinearMap)
    have hBl (v) : Bl v = B.linear (R v)+J₀ (v-E (R v)) := rfl
    let B' : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N := ⟨fun z => Bl (z-o)+B 0,Bl,by
      intro z v
      simp only [vadd_eq_add]
      rw [show v+z-o = v+(z-o) by abel,map_add]; abel⟩
    have hB' (z) (hz : z ∈ A) : B' z = B (ret z) := by
      have hv : z-o ∈ Vd := AffineSubspace.vsub_mem_direction hz ho
      change Bl (z-o)+B 0 = B (R (z-o))
      rw [hBl,hER _ hv,sub_self,map_zero,add_zero]
      have h := B.map_vadd 0 (R (z-o))
      simpa only [vadd_eq_add,add_zero] using h.symm
    refine ⟨B',?_,?_,?_⟩
    · intro v
      change ‖Bl v-J₀ v‖ ≤ _
      have hh : Bl v-J₀ v = B.linear (R v)-J₁ (R v) := by
        rw [hBl,map_sub,hJE]; abel
      rw [hh]
      exact (hB1 _).trans (mul_le_mul_of_nonneg_left (hRn v) (by norm_num))
    · intro l hl
      exact (hB' _ (hpA l)).trans (hB2 l hl)
    · intro z hz hzI
      rw [hB' z (hfA z hz.2),ha j hz.2]
      exact hB3 _ hz.1 (hcon z hz.2 hzI)

/-- Dimension-free form of the approximating sequence. -/
theorem maximal_controlled_sequence {n N : ℕ} (hcodim : n < N) (m : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (X : Polyhedron n) (st₀ : SkeletonState X N)
      (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces) (_ : 2 ≤ τ.card)
      {ζ tol : ℝ} (prep : PreparedFaceState X st₀ τ hτ ζ tol),
      0 ≤ ζ → ζ < θ → prep.state.maxActiveMarks ≤ m → prep.state.η₀ < θ →
      τ ∉ prep.state.S → (∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ prep.state.S) →
      ∃ (f : MaximalExteriorFamily ⟨τ,hτ⟩ prep.state)
        (a : ∀ j : ℕ, f.Approx (1/((j:ℝ)+1))) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
        (∀ j, ∀ y ∈ f.D, ‖(a j).U y-prep.state.extMap ⟨τ,hτ⟩ y‖ ≤ ε j) ∧
        ∀ y₀ ∈ prep.state.extAdm ⟨τ,hτ⟩, ∃ J₀ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N, ∃ ρ > 0,
          ∀ᶠ j in atTop, ControlledPieces
            (fun i : prep.state.faceMarks ⟨τ,hτ⟩ => X.chart ⟨τ,hτ⟩ (prep.state.marks i.val).p)
            (fun i : prep.state.faceMarks ⟨τ,hτ⟩ => (prep.state.marks i.val).q)
            (a j).U f.D y₀ J₀ ρ := by
  have h (k : Fin (n+1)) := maximal_controlled_of_dim hcodim m k.val (by omega)
  choose θ hθ hrun using h
  obtain ⟨k₀,_,hk₀⟩ := Finset.exists_min_image Finset.univ θ ⟨0,Finset.mem_univ _⟩
  refine ⟨θ k₀,hθ k₀,?_⟩
  intro X st₀ τ hτ hcard ζ tol prep hζ0 hζ hm hη hnot hbdry
  let d := Module.finrank ℝ (affineSpan ℝ (X.chart ⟨τ,hτ⟩ '' (τ : Set (PL.𝔼 X.m)))).direction
  have hd : d ≤ n := by
    have h := Submodule.finrank_le (affineSpan ℝ (X.chart ⟨τ,hτ⟩ '' (τ : Set (PL.𝔼 X.m)))).direction
    simpa using h
  have hmin := hk₀ ⟨d,by omega⟩ (Finset.mem_univ _)
  exact hrun ⟨d,by omega⟩ X st₀ τ hτ hcard prep hζ0 (hζ.trans_le hmin) hm (hη.trans_le hmin)
    hnot hbdry rfl

end PL

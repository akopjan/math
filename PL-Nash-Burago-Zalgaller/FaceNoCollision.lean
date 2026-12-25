module

public import SecantModel
public import ContactFrames

@[expose] public section

/-! Noncollision of the joins of a compatible family of new exterior maps on
all unprocessed faces. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

theorem Polyhedron.lin_inj (X : Polyhedron n) (σ : X.K.faces) {u v : PL.𝔼 X.m}
    (hu : u ∈ faceSpan σ.val) (hv : v ∈ faceSpan σ.val) (h : X.lin σ u = X.lin σ v) : u = v := by
  obtain ⟨c,hc,hl⟩ := X.lin_lower σ
  have h1 := hl _ ((faceSpan σ.val).sub_mem hu hv)
  rw [map_sub,h,sub_self,norm_zero] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 hc))

/-- A convex combination of points of a face is determined by its chart value. -/
theorem Polyhedron.comb_eq (X : Polyhedron n) (σ : X.K.faces) {ι : Type*} [Fintype ι]
    (p : Option ι → PL.𝔼 X.m) (w : Option ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1)
    (hp : ∀ i, p i ∈ simplex σ.val) (x : PL.𝔼 X.m) (hx : x ∈ simplex σ.val)
    (h : ∑ i,w i • X.chart σ (p i) = X.chart σ x) : x = ∑ i,w i • p i := by
  have hm : ∑ i,w i • p i ∈ simplex σ.val :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs (fun i _ => hp i)
  apply X.faithful σ hx hm
  rw [← h]
  have h1 := Finset.map_affineCombination (s := Finset.univ) p w hs (X.chart σ)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,
    Finset.affineCombination_eq_linear_combination _ _ _ hs] at h1
  exact h1.symm

namespace SkeletonState
variable {st : SkeletonState X N}

/-- All active marks at a common admissible point of two faces, with a frame
of their directions and the differential conditions of the old state. -/
theorem exists_frame {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S) {x : PL.𝔼 X.m}
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) (h : X.chart σ x ∈ st.extAdm σ) :
    ∃ (I : Finset (Fin st.numMarks)) (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m)
      (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N) (α : Fin st.numMarks → PL.𝔼 r) (ell : PL.𝔼 r →ₗ[ℝ] ℝ),
      st.Frame σ θ x I L ∧
      (∀ i, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ x) = 0 → i ∈ I) ∧
      (∀ i, (st.marks i).p ∈ simplex θ.val →
        contactDefect X θ (st.extMap θ) (st.marks i) (X.chart θ x) = 0 → i ∈ I) ∧
      (∀ i ∈ I, L (α i) = (st.marks i).p-x ∧
        W (α i) = (st.marks i).q-st.extMap σ (X.chart σ x) ∧ ell (α i) = 1) ∧
      (∀ z, ‖z‖^2-‖st.dext σ x (L z)‖^2 ≤ st.η₀^2*‖z‖^2) ∧
      (∀ z, z ≠ 0 → ‖st.dext σ x (L z)‖ < ‖z‖) ∧
      (∀ z, ‖W z-st.dext σ x (L z)‖^2 ≤ st.η₀^2*(‖z‖^2-‖st.dext σ x (L z)‖^2)) := by
  classical
  have h' := st.adm_transfer hσ hθ hx hx' h
  obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face σ θ x hx hx'
  have hxρ := h3 x hx hx'
  have hy₀' : X.chart σ x ∈ st.adm σ (st.extMap σ) := by
    have h := h
    rw [st.extAdm_eq σ hσ] at h
    exact h
  obtain ⟨r,L₀,W,α,hLr,hα⟩ := st.exists_contact_frame σ hσ _ h
  obtain ⟨ell,hell⟩ := st.active_mass_functional σ hσ _ h
  let I : Finset (Fin st.numMarks) := Finset.univ.filter fun i =>
    (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ x) = 0
  have hI (i) (hi : i ∈ I) := (Finset.mem_filter.mp hi).2
  have hI' (i) (hi : i ∈ I) := st.contact_transfer hσ hθ hx hx' h ρ hxρ h1 h2 i (hI i hi).1 (hI i hi).2
  have hspan : st.contactSpan σ (X.chart σ x) = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-X.chart σ x} := by
    unfold SkeletonState.contactSpan
    congr 1
    ext v
    constructor
    · rintro ⟨i,h1,h2,rfl⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,(hI i hi).1,(hI i hi).2,rfl⟩
  obtain ⟨L,hL,hLrange⟩ := X.exists_ambient_frame σ x hx (I : Set (Fin st.numMarks))
    (fun i => (st.marks i).p) (fun i hi => (hI i hi).1) r L₀ (hLr.trans hspan)
  have hiso (z) : ‖X.lin σ (L z)‖ = ‖z‖ := by rw [hL,L₀.norm_map]
  obtain ⟨Φ,hΦ⟩ := X.exists_lin_transition σ θ
  have hF : st.Frame σ θ x I L := by
    refine ⟨fun i hi => ⟨(hI i hi).1,simplex_mono h2 (hI' i hi).1,(hI i hi).2,(hI' i hi).2⟩,
      hLrange,hiso,fun z => ?_⟩
    have h4 : L z ∈ LinearMap.range L := ⟨z,rfl⟩
    rw [hLrange] at h4
    have h5 : Φ (X.lin σ (L z)) = X.lin θ (L z) := LinearMap.eqOn_span
      (f := Φ.toLinearMap ∘ₗ (X.lin σ).toLinearMap) (g := (X.lin θ).toLinearMap) (by
        rintro v ⟨i,hi,rfl⟩
        exact hΦ _ _ (hI i hi).1 (simplex_mono h2 (hI' i hi).1) hx hx') h4
    rw [← h5,Φ.norm_map,hiso]
  have hD (z) : st.dext σ x (L z) = fderiv ℝ (st.extMap σ) (X.chart σ x) (L₀ z) := by
    rw [← hL]; rfl
  refine ⟨I,r,L,W,α,ell ∘ₗ L₀.toLinearMap,hF,
    fun i hi hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hc⟩,fun i hi hc => ?_,fun i hi => ?_,?_⟩
  · obtain ⟨h4,h5⟩ := st.contact_transfer hθ hσ hx' hx h' ρ hxρ h2 h1 i hi hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,simplex_mono h1 h4,h5⟩
  · obtain ⟨h4,h5⟩ := hα i (hI i hi).1 (hI i hi).2
    refine ⟨?_,h5,?_⟩
    · apply X.lin_inj σ (hF.mem_carrier hσ h σ hx subset_rfl _) (sub_mem_faceSpan (hI i hi).1 hx)
      rw [hL,h4,X.lin_sub]
    · change ell (L₀ (α i)) = 1
      rw [h4]
      exact hell i (hI i hi).1 (hI i hi).2
  · simp only [hD]
    by_cases hIn : I.Nonempty
    · have h1 := st.old_contact σ hσ _ hy₀' I hIn hI r L₀ W (hLr.trans hspan)
        (fun i hi u hu => by
          have h4 := hα i (hI i hi).1 (hI i hi).2
          have : u = α i := L₀.injective (hu.trans h4.1.symm)
          rw [this]; exact h4.2)
      exact ⟨h1.defect_bound,h1.defect_pos,h1.slope_bound⟩
    · have h0 (z : PL.𝔼 r) : z = 0 := hF.eq_zero hIn z
      exact ⟨fun z => by simp [h0 z],fun z hz => (hz (h0 z)).elim,fun z => by simp [h0 z]⟩

theorem mem_faceMarks {ω : X.K.faces} {i : Fin st.numMarks} (h : (st.marks i).p ∈ simplex ω.val) :
    i ∈ st.faceMarks ω := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

/-- Weights of a join restricted to a set of marks containing its support. -/
theorem join_restrict {ω : X.K.faces} {V' : PL.𝔼 n → PL.𝔼 N}
    (J : MarkedJoin (fun i : st.faceMarks ω => X.chart ω (st.marks i.val).p)
      (fun i : st.faceMarks ω => (st.marks i.val).q) V') (I : Finset (Fin st.numMarks))
    (hI : ∀ i ∈ I, (st.marks i).p ∈ simplex ω.val)
    (hs : ∀ i : st.faceMarks ω, 0 < J.weight (some i) → i.val ∈ I)
    {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Fin st.numMarks → M) :
    ∑ i : I,J.weight (some ⟨i.val,mem_faceMarks (hI _ i.property)⟩) • f i.val =
      ∑ i : st.faceMarks ω,J.weight (some i) • f i.val := by
  classical
  let e : I → st.faceMarks ω := fun i =>
    ⟨i.val,mem_faceMarks (hI _ i.property)⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg (fun z => z.val) h)
  refine Fintype.sum_of_injective e he _ _ (fun i hi => ?_) (fun i => rfl)
  have : ¬0 < J.weight (some i) := fun hp => hi ⟨⟨i.val,hs i hp⟩,rfl⟩
  rw [le_antisymm (not_lt.mp this) (J.nonneg _),zero_smul]

/-- Late positive weights occur only at marks active in the limit. -/
theorem FaceSeq.weights_active {σ : X.K.faces} {V : ℕ → PL.𝔼 n → PL.𝔼 N} {G : Set (PL.𝔼 n)}
    (A : st.FaceSeq σ V G) (hσ : σ.val ∉ st.S) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (J : ∀ j, MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (V (k j)))
    (hJ : ∀ j, (J j).y ∈ st.adm σ (V (k j))) (y₀ : PL.𝔼 n)
    (hy : Tendsto (fun j => (J j).y) atTop (𝓝 y₀)) :
    ∀ᶠ j in atTop, ∀ i : st.faceMarks σ, 0 < (J j).weight (some i) →
      contactDefect X σ (st.extMap σ) (st.marks i.val) y₀ = 0 := by
  filter_upwards [(A.limit_adm hσ k hk _ hJ y₀ hy).2.2] with j hj i hi
  exact hj i.val (st.faceMarks_mem σ i) (contactDefect_zero_iff.mpr ((J j).contact i hi))

set_option maxHeartbeats 2000000 in
/-- Joins with a common limiting exterior point, in two arbitrary faces, do
not have equal values at different points. -/
theorem MultiSeq.no_near_collision {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) {η : ℝ} (hM : st.SecantModel V η)
    (hη : η ≤ 1/4) (hη₀ : st.η₀ ≤ 1/4) {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (h : X.chart σ x ∈ st.extAdm σ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (J : ∀ j, MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (V (k j) σ))
    (K : ∀ j, MarkedJoin (fun i : st.faceMarks θ => X.chart θ (st.marks i.val).p)
      (fun i : st.faceMarks θ => (st.marks i.val).q) (V (k j) θ))
    (hJ : ∀ j, (J j).y ∈ st.adm σ (V (k j) σ)) (hK : ∀ j, (K j).y ∈ st.adm θ (V (k j) θ))
    (y z : ℕ → PL.𝔼 X.m) (hy : ∀ j, y j ∈ simplex σ.val) (hz : ∀ j, z j ∈ simplex θ.val)
    (hyJ : ∀ j, X.chart σ (y j) = (J j).y) (hzK : ∀ j, X.chart θ (z j) = (K j).y)
    (hyl : Tendsto y atTop (𝓝 x)) (hzl : Tendsto z atTop (𝓝 x))
    (hpos : ∀ j, 0 < (J j).weight none) (u v : ℕ → PL.𝔼 X.m) (hu : ∀ j, u j ∈ simplex σ.val)
    (hv : ∀ j, v j ∈ simplex θ.val) (huJ : ∀ j, (J j).point = X.chart σ (u j))
    (hvK : ∀ j, (K j).point = X.chart θ (v j)) (hne : ∀ j, u j ≠ v j)
    (heq : ∀ j, (J j).image = (K j).image) : False := by
  classical
  have h' := st.adm_transfer hσ hθ hx hx' h
  have hd := st.extAdm_sub σ hσ h
  have hd' := st.extAdm_sub θ hθ h'
  obtain ⟨I,r,L,W,α,ell,hF,hIσ,hIθ,hα,hc1,hc2,hc3⟩ := exists_frame hσ hθ hx hx' h
  have hJl : Tendsto (fun j => (J j).y) atTop (𝓝 (X.chart σ x)) :=
    (((X.chart_continuous σ).tendsto x).comp hyl).congr hyJ
  have hKl : Tendsto (fun j => (K j).y) atTop (𝓝 (X.chart θ x)) :=
    (((X.chart_continuous θ).tendsto x).comp hzl).congr hzK
  obtain ⟨C₁,hC₁,δ,hδ,hlip⟩ := A.value_lip hσ hθ hx hx' h
  obtain ⟨C₂,hC₂,hcomp⟩ := pair_comp_bounds (st := st) σ θ x hx hx'
  -- pass to a tail
  have hyn := tendsto_iff_norm_sub_tendsto_zero.mp hyl
  have hzn := tendsto_iff_norm_sub_tendsto_zero.mp hzl
  obtain ⟨M,hM₀⟩ := eventually_atTop.mp (((A.face σ hσ).weights_active hσ k hk J hJ _ hJl).and
    (((A.face θ hθ).weights_active hθ k hk K hK _ hKl).and
      ((hyn.eventually_lt_const hδ).and (hzn.eventually_lt_const hδ))))
  let t (j : ℕ) := j+M
  have ht : Tendsto t atTop atTop := tendsto_add_atTop_nat M
  have hT (j) := hM₀ (t j) (Nat.le_add_left M j)
  have hwJ (j) (i : st.faceMarks σ) (hi : 0 < (J (t j)).weight (some i)) : i.val ∈ I :=
    hIσ _ (st.faceMarks_mem σ i) ((hT j).1 i hi)
  have hwK (j) (i : st.faceMarks θ) (hi : 0 < (K (t j)).weight (some i)) : i.val ∈ I :=
    hIθ _ (st.faceMarks_mem θ i) ((hT j).2.1 i hi)
  have hpσ (i) (hi : i ∈ I) := (hF.act i hi).1
  have hpθ (i) (hi : i ∈ I) := (hF.act i hi).2.1
  let mσ (i : I) : st.faceMarks σ :=
    ⟨i.val,mem_faceMarks (hpσ _ i.property)⟩
  let mθ (i : I) : st.faceMarks θ :=
    ⟨i.val,mem_faceMarks (hpθ _ i.property)⟩
  have hrJ (j) {M : Type} [AddCommGroup M] [Module ℝ M] (f : Fin st.numMarks → M) :
      ∑ i : I,(J (t j)).weight (some (mσ i)) • f i.val =
        ∑ i : st.faceMarks σ,(J (t j)).weight (some i) • f i.val :=
    join_restrict (J (t j)) I hpσ (hwJ j) f
  have hrK (j) {M : Type} [AddCommGroup M] [Module ℝ M] (f : Fin st.numMarks → M) :
      ∑ i : I,(K (t j)).weight (some (mθ i)) • f i.val =
        ∑ i : st.faceMarks θ,(K (t j)).weight (some i) • f i.val :=
    join_restrict (K (t j)) I hpθ (hwK j) f
  have hsJ (j) : (J (t j)).weight none+∑ i : I,(J (t j)).weight (some (mσ i)) = 1 := by
    have h1 := hrJ j (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at h1
    rw [h1,← Fintype.sum_option]; exact (J (t j)).total
  have hsK (j) : (K (t j)).weight none+∑ i : I,(K (t j)).weight (some (mθ i)) = 1 := by
    have h1 := hrK j (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at h1
    rw [h1,← Fintype.sum_option]; exact (K (t j)).total
  -- points in the common realization
  have huc (j) : u (t j) = (J (t j)).weight none • y (t j)+
      ∑ i : I,(J (t j)).weight (some (mσ i)) • (st.marks i.val).p := by
    rw [hrJ j (fun i => (st.marks i).p)]
    have h1 := X.comb_eq σ (fun i : Option (st.faceMarks σ) => i.elim (y (t j)) fun i => (st.marks i.val).p)
      (J (t j)).weight (J (t j)).nonneg (J (t j)).total (fun i => by
        cases i with
        | none => exact hy _
        | some i => exact st.faceMarks_mem σ i) (u (t j)) (hu _) (by
        rw [← huJ,Fintype.sum_option]
        simp only [MarkedJoin.point,barycenter,Fintype.sum_option,Option.elim]
        rw [hyJ]; rfl)
    rw [Fintype.sum_option] at h1
    exact h1
  have hvc (j) : v (t j) = (K (t j)).weight none • z (t j)+
      ∑ i : I,(K (t j)).weight (some (mθ i)) • (st.marks i.val).p := by
    rw [hrK j (fun i => (st.marks i).p)]
    have h1 := X.comb_eq θ (fun i : Option (st.faceMarks θ) => i.elim (z (t j)) fun i => (st.marks i.val).p)
      (K (t j)).weight (K (t j)).nonneg (K (t j)).total (fun i => by
        cases i with
        | none => exact hz _
        | some i => exact st.faceMarks_mem θ i) (v (t j)) (hv _) (by
        rw [← hvK,Fintype.sum_option]
        simp only [MarkedJoin.point,barycenter,Fintype.sum_option,Option.elim]
        rw [hzK]; rfl)
    rw [Fintype.sum_option] at h1
    exact h1
  have hiJ (j) : (J (t j)).image = (J (t j)).weight none • V (k (t j)) σ (J (t j)).y+
      ∑ i : I,(J (t j)).weight (some (mσ i)) • (st.marks i.val).q := by
    rw [hrJ j (fun i => (st.marks i).q)]
    simp only [MarkedJoin.image,barycenter,Fintype.sum_option]
    rfl
  have hiK (j) : (K (t j)).image = (K (t j)).weight none • V (k (t j)) θ (K (t j)).y+
      ∑ i : I,(K (t j)).weight (some (mθ i)) • (st.marks i.val).q := by
    rw [hrK j (fun i => (st.marks i).q)]
    simp only [MarkedJoin.image,barycenter,Fintype.sum_option]
    rfl
  let Y₀ := st.extMap σ (X.chart σ x)
  have hY₀ : st.extMap θ (X.chart θ x) = Y₀ := (st.extMap_compat σ θ hσ hθ x hx hx' hd hd').symm
  have hq (i : I) : Y₀+W (α i.val) = (st.marks i.val).q := by
    rw [(hα i.val i.property).2.1]; exact add_sub_cancel _ _
  let D : PL.𝔼 r →ₗ[ℝ] PL.𝔼 N := (st.dext σ x).toLinearMap ∘ₗ L
  have hηsq : st.η₀^2 ≤ (1/4)^2 := pow_le_pow_left₀ st.η₀_pos.le hη₀ 2
  have hdefnn (z) : 0 ≤ ‖z‖^2-‖D z‖^2 := by
    by_cases hz : z = 0
    · simp [hz]
    · have h1 : ‖D z‖ < ‖z‖ := hc2 z hz
      nlinarith [norm_nonneg (D z),norm_nonneg z]
  let a (j : ℕ) := X.comp σ L (y (t j)-x)-X.comp θ L (z (t j)-x)
  let e₀ (j : ℕ) := ‖X.lin σ (y (t j)-x)‖^2-‖X.lin θ (z (t j)-x)‖^2
  let d (j : ℕ) := ‖y (t j)-z (t j)‖
  let cY (j : ℕ) (i : I) := ‖V (k (t j)) σ (J (t j)).y-(st.marks i.val).q‖^2-
    ‖(J (t j)).y-X.chart σ (st.marks i.val).p‖^2
  let cZ (j : ℕ) (i : I) := ‖V (k (t j)) θ (K (t j)).y-(st.marks i.val).q‖^2-
    ‖(K (t j)).y-X.chart θ (st.marks i.val).p‖^2
  have hsq (ω : X.K.faces) (w : PL.𝔼 X.m) (i : I) (hiso : ∀ z, ‖X.lin ω (L z)‖ = ‖z‖) :
      ‖X.chart ω w-X.chart ω (st.marks i.val).p‖^2 =
        ‖X.lin ω (w-x)‖^2-2*⟪α i.val,X.comp ω L (w-x)⟫+‖α i.val‖^2 := by
    have h1 : X.chart ω w-X.chart ω (st.marks i.val).p = X.lin ω (w-x)-X.lin ω (L (α i.val)) := by
      rw [(hα i.val i.property).1,X.lin_sub,X.lin_sub]; abel
    rw [h1,norm_sub_sq_real,real_inner_comm,X.comp_inner,hiso]
  have hexp (Y : PL.𝔼 N) (i : I) : ‖Y-(st.marks i.val).q‖^2 =
      ‖Y-Y₀‖^2-2*⟪W (α i.val),Y-Y₀⟫+‖W (α i.val)‖^2 := by
    rw [← hq i,← sub_sub,norm_sub_sq_real,real_inner_comm]
  refine secant_core W D (fun i : I => α i.val) ell (fun i => (hα i.val i.property).2.2) Y₀
    (fun z => (hc1 z).trans (mul_le_mul_of_nonneg_right hηsq (sq_nonneg _))) hc2
    (fun z => (hc3 z).trans (mul_le_mul_of_nonneg_right hηsq (hdefnn z)))
    (fun j => V (k (t j)) σ (J (t j)).y) (fun j => V (k (t j)) θ (K (t j)).y) a e₀
    (fun j => (J (t j)).weight none) (fun j => (K (t j)).weight none)
    (fun j i => (J (t j)).weight (some (mσ i))) (fun j i => (K (t j)).weight (some (mθ i)))
    cY cZ d (C₁+C₂) ?_ ?_ (fun j => hpos _) (fun j i => (J _).nonneg _) (fun j i => (K _).nonneg _)
    hsJ hsK ?_ ?_ ?_ ?_ ?_ ?_ (fun j => norm_nonneg _) ?_ ?_ ?_ ?_ ?_
  · exact (A.face σ hσ).tendsto_value hσ (k ∘ t) (hk.comp ht) _ _ hd (hJl.comp ht)
  · have := (A.face θ hθ).tendsto_value hθ (k ∘ t) (hk.comp ht) _ _ hd' (hKl.comp ht)
    rwa [hY₀] at this
  · intro j
    simp only [hq]
    rw [← hiJ,← hiK]; exact heq _
  · intro j i
    have := (J (t j)).admissible (mσ i)
    exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) this 2)
  · intro j i
    have := (K (t j)).admissible (mθ i)
    exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) this 2)
  · intro j i
    rcases ((J (t j)).nonneg (some (mσ i))).eq_or_lt with h0 | hp
    · rw [← h0,zero_mul]
    · have := (J (t j)).contact (mσ i) hp
      change _*(‖V (k (t j)) σ (J (t j)).y-(st.marks i.val).q‖^2-_) = 0
      rw [this,sub_self,mul_zero]
  · intro j i
    rcases ((K (t j)).nonneg (some (mθ i))).eq_or_lt with h0 | hp
    · rw [← h0,zero_mul]
    · have := (K (t j)).contact (mθ i) hp
      change _*(‖V (k (t j)) θ (K (t j)).y-(st.marks i.val).q‖^2-_) = 0
      rw [this,sub_self,mul_zero]
  · intro j i
    simp only [cY,cZ,a,e₀]
    rw [hexp,hexp,← hyJ,← hzK,hsq σ _ i hF.iso₁,hsq θ _ i hF.iso₂]
    have e1 : ⟪W (α i.val),V (k (t j)) σ (X.chart σ (y (t j)))-V (k (t j)) θ (X.chart θ (z (t j)))⟫ =
        ⟪W (α i.val),V (k (t j)) σ (X.chart σ (y (t j)))-Y₀⟫-
          ⟪W (α i.val),V (k (t j)) θ (X.chart θ (z (t j)))-Y₀⟫ := by
      rw [← inner_sub_right,sub_sub_sub_cancel_right]
    rw [e1,inner_sub_right (α i.val)]
    ring
  · intro j
    change ‖V (k (t j)) σ (J (t j)).y-V (k (t j)) θ (K (t j)).y‖ ≤ _
    rw [← hyJ,← hzK]
    refine (hlip _ _ (hy _) _ (hz _) (hT j).2.2.1 (hT j).2.2.2).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro j
    refine ((hcomp _ (hy _) _ (hz _)).1 I r L hF).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have h1 : Tendsto (fun j => C₂*(‖y (t j)-x‖+‖z (t j)-x‖)) atTop (𝓝 0) := by
      have := ((hyn.comp ht).add (hzn.comp ht)).const_mul C₂
      rw [add_zero,mul_zero] at this
      exact this
    refine squeeze_zero_norm (fun j => ?_) h1
    have h2 := (hcomp _ (hy (t j)) _ (hz (t j))).2
    rw [norm_mul,norm_inv,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    change (d j)⁻¹*|e₀ j| ≤ _
    rcases (norm_nonneg (y (t j)-z (t j))).eq_or_lt with h0 | hp
    · have : d j = 0 := h0.symm
      rw [this,inv_zero,zero_mul]
      positivity
    · rw [inv_mul_le_iff₀ (show 0 < d j from hp)]
      calc |e₀ j| ≤ C₂*‖y (t j)-z (t j)‖*(‖y (t j)-x‖+‖z (t j)-x‖) := h2
        _ = _ := by simp only [d]; ring
  · intro j hd0 hrs hsum
    apply hne (t j)
    have h1 : y (t j) = z (t j) := sub_eq_zero.mp (norm_eq_zero.mp hd0)
    have hp (i : I) : (st.marks i.val).p = x+L (α i.val) := by
      rw [(hα i.val i.property).1,add_sub_cancel]
    have h2 : ∑ i : I,(K (t j)).weight (some (mθ i)) • (st.marks i.val).p-
        ∑ i : I,(J (t j)).weight (some (mσ i)) • (st.marks i.val).p = 0 := by
      rw [← Finset.sum_sub_distrib]
      calc _ = ∑ i : I,((((K (t j)).weight (some (mθ i))-(J (t j)).weight (some (mσ i))) • x)+
            L (((K (t j)).weight (some (mθ i))-(J (t j)).weight (some (mσ i))) • α i.val)) :=
            Finset.sum_congr rfl fun i _ => by rw [← sub_smul,hp i,smul_add,map_smul]
        _ = 0 := by
          rw [Finset.sum_add_distrib,← map_sum,hsum,map_zero,add_zero,← Finset.sum_smul,
            Finset.sum_sub_distrib]
          have h3 := hsJ j; have h4 := hsK j
          have h5 : ∑ i : I,(K (t j)).weight (some (mθ i))-∑ i : I,(J (t j)).weight (some (mσ i)) = 0 := by
            have hrs' : (J (t j)).weight none = (K (t j)).weight none := hrs
            linarith
          rw [h5,zero_smul]
    rw [huc,hvc,h1,show (J (t j)).weight none = (K (t j)).weight none from hrs,sub_eq_zero.mp h2]
  · intro φ hφ a₀ w ha hw hdpos
    have hφ' := hφ.tendsto_atTop
    obtain ⟨h1,h2⟩ := hM.limit hσ hθ hx hx' h (k ∘ t ∘ φ) (hk.comp (ht.comp hφ'))
      (y ∘ t ∘ φ) (z ∘ t ∘ φ) (fun j => hy _) (fun j => hz _) (hyl.comp (ht.comp hφ'))
      (hzl.comp (ht.comp hφ')) hdpos w (hw.congr fun j => by
        simp only [Function.comp_apply]
        rw [hyJ,hzK])
    refine ⟨h1,fun ζ s => (h2 I r L hF a₀ ha ζ s).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη (norm_nonneg _)) (Real.sqrt_nonneg _)

/-- The value `R` at `x` is given by a join of positive exterior mass. -/
def RepAt (st : SkeletonState X N) (V' : X.K.faces → PL.𝔼 n → PL.𝔼 N) (R : PL.𝔼 N) (x : X) : Prop :=
  ∃ σ : X.K.faces, σ.val ∉ st.S ∧ x.val ∈ simplex σ.val ∧
    ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (V' σ),
      J.y ∈ st.adm σ (V' σ) ∧ 0 < J.weight none ∧ J.point = X.chart σ x.val ∧ J.image = R

set_option maxHeartbeats 1000000 in
/-- Limiting side of a sequence of new points, in one fixed face. -/
theorem MultiSeq.exists_side {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (u : ℕ → X) (R : ℕ → PL.𝔼 N) (h : ∀ j, st.RepAt (V (k j)) (R j) (u j)) :
    ∃ σ : X.K.faces, σ.val ∉ st.S ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ J : ∀ j, MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (V (k (φ j)) σ),
      (∀ j, (J j).y ∈ st.adm σ (V (k (φ j)) σ)) ∧ (∀ j, 0 < (J j).weight none) ∧
      (∀ j, (u (φ j)).val ∈ simplex σ.val) ∧ (∀ j, (J j).point = X.chart σ (u (φ j)).val) ∧
      (∀ j, (J j).image = R (φ j)) ∧
      ∃ s : LimitSide st σ (u ∘ φ) (R ∘ φ), ∀ j, X.chart σ (s.y j) = (J j).y := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  choose σ hσ hu J hJ hw hp hi using h
  obtain ⟨σ₀,φ₁,hφ₁,hσ₀⟩ := finite_const_subseq σ
  have key (j) : ∃ J : MarkedJoin (fun i : st.faceMarks σ₀ => X.chart σ₀ (st.marks i.val).p)
      (fun i : st.faceMarks σ₀ => (st.marks i.val).q) (V (k (φ₁ j)) σ₀),
      J.y ∈ st.adm σ₀ (V (k (φ₁ j)) σ₀) ∧ 0 < J.weight none ∧ (u (φ₁ j)).val ∈ simplex σ₀.val ∧
        J.point = X.chart σ₀ (u (φ₁ j)).val ∧ J.image = R (φ₁ j) := by
    have h1 := hσ₀ j
    have h2 : ∃ J : MarkedJoin (fun i : st.faceMarks (σ (φ₁ j)) => X.chart (σ (φ₁ j)) (st.marks i.val).p)
      (fun i : st.faceMarks (σ (φ₁ j)) => (st.marks i.val).q) (V (k (φ₁ j)) (σ (φ₁ j))),
      J.y ∈ st.adm (σ (φ₁ j)) (V (k (φ₁ j)) (σ (φ₁ j))) ∧ 0 < J.weight none ∧
        (u (φ₁ j)).val ∈ simplex (σ (φ₁ j)).val ∧
        J.point = X.chart (σ (φ₁ j)) (u (φ₁ j)).val ∧ J.image = R (φ₁ j) :=
      ⟨J _,hJ _,hw _,hu _,hp _,hi _⟩
    rw [h1] at h2
    exact h2
  choose J' hJ' hw' hu' hp' hi' using key
  have hσ₀S : σ₀.val ∉ st.S := hσ₀ 0 ▸ hσ _
  have B := A.face σ₀ hσ₀S
  obtain ⟨ε,hε,hconv⟩ := B.conv
  obtain ⟨φ₂,hφ₂,s,hs,_⟩ := exists_limitSide st σ₀ hσ₀S B.hull (B.hull_compact hσ₀S)
    (fun y hy => ⟨B.hull_face hσ₀S hy,B.hull_sub hσ₀S hy⟩) (fun j => V (k (φ₁ j)) σ₀) J'
    (fun j => B.adm_sub_hull hσ₀S _ (hJ' j))
    (squeeze_zero_norm (fun j => hconv _ _) (hε.comp (hk.comp hφ₁.tendsto_atTop)))
    (fun j => u (φ₁ j)) hu' hp' hw'
  exact ⟨σ₀,hσ₀S,φ₁ ∘ φ₂,hφ₁.comp hφ₂,fun j => J' (φ₂ j),fun j => hJ' _,fun j => hw' _,
    fun j => hu' _,fun j => hp' _,fun j => hi' _,s.congr fun j => hi' _,hs⟩

set_option maxHeartbeats 1000000 in
/-- Late joined maps do not identify close points. -/
theorem MultiSeq.noncollision {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) {η : ℝ} (hM : st.SecantModel V η)
    (hη : η ≤ 1/4) (hη₀ : st.η₀ ≤ 1/4) (P : ℕ → X → PL.𝔼 N)
    (hP : ∀ᶠ m in atTop, ∀ x, st.RepAt (V m) (P m x) x ∨
      (P m x = st.P x ∧ ∃ ω : X.K.faces, ω.val ∈ st.S ∧ x.val ∈ simplex ω.val))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (u v : ℕ → X) (z : X)
    (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 z))
    (hcol : ∀ i, u i ≠ v i ∧ P (k i) (u i) = P (k i) (v i)) : False := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  have hPk := hk.eventually hP
  have hrare : ∀ (u v : ℕ → X), Tendsto u atTop (𝓝 z) → Tendsto v atTop (𝓝 z) →
      (∀ i, u i ≠ v i ∧ P (k i) (u i) = P (k i) (v i)) →
      ¬ ∃ᶠ i in atTop, st.RepAt (V (k i)) (P (k i) (u i)) (u i) := by
    intro u v hu hv hcol hfr
    have hfr' := (hfr.and_eventually hPk).mono fun i hi =>
      (show (st.RepAt (V (k i)) (P (k i) (u i)) (u i) ∧ st.RepAt (V (k i)) (P (k i) (v i)) (v i)) ∨
        (st.RepAt (V (k i)) (P (k i) (u i)) (u i) ∧
          P (k i) (v i) = st.P (v i) ∧ ∃ ω : X.K.faces, ω.val ∈ st.S ∧ (v i).val ∈ simplex ω.val) from by
        rcases hi.2 (v i) with h | h
        · exact Or.inl ⟨hi.1,h⟩
        · exact Or.inr ⟨hi.1,h⟩)
    rw [frequently_or_distrib] at hfr'
    rcases hfr' with h | h
    · obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop h
      have hφ' := hφ.tendsto_atTop
      obtain ⟨σ,hσ,ψ,hψ,J,hJ,hJw,hJu,hJp,hJi,s,hs⟩ := A.exists_side (k ∘ φ) (hk.comp hφ') (u ∘ φ)
        (fun i => P (k (φ i)) (u (φ i))) (fun i => (h i).1)
      have hψ' := hψ.tendsto_atTop
      obtain ⟨θ,hθ,χ,hχ,K,hK,hKw,hKv,hKp,hKi,t,ht⟩ := A.exists_side (k ∘ φ ∘ ψ)
        (hk.comp (hφ'.comp hψ')) (v ∘ φ ∘ ψ)
        (fun i => P (k (φ (ψ i))) (v (φ (ψ i)))) (fun i => (h (ψ i)).2)
      have hχ' := hχ.tendsto_atTop
      let s' : LimitSide st σ (((u ∘ φ) ∘ ψ) ∘ χ) (fun i => P (k (φ (ψ (χ i)))) (v (φ (ψ (χ i))))) :=
        (s.comp χ hχ').congr fun i => (hcol _).2
      obtain ⟨κ,hκ,hyy,_⟩ := s'.normalize_any t z ((hu.comp hφ').comp (hψ'.comp hχ'))
        ((hv.comp hφ').comp (hψ'.comp hχ'))
      have hκ' := hκ.tendsto_atTop
      have hyy' : t.G.y.val = s'.G.y.val := by rw [hyy]
      choose y hy hyJ using fun j => (hJ (χ (κ j))).2.1
      choose w hw hwK using fun j => (hK (κ j)).2.1
      have hyl : Tendsto y atTop (𝓝 s'.G.y.val) := by
        refine X.tendsto_of_chart σ y _ hy s'.G.y_face ?_
        refine (((X.chart_continuous σ).tendsto _).comp (s'.hy.comp hκ')).congr fun j => ?_
        exact (hs (χ (κ j))).trans (hyJ j).symm
      have hwl : Tendsto w atTop (𝓝 s'.G.y.val) := by
        rw [← hyy']
        refine X.tendsto_of_chart θ w _ hw t.G.y_face ?_
        refine (((X.chart_continuous θ).tendsto _).comp (t.hy.comp hκ')).congr fun j => ?_
        exact (ht (κ j)).trans (hwK j).symm
      exact A.no_near_collision hM hη hη₀ hσ hθ s'.G.y_face (hyy' ▸ t.G.y_face) s'.G.y_adm
        (k ∘ φ ∘ ψ ∘ χ ∘ κ) (hk.comp (hφ'.comp (hψ'.comp (hχ'.comp hκ'))))
        (fun j => J (χ (κ j))) (fun j => K (κ j)) (fun j => hJ _) (fun j => hK _)
        y w hy hw hyJ hwK hyl hwl
        (fun j => hJw _) (fun j => (u (φ (ψ (χ (κ j))))).val) (fun j => (v (φ (ψ (χ (κ j))))).val)
        (fun j => hJu _) (fun j => hKv _) (fun j => hJp _) (fun j => hKp _)
        (fun j he => (hcol _).1 (Subtype.ext he))
        (fun j => by rw [hJi,hKi]; exact (hcol _).2)
    · obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop h
      have hφ' := hφ.tendsto_atTop
      obtain ⟨σ,hσ,ψ,hψ,J,_,_,_,_,_,s,_⟩ := A.exists_side (k ∘ φ) (hk.comp hφ') (u ∘ φ)
        (fun i => P (k (φ i)) (u (φ i))) (fun i => (h i).1)
      have hψ' := hψ.tendsto_atTop
      choose hval ω hω hvω using fun i => (h i).2
      obtain ⟨ω₀,χ,hχ,hω₀⟩ := finite_const_subseq (fun j => ω (ψ j))
      have hχ' := hχ.tendsto_atTop
      refine (s.comp χ hχ').no_processed ω₀ (hω₀ 0 ▸ hω _) (fun j => v (φ (ψ (χ j))))
        (fun j => hω₀ j ▸ hvω _) (fun j => ?_) z ((hu.comp hφ').comp (hψ'.comp hχ'))
        ((hv.comp hφ').comp (hψ'.comp hχ'))
      change st.P (v (φ (ψ (χ j)))) = P (k (φ (ψ (χ j)))) (u (φ (ψ (χ j))))
      rw [(hcol _).2,hval]
  have hu' := not_frequently.mp (hrare u v hu hv hcol)
  have hv' := not_frequently.mp (hrare v u hv hu fun i => ⟨(hcol i).1.symm,(hcol i).2.symm⟩)
  obtain ⟨O,hO,hzO,hinj⟩ := st.P_locInj z
  obtain ⟨i,hc,h1,h2,h3,h4⟩ := (hPk.and (hu'.and (hv'.and
    ((hu.eventually (hO.mem_nhds hzO)).and (hv.eventually (hO.mem_nhds hzO)))))).exists
  have e1 := ((hc (u i)).resolve_left h1).1
  have e2 := ((hc (v i)).resolve_left h2).1
  exact (hcol i).1 (hinj h3 h4 (e1.symm.trans ((hcol i).2.trans e2)))

end SkeletonState
end PL

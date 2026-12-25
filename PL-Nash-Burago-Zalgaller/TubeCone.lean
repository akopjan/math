module

public import TubeStrip

@[expose] public section

/-! The transverse directions of a coface `σ` of `τ` form a closed pointed convex cone,
the same at all interior points of `τ`. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL
variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-- Barycentric coordinates of a face as affine functions of the ambient space. -/
theorem exists_face_coords (X : Polyhedron n) (σ : X.K.faces) :
    ∃ c : σ.val → (PL.𝔼 X.m →ᵃ[ℝ] ℝ),
      (∀ η : Finset (PL.𝔼 X.m), η ⊆ σ.val → ∀ x ∈ simplex η, (∀ i, 0 ≤ c i x) ∧
        ∀ i, i.val ∉ η → c i x = 0) ∧
      (∀ x ∈ simplex σ.val, ∀ w ∈ faceSpan σ.val, (∀ i, 0 ≤ c i (x+w)) → x+w ∈ simplex σ.val) ∧
      (∀ x ∈ simplex σ.val, ∀ η : Finset (PL.𝔼 X.m), η ⊆ σ.val → (∀ i, i.val ∉ η → c i x = 0) →
        x ∈ simplex η) := by
  classical
  obtain ⟨c,h1,h2⟩ := affine_coords (fun i : σ.val => i.val) (X.K.indep σ.property)
  have hr : range (fun i : σ.val => i.val) = (σ.val : Set (PL.𝔼 X.m)) := by ext x; simp
  have hspan : affineSpan ℝ (range fun i : σ.val => i.val) = affineSpan ℝ (simplex σ.val) := by
    rw [hr]; exact (affineSpan_convexHull _).symm
  refine ⟨c,?_,?_,?_⟩
  · intro η hη x hx
    obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull'.mp hx
    let w' : σ.val → ℝ := fun i => if i.val ∈ η then w i.val else 0
    have e1 : ∑ i, w' i = 1 := by
      have := Finset.sum_coe_sort σ.val (fun y => if y ∈ η then w y else 0)
      rw [← hs]
      refine this.trans ?_
      rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hη]
    have e2 : ∑ i, w' i • i.val = x := by
      have := Finset.sum_coe_sort σ.val (fun y => (if y ∈ η then w y else 0) • y)
      rw [← he]
      refine this.trans ?_
      simp only [ite_smul,zero_smul]
      rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hη]
    have e3 (i) : c i x = w' i := by rw [← e2]; exact h1 w' e1 i
    refine ⟨fun i => ?_,fun i hi => ?_⟩
    · rw [e3]; change 0 ≤ if i.val ∈ η then w i.val else 0
      split_ifs with h
      · exact hw _ h
      · exact le_rfl
    · rw [e3]; exact if_neg hi
  · intro x hx w hw h
    have hy : x+w ∈ affineSpan ℝ (range fun i : σ.val => i.val) := by
      rw [hspan,add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction hw (subset_affineSpan ℝ _ hx)
    obtain ⟨e1,e2⟩ := h2 _ hy
    rw [← e2]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h i) e1
      fun i _ => subset_convexHull ℝ _ i.property
  · intro x hx η hη h
    obtain ⟨e1,e2⟩ := h2 x (by rw [hspan]; exact subset_affineSpan ℝ _ hx)
    obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull'.mp hx
    have hpos (i) : 0 ≤ c i x := by
      have e3 : ∑ i : σ.val, w i.val = 1 := (Finset.sum_coe_sort σ.val w).trans hs
      have e4 : ∑ i : σ.val, w i.val • i.val = x := (Finset.sum_coe_sort σ.val fun y => w y • y).trans he
      rw [← e4,h1 (fun i => w i.val) e3 i]
      exact hw _ i.property
    let w' : PL.𝔼 X.m → ℝ := fun y => if hy : y ∈ σ.val then c ⟨y,hy⟩ x else 0
    have hw' (i : σ.val) : w' i.val = c i x := dif_pos i.property
    have hz (y) (hy : y ∈ σ.val) (hyη : y ∉ η) : w' y = 0 := by
      rw [show w' y = c ⟨y,hy⟩ x from hw' ⟨y,hy⟩]; exact h _ hyη
    refine Finset.mem_convexHull'.mpr ⟨w',fun y hy => ?_,?_,?_⟩
    · rw [show w' y = c ⟨y,hη hy⟩ x from hw' ⟨y,hη hy⟩]; exact hpos _
    · rw [Finset.sum_subset hη fun y hy hyη => hz y hy hyη,← Finset.sum_coe_sort σ.val w']
      simpa only [hw'] using e1
    · rw [Finset.sum_subset hη fun y hy hyη => by rw [hz y hy hyη,zero_smul],
        ← Finset.sum_coe_sort σ.val fun y => w' y • y]
      simpa only [hw'] using e2

/-- The cone of transverse directions, and an open set `Q` around the interior of `τ`. -/
structure TubeCone (τ σ : X.K.faces) (K Q : Set (PL.𝔼 n)) : Prop where
  closed : IsClosed K
  convex : Convex ℝ K
  cone : ∀ p ∈ K, ∀ c : ℝ, 0 ≤ c → c • p ∈ K
  perp : ∀ p ∈ K, X.perpLin τ σ p = p
  pointed : ∀ p ∈ K, -p ∈ K → p = 0
  mem : ∀ x ∈ simplex σ.val, X.perp τ σ (X.chart σ x) ∈ K
  isOpen : IsOpen Q
  inner : ∀ x ∈ simplex τ.val, (∀ ω ∈ X.K.faces, ω ⊂ τ.val → x ∉ simplex ω) → X.chart τ x ∈ Q
  axis : ∀ s ∈ Q, s ∈ X.axPlane τ → X.axPt τ s ∈ simplex τ.val
  enter : ∀ B ⊆ Q, IsCompact B → ∃ ρ > 0, ∀ s ∈ B, s ∈ X.axPlane τ → ∀ p ∈ K, ‖p‖ ≤ ρ →
    ∃ x ∈ simplex σ.val, X.chart σ x = X.chart σ (X.axPt τ s)+p

theorem exists_tube_cone (h : τ.val ⊆ σ.val) : ∃ K Q : Set (PL.𝔼 n), TubeCone τ σ K Q := by
  classical
  obtain ⟨c,h1,h2,h3⟩ := exists_face_coords X σ
  have hctr := X.ctr_mem τ
  have hctrσ := simplex_mono h hctr
  -- the coordinates outside `τ` vanish along the plane of `τ`
  have hlin (i : σ.val) (hi : i.val ∉ τ.val) (w) (hw : w ∈ faceSpan τ.val) : (c i).linear w = 0 := by
    rw [faceSpan_eq_span τ.val hctr] at hw
    have h4 : Submodule.span ℝ ((fun x => x-X.ctr τ) '' simplex τ.val) ≤ LinearMap.ker (c i).linear := by
      rw [Submodule.span_le]
      rintro _ ⟨x,hx,rfl⟩
      change (c i).linear (x-X.ctr τ) = 0
      have := (c i).linearMap_vsub x (X.ctr τ)
      rw [vsub_eq_sub,vsub_eq_sub] at this
      rw [this,(h1 _ h x hx).2 i hi,(h1 _ h _ hctr).2 i hi,sub_zero]
    exact h4 hw
  have hadd (i : σ.val) (x w : PL.𝔼 X.m) : c i (x+w) = c i x+(c i).linear w := by
    have := (c i).map_vadd x w
    rw [vadd_eq_add,vadd_eq_add,add_comm w x] at this
    rw [this,add_comm]
  have hax (s : PL.𝔼 n) (i : σ.val) (hi : i.val ∉ τ.val) : c i (X.axPt τ s) = 0 := by
    unfold Polyhedron.axPt
    rw [hadd,(h1 _ h _ hctr).2 i hi,hlin i hi _ (lift_mem _),add_zero]
  have haxs (s : PL.𝔼 n) : X.axPt τ s-X.ctr τ ∈ faceSpan τ.val := by
    unfold Polyhedron.axPt; rw [add_sub_cancel_left]; exact lift_mem _
  let l : σ.val → (PL.𝔼 n →L[ℝ] ℝ) := fun i => (c i).linear.toContinuousLinearMap.comp (X.lift σ)
  have hl (i) (p) : l i p = (c i).linear (X.lift σ p) := rfl
  let K : Set (PL.𝔼 n) := {p | X.perpLin τ σ p = p ∧ X.lin σ (X.lift σ p) = p ∧ ∀ i : σ.val, i.val ∉ τ.val → 0 ≤ l i p}
  let Q : Set (PL.𝔼 n) := {s | ∀ i : σ.val, i.val ∈ τ.val → 0 < c i (X.axPt τ s)}
  have hcc (i) : Continuous fun s => c i (X.axPt τ s) :=
    (c i).continuous_of_finiteDimensional.comp axPt_continuous
  have hcomb (s p) (i) : c i (X.axPt τ s+X.lift σ p) = c i (X.axPt τ s)+l i p := hadd _ _ _
  have hinner : ∀ x ∈ simplex τ.val, (∀ ω ∈ X.K.faces, ω ⊂ τ.val → x ∉ simplex ω) → X.chart τ x ∈ Q := by
    intro x hx hω i hi
    rw [axPt_chart hx]
    have h4 := h1 _ h x hx
    refine lt_of_le_of_ne (h4.1 i) fun h5 => ?_
    have h6 : x ∈ simplex (τ.val.erase i.val) := by
      refine h3 x (simplex_mono h hx) _ ((Finset.erase_subset _ _).trans h) fun j hj => ?_
      by_cases hji : j = i
      · rw [hji]; exact h5.symm
      · exact h4.2 j fun hjτ => hj (Finset.mem_erase.mpr ⟨fun he => hji (Subtype.ext he),hjτ⟩)
    have hne : (τ.val.erase i.val).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he] at h6
      simp [simplex] at h6
    exact hω _ (X.K.down_closed τ.property (Finset.erase_subset _ _) hne) (Finset.erase_ssubset hi) h6
  have hctrQ : ∀ i : σ.val, i.val ∈ τ.val → 0 < c i (X.ctr τ) := by
    have h4 := hinner _ hctr fun ω hω hωτ hx => by
      have := ctr_face (X := X) (τ := τ) (σ := ⟨ω,hω⟩) hx
      exact hωτ.2 this
    intro i hi
    have := h4 i hi
    rwa [axPt_chart hctr] at this
  have hpt (s : PL.𝔼 n) {p : PL.𝔼 n} (hp : p ∈ K) (h4 : ∀ i : σ.val, i.val ∈ τ.val → 0 ≤ c i (X.axPt τ s)+l i p) :
      X.axPt τ s+X.lift σ p ∈ simplex σ.val := by
    have h5 : X.axPt τ s+X.lift σ p = X.ctr τ+((X.axPt τ s-X.ctr τ)+X.lift σ p) := by abel
    rw [h5]
    refine h2 _ hctrσ _ (Submodule.add_mem _ (faceSpan_mono h (haxs s)) (lift_mem _)) fun i => ?_
    rw [← h5,hcomb]
    by_cases hi : i.val ∈ τ.val
    · exact h4 i hi
    · rw [hax s i hi,zero_add]; exact hp.2.2 i hi
  refine ⟨K,Q,{
    closed := ?_
    convex := ?_
    cone := ?_
    perp := fun p hp => hp.1
    pointed := ?_
    mem := ?_
    isOpen := ?_
    inner := hinner
    axis := ?_
    enter := ?_ }⟩
  · have h4 : K = {p | X.perpLin τ σ p = p} ∩ ({p | X.lin σ (X.lift σ p) = p} ∩
        ⋂ i : σ.val, {p | i.val ∉ τ.val → 0 ≤ l i p}) := by
      ext p; simp only [K,mem_inter_iff,mem_setOf_eq,mem_iInter]
    rw [h4]
    refine (isClosed_eq (X.perpLin τ σ).continuous continuous_id).inter
      ((isClosed_eq ((X.lin σ).continuous.comp (X.lift σ).continuous) continuous_id).inter
        (isClosed_iInter fun i => ?_))
    by_cases hi : i.val ∈ τ.val
    · simp [hi]
    · simp only [hi,not_false_eq_true,forall_const]
      exact isClosed_le continuous_const (l i).continuous
  · intro p hp q hq a b ha hb _
    refine ⟨?_,?_,fun i hi => ?_⟩
    · rw [map_add,map_smul,map_smul,hp.1,hq.1]
    · rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,hp.2.1,hq.2.1]
    · rw [map_add,map_smul,map_smul]
      exact add_nonneg (mul_nonneg ha (hp.2.2 i hi)) (mul_nonneg hb (hq.2.2 i hi))
  · intro p hp a ha
    refine ⟨by rw [map_smul,hp.1],by rw [map_smul,map_smul,hp.2.1],fun i hi => ?_⟩
    rw [map_smul]; exact mul_nonneg ha (hp.2.2 i hi)
  · intro p hp hn
    have hz (i : σ.val) (hi : i.val ∉ τ.val) : l i p = 0 := by
      have h4 := hn.2.2 i hi
      rw [map_neg] at h4
      exact le_antisymm (by linarith) (hp.2.2 i hi)
    -- a small multiple stays in `τ`
    obtain ⟨e,h4,he⟩ : ∃ e : ℝ, (∀ i : σ.val, i.val ∈ τ.val → 0 ≤ c i (X.ctr τ)+e*l i p) ∧ 0 < e := by
      have h5 : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i : σ.val, i.val ∈ τ.val → 0 ≤ c i (X.ctr τ)+e*l i p := by
        refine eventually_all.mpr fun i => ?_
        by_cases hi : i.val ∈ τ.val
        · have h6 : Continuous fun e : ℝ => c i (X.ctr τ)+e*l i p := by fun_prop
          have h7 := (h6.tendsto 0).eventually_const_lt (u := 0) (by simpa using hctrQ i hi)
          exact (h7.filter_mono nhdsWithin_le_nhds).mono fun e he _ => he.le
        · exact Eventually.of_forall fun _ h => (hi h).elim
      exact (h5.and self_mem_nhdsWithin).exists
    have hep : e • p ∈ K :=
      ⟨by rw [map_smul,hp.1],by rw [map_smul,map_smul,hp.2.1],fun i hi => by
        rw [map_smul,hz i hi,smul_zero]⟩
    have hc0 : X.axPt τ (X.chart τ (X.ctr τ)) = X.ctr τ := axPt_chart hctr
    have h5 := hpt (X.chart τ (X.ctr τ)) hep fun i hi => by
      rw [hc0,map_smul]; exact h4 i hi
    rw [hc0] at h5
    have h6 := h3 _ h5 τ.val h fun i hi => by
      have := hcomb (X.chart τ (X.ctr τ)) (e • p) i
      rw [hc0] at this
      rw [this,(h1 _ h _ hctr).2 i hi,map_smul,hz i hi,smul_zero,add_zero]
    have h7 : X.lift σ (e • p) ∈ faceSpan τ.val := by
      have := sub_mem_faceSpan h6 hctr
      rwa [add_sub_cancel_left] at this
    have h8 := perpLin_of_mem (lin_mem_axSub (σ := σ) h7)
    rw [hep.2.1,hep.1] at h8
    exact (smul_eq_zero.mp h8).resolve_left he.ne'
  · intro x hx
    set s := X.foot τ σ (X.chart σ x) with hs
    have h4 := tube_point (τ := τ) h (X.chart σ x)
    rw [← hs] at h4
    have h5 : x-X.axPt τ s ∈ faceSpan σ.val := by
      have h6 : x-X.axPt τ s = (x-X.ctr τ)-(X.axPt τ s-X.ctr τ) := by abel
      rw [h6]
      exact Submodule.sub_mem _ (sub_mem_faceSpan hx hctrσ) (faceSpan_mono h (haxs s))
    have h6 : X.perp τ σ (X.chart σ x) = X.lin σ (x-X.axPt τ s) := by
      rw [X.lin_sub]
      conv_rhs => rw [← h4]
      rw [add_sub_cancel_left]
    refine ⟨perp_perpLin _,by rw [h6,lift_lin h5],fun i hi => ?_⟩
    rw [hl,h6,lift_lin h5]
    have h7 := hadd i (X.axPt τ s) (x-X.axPt τ s)
    rw [add_sub_cancel,hax s i hi,zero_add] at h7
    rw [← h7]
    exact (h1 _ (Finset.Subset.refl _) x hx).1 i
  · have h4 : Q = ⋂ i : σ.val, {s | i.val ∈ τ.val → 0 < c i (X.axPt τ s)} := by
      ext s; simp only [Q,mem_setOf_eq,mem_iInter]
    rw [h4]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : i.val ∈ τ.val
    · simp only [hi,forall_const]
      exact isOpen_lt continuous_const (hcc i)
    · simp [hi]
  · intro s hs hsp
    have h4 : X.axPt τ s ∈ simplex σ.val := by
      have h5 : X.axPt τ s = X.ctr τ+(X.axPt τ s-X.ctr τ) := by abel
      rw [h5]
      refine h2 _ hctrσ _ (faceSpan_mono h (haxs s)) fun i => ?_
      rw [← h5]
      by_cases hi : i.val ∈ τ.val
      · exact (hs i hi).le
      · exact (hax s i hi).ge
    exact h3 _ h4 τ.val h fun i hi => hax s i hi
  · intro B hBQ hB
    have h4 (i : σ.val) : ∃ m : ℝ, 0 < m ∧ (i.val ∈ τ.val → ∀ s ∈ B, m ≤ c i (X.axPt τ s)) := by
      by_cases hi : i.val ∈ τ.val
      · obtain ⟨m,hm,h5⟩ := hB.exists_forall_le' (hcc i).continuousOn (a := 0) fun s hs => hBQ hs i hi
        exact ⟨m,hm,fun _ => h5⟩
      · exact ⟨1,one_pos,fun h => (hi h).elim⟩
    choose m hm h4 using h4
    obtain ⟨ρ,hρ,h5⟩ := finite_pos_lower (fun i => m i/(‖l i‖+1)) fun i => div_pos (hm i) (by positivity)
    refine ⟨ρ,hρ,fun s hs _ p hp hpρ => ⟨X.axPt τ s+X.lift σ p,hpt s hp fun i hi => ?_,?_⟩⟩
    · have h6 := (le_div_iff₀ (by positivity)).mp (h5 i)
      have h7 := (l i).le_opNorm p
      rw [Real.norm_eq_abs] at h7
      have h8 := neg_abs_le (l i p)
      have h9 := mul_le_mul_of_nonneg_left hpρ (norm_nonneg (l i))
      have h10 := h4 i hi s hs
      nlinarith
    · rw [X.chart_add,hp.2.1]

end PL

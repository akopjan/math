module

public import ExteriorNoncollision

@[expose] public section

/-! Normalization (29) of two limiting joins in two arbitrary unprocessed
faces. In contrast to `MaximalLimitSide` no face has to be maximal: both joins
are restricted to the common face of the two simplices. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators
namespace PL

variable {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}

/-- Two faces with a common point meet in a face. -/
theorem Polyhedron.exists_inter_face (X : Polyhedron n) (σ θ : X.K.faces) (x : PL.𝔼 X.m)
    (hx : x ∈ simplex σ.val) (hy : x ∈ simplex θ.val) :
    ∃ ρ : X.K.faces, ρ.val ⊆ σ.val ∧ ρ.val ⊆ θ.val ∧
      ∀ y, y ∈ simplex σ.val → y ∈ simplex θ.val → y ∈ simplex ρ.val := by
  classical
  have h (y) (h1 : y ∈ simplex σ.val) (h2 : y ∈ simplex θ.val) :
      y ∈ simplex (σ.val ∩ θ.val) := by
    unfold simplex
    rw [Finset.coe_inter]
    exact X.K.inter_subset_convexHull σ.property θ.property ⟨h1,h2⟩
  have hne : (σ.val ∩ θ.val).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,h x hx hy⟩)
  exact ⟨⟨_,X.K.down_closed σ.property Finset.inter_subset_left hne⟩,Finset.inter_subset_left,
    Finset.inter_subset_right,h⟩

theorem simplex_mono {m : ℕ} {ρ σ : Finset (PL.𝔼 m)} (h : ρ ⊆ σ) : simplex ρ ⊆ simplex σ :=
  convexHull_mono (Finset.coe_subset.mpr h)

/-- Distances in the chart of a face and of a larger face agree. -/
theorem Polyhedron.chart_dist_sub (X : Polyhedron n) {ρ σ : X.K.faces} (h : ρ.val ⊆ σ.val)
    {x y : PL.𝔼 X.m} (hx : x ∈ simplex ρ.val) (hy : y ∈ simplex ρ.val) :
    ‖X.chart ρ x-X.chart ρ y‖ = ‖X.chart σ x-X.chart σ y‖ := by
  rw [← dist_eq_norm,← dist_eq_norm]
  exact X.compatible ρ σ x ⟨hx,simplex_mono h hx⟩ y ⟨hy,simplex_mono h hy⟩

theorem SkeletonState.contactDefect_restrict (st : SkeletonState X N axis) {ρ σ : X.K.faces}
    (hρ : ρ.val ∉ st.S) (hσ : σ.val ∉ st.S) (h : ρ.val ⊆ σ.val) {x : PL.𝔼 X.m}
    (hx : x ∈ simplex ρ.val) (h1 : X.chart ρ x ∈ st.extDom ρ) (h2 : X.chart σ x ∈ st.extDom σ)
    (mk : SkeletonMark X N) (hp : mk.p ∈ simplex ρ.val) :
    contactDefect X ρ (st.extMap ρ) mk (X.chart ρ x) =
      contactDefect X σ (st.extMap σ) mk (X.chart σ x) := by
  unfold contactDefect
  rw [st.extMap_compat ρ σ hρ hσ x hx (simplex_mono h hx) h1 h2,dist_eq_norm (X.chart ρ x),
    dist_eq_norm (X.chart σ x),X.chart_dist_sub h hx hp]

namespace OldActiveConfig
variable {st : SkeletonState X N axis} {σ θ : X.K.faces} {ι κ : Type*}

/-- Restriction of a configuration to a subface containing its points. -/
def restrict (G : OldActiveConfig st σ ι) (ρ : X.K.faces) (hsub : ρ.val ⊆ σ.val)
    (hy : G.y.val ∈ simplex ρ.val) (f : κ → ι)
    (hp : ∀ k, (st.marks (G.idx (f k))).p ∈ simplex ρ.val) : OldActiveConfig st ρ κ where
  unprocessed := fun h => st.extAdm_disjoint_S σ G.unprocessed _ G.y_face G.y_adm ρ.val h hy
  y := G.y
  y_face := hy
  y_adm := (st.adm_face_trace σ ρ G.unprocessed hsub _ hy).mp G.y_adm
  idx := fun k => G.idx (f k)
  mark_face := hp
  mark_active := fun k => by
    have hρ : ρ.val ∉ st.S :=
      fun h => st.extAdm_disjoint_S σ G.unprocessed _ G.y_face G.y_adm ρ.val h hy
    rw [st.contactDefect_restrict hρ G.unprocessed hsub hy
      (st.extAdm_sub ρ hρ ((st.adm_face_trace σ ρ G.unprocessed hsub _ hy).mp G.y_adm))
      (st.extAdm_sub σ G.unprocessed G.y_adm) _ (hp k)]
    exact G.mark_active (f k)

variable [Fintype ι] [Fintype κ]

/-- A join of positive mass over a point of a subface is a join in the
subface. -/
theorem exists_restrict (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) (hr : 0 < r) (ρ : X.K.faces) (hsub : ρ.val ⊆ σ.val)
    (hx : G.point r a ∈ simplex ρ.val) :
    ∃ (J : Finset ι) (K : OldActiveConfig st ρ J), K.y = G.y ∧
      JoinSide.Valid r (fun k : J => a k.val) ∧ K.point r (fun k : J => a k.val) = G.point r a := by
  classical
  let p' : Option ι → PL.𝔼 X.m := fun i => i.elim G.y.val G.p
  let w : Option ι → ℝ := fun i => i.elim r a
  have hw : ∑ i,w i = 1 := by rw [Fintype.sum_option]; exact hv.2.2
  have hn (i : Option ι) : 0 ≤ w i := by cases i with
    | none => exact hv.1
    | some i => exact hv.2.1 i
  have hp (i : Option ι) : p' i ∈ simplex σ.val := by cases i with
    | none => exact G.y_face
    | some i => exact G.mark_face i
  have hface := positive_weight_mem_face σ.val ρ.val (X.K.indep σ.property) hsub p' w hn hw hp
    (by simpa [p',w,Fintype.sum_option,point,simplex] using hx)
  let J := Finset.univ.filter fun i : ι => 0 < a i
  have hz (i) (hi : i ∉ J) : a i = 0 := by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hv.2.1 i) (Ne.symm hne)⟩)
  let K := G.restrict ρ hsub (hface none hr) (fun k : J => k.val)
    (fun k => hface (some k.val) (Finset.mem_filter.mp k.property).2)
  refine ⟨J,K,rfl,⟨hv.1,fun k => hv.2.1 _,?_⟩,?_⟩
  · have h := sum_restrict_support J a hz
    rw [h]; exact hv.2.2
  · have h := sum_restrict_support J (fun i => a i • G.p i) (fun i hi => by simp only [hz i hi,zero_smul])
    change r • G.y.val+∑ k : J,a k.val • G.p k.val = _
    rw [h]; rfl

/-- Exact old source uniqueness for two arbitrary unprocessed faces. -/
theorem source_unique (G : OldActiveConfig st σ ι) (H : OldActiveConfig st θ κ)
    (r : ℝ) (a : ι → ℝ) (s : ℝ) (b : κ → ℝ)
    (ha : JoinSide.Valid r a) (hb : JoinSide.Valid s b) (hr : 0 < r)
    (he : G.point r a = H.point s b) : r = s ∧ G.y = H.y := by
  have hs : 0 < s := by
    by_contra hn
    have hs0 : s = 0 := le_antisymm (le_of_not_gt hn) hb.1
    subst s
    obtain ⟨ω,hω,hw⟩ := H.zero_processed b hb
    exact G.positive_outside r a ha hr ω hω (he.symm ▸ hw)
  obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face σ θ (G.point r a) (G.point_mem r a ha)
    (he ▸ H.point_mem s b hb)
  have hx := h3 _ (G.point_mem r a ha) (he ▸ H.point_mem s b hb)
  obtain ⟨J,K,hy,hv,hp⟩ := G.exists_restrict r a ha hr ρ h1 hx
  obtain ⟨J',K',hy',hv',hp'⟩ := H.exists_restrict s b hb hs ρ h2 (he ▸ hx)
  obtain ⟨h4,h5⟩ := K.sameFace_unique K' r _ s _ hv hv' hr (by rw [hp,hp',he])
  exact ⟨h4,by rw [← hy,← hy',h5]⟩

/-- Sequential normalization without maximality of a face. -/
theorem normalized_sequence_any (G : OldActiveConfig st σ ι) (H : OldActiveConfig st θ κ)
    (x₀ : X) (y z : ℕ → PL.𝔼 X.m) (Y Z : ℕ → PL.𝔼 N)
    (ρ s : ℕ → ℝ) (a : ℕ → ι → ℝ) (b : ℕ → κ → ℝ)
    (r t : ℝ) (a₀ : ι → ℝ) (b₀ : κ → ℝ)
    (hy : Tendsto y atTop (𝓝 G.y.val)) (hz : Tendsto z atTop (𝓝 H.y.val))
    (hY : Tendsto Y atTop (𝓝 G.Y)) (hZ : Tendsto Z atTop (𝓝 H.Y))
    (hρ : Tendsto ρ atTop (𝓝 r)) (ht : Tendsto (fun n => s n / ρ n) atTop (𝓝 t))
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i)))
    (hb : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)))
    (hpos : ∀ n, 0 < ρ n)
    (hva : ∀ n, JoinSide.Valid (ρ n) (a n)) (hvb : ∀ n, JoinSide.Valid (s n) (b n))
    (hx : Tendsto (fun n => ρ n • y n + ∑ i, a n i • G.p i) atTop (𝓝 x₀.val))
    (hx' : Tendsto (fun n => s n • z n + ∑ j, b n j • H.p j) atTop (𝓝 x₀.val))
    (he : ∀ n, ρ n • Y n + ∑ i, a n i • G.q i =
      s n • Z n + ∑ j, b n j • H.q j) :
    t = 1 ∧ G.y = H.y := by
  obtain ⟨U,hU,hlocal⟩ := G.local_ambientImage H x₀
  have hhom (n : ℕ) : ρ n • homLift (Y n) + ∑ i,a n i • G.side.q i =
      s n • homLift (Z n) + ∑ i,b n i • H.side.q i := by
    change ρ n • homLift (Y n) + ∑ i,a n i • homLift (G.q i) =
      s n • homLift (Z n) + ∑ i,b n i • homLift (H.q i)
    rw [← homLift_sum _ _ _ _ (hva n),← homLift_sum _ _ _ _ (hvb n),he n]
  obtain ⟨ht',hy'⟩ := normalization_sequence_on G.side H.side (homMass N)
    (fun _ => rfl) (fun _ => rfl) rfl rfl x₀.val (ambientImage st) U hU hlocal
    G.ambientImage_point H.ambientImage_point
    (fun r a s b ha hb hr he => by
      obtain ⟨hm,hy⟩ := G.source_unique H r a s b ha hb hr he
      exact ⟨hm,congrArg Subtype.val hy⟩)
    y z (homLift ∘ Y) (homLift ∘ Z) ρ s a b r t a₀ b₀ hy hz
    (homLift_continuous.continuousAt.tendsto.comp hY)
    (homLift_continuous.continuousAt.tendsto.comp hZ)
    hρ ht ha hb hpos hva hvb hx hx' hhom
  exact ⟨ht',Subtype.ext hy'⟩

end OldActiveConfig

namespace LimitSide
variable {st : SkeletonState X N axis} {θ σ : X.K.faces}

/-- Two limiting sides with equal values have the same limiting exterior
point, in the common realization, and asymptotically equal masses. -/
theorem normalize_any {x x' : ℕ → X} {R : ℕ → PL.𝔼 N}
    (s : LimitSide st σ x R) (t : LimitSide st θ x' R)
    (z : X) (hx : Tendsto x atTop (𝓝 z)) (hx' : Tendsto x' atTop (𝓝 z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ s.G.y = t.G.y ∧
      Tendsto (fun j => t.ρ (φ j)/s.ρ (φ j)) atTop (𝓝 1) := by
  have key {σ θ : X.K.faces} {x x' : ℕ → X} {R : ℕ → PL.𝔼 N}
      (s : LimitSide st σ x R) (t : LimitSide st θ x' R)
      (hx : Tendsto x atTop (𝓝 z)) (hx' : Tendsto x' atTop (𝓝 z))
      (hle : ∀ j, t.ρ j ≤ s.ρ j) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ s.G.y = t.G.y ∧
        Tendsto (fun j => t.ρ (φ j)/s.ρ (φ j)) atTop (𝓝 1) := by
    have hmem (j) : t.ρ j/s.ρ j ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (t.pos j).le (s.pos j).le,(div_le_one (s.pos j)).mpr (hle j)⟩
    obtain ⟨c,_,φ,hφ,hc⟩ := isCompact_Icc.tendsto_subseq hmem
    have hφ' := hφ.tendsto_atTop
    have hval := continuous_subtypeVal (p := fun v => v ∈ X.K.space)
    obtain ⟨h2,h3⟩ := s.G.normalized_sequence_any t.G z (s.y ∘ φ) (t.y ∘ φ)
      (s.Y ∘ φ) (t.Y ∘ φ) (s.ρ ∘ φ) (t.ρ ∘ φ) (s.a ∘ φ) (t.a ∘ φ) s.r c s.a₀ t.a₀
      (s.hy.comp hφ') (t.hy.comp hφ') (s.hY.comp hφ') (t.hY.comp hφ') (s.hρ.comp hφ') hc
      (fun i => (s.ha i).comp hφ') (fun i => (t.ha i).comp hφ') (fun j => s.pos _)
      (fun j => s.valid _) (fun j => t.valid _)
      (by
        have h := (hval.continuousAt.tendsto.comp hx).comp hφ'
        exact h.congr fun j => (s.src (φ j)).symm)
      (by
        have h := (hval.continuousAt.tendsto.comp hx').comp hφ'
        exact h.congr fun j => (t.src (φ j)).symm)
      (fun j => (s.tgt (φ j)).trans (t.tgt (φ j)).symm)
    exact ⟨φ,hφ,h3,h2 ▸ hc⟩
  have hf : (∃ᶠ j in atTop, t.ρ j ≤ s.ρ j) ∨ (∃ᶠ j in atTop, s.ρ j ≤ t.ρ j) := by
    rw [← frequently_or_distrib]
    exact (Eventually.of_forall fun j => le_total _ _).frequently
  rcases hf with hf | hf
  · obtain ⟨φ,hφ,hle⟩ := extraction_of_frequently_atTop hf
    obtain ⟨ψ,hψ,h2,h3⟩ := key (s.comp φ hφ.tendsto_atTop) (t.comp φ hφ.tendsto_atTop)
      (hx.comp hφ.tendsto_atTop) (hx'.comp hφ.tendsto_atTop) hle
    exact ⟨φ ∘ ψ,hφ.comp hψ,h2,h3⟩
  · obtain ⟨φ,hφ,hle⟩ := extraction_of_frequently_atTop hf
    obtain ⟨ψ,hψ,h2,h3⟩ := key (t.comp φ hφ.tendsto_atTop) (s.comp φ hφ.tendsto_atTop)
      (hx'.comp hφ.tendsto_atTop) (hx.comp hφ.tendsto_atTop) hle
    refine ⟨φ ∘ ψ,hφ.comp hψ,h2.symm,?_⟩
    have h := h3.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr fun j => ?_
    rw [inv_div]
    rfl

end LimitSide
end PL

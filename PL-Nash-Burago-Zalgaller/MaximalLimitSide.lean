module

public import CommonActiveInverse
public import ActiveListExtraction
public import FaceBoundary

@[expose] public section

/-! Limits of joined representations of a sequence of points in one
unprocessed face, and comparison of two such limits. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators
namespace PL

variable {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}

/-- A sequence of points and values represented by joins with a fixed
list of marks, all of them exact contacts in the limit. -/
structure LimitSide (st : SkeletonState X N axis) (θ : X.K.faces)
    (x : ℕ → X) (R : ℕ → PL.𝔼 N) where
  I : Type
  fintype : Fintype I
  G : OldActiveConfig st θ I
  y : ℕ → PL.𝔼 X.m
  Y : ℕ → PL.𝔼 N
  ρ : ℕ → ℝ
  a : ℕ → I → ℝ
  r : ℝ
  a₀ : I → ℝ
  hy : Tendsto y atTop (𝓝 G.y.val)
  hY : Tendsto Y atTop (𝓝 G.Y)
  hρ : Tendsto ρ atTop (𝓝 r)
  ha : ∀ i, Tendsto (fun j => a j i) atTop (𝓝 (a₀ i))
  pos : ∀ j, 0 < ρ j
  valid : ∀ j, JoinSide.Valid (ρ j) (a j)
  src : ∀ j, ρ j • y j+∑ i,a j i • G.p i = (x j).val
  tgt : ∀ j, ρ j • Y j+∑ i,a j i • G.q i = R j

attribute [instance] LimitSide.fintype

namespace LimitSide
variable {st : SkeletonState X N axis} {θ σ : X.K.faces}

def comp {x : ℕ → X} {R : ℕ → PL.𝔼 N} (s : LimitSide st θ x R) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) : LimitSide st θ (x ∘ φ) (R ∘ φ) :=
  { I := s.I, fintype := s.fintype, G := s.G, y := s.y ∘ φ, Y := s.Y ∘ φ, ρ := s.ρ ∘ φ,
    a := s.a ∘ φ, r := s.r, a₀ := s.a₀, hy := s.hy.comp hφ, hY := s.hY.comp hφ,
    hρ := s.hρ.comp hφ, ha := fun i => (s.ha i).comp hφ, pos := fun j => s.pos (φ j),
    valid := fun j => s.valid (φ j), src := fun j => s.src (φ j), tgt := fun j => s.tgt (φ j) }

/-- Two limiting sides with equal values, the first of the larger mass,
belong to the same face, exterior point and have asymptotically equal
masses, provided one of the faces is maximal and minimal unprocessed. -/
theorem normalize {x x' : ℕ → X} {R : ℕ → PL.𝔼 N}
    (s : LimitSide st σ x R) (t : LimitSide st θ x' R)
    (hmax : (∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
        (∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) ∨
        (∀ ω, ω ⊂ θ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
        (∀ ω ∈ X.K.faces, θ.val ⊆ ω → ω = θ.val))
    (z : X) (hx : Tendsto x atTop (𝓝 z)) (hx' : Tendsto x' atTop (𝓝 z))
    (hle : ∀ j, t.ρ j ≤ s.ρ j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ σ = θ ∧ s.G.y = t.G.y ∧
      Tendsto (fun j => t.ρ (φ j)/s.ρ (φ j)) atTop (𝓝 1) := by
  have hmem (j) : t.ρ j/s.ρ j ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (t.pos j).le (s.pos j).le,(div_le_one (s.pos j)).mpr (hle j)⟩
  obtain ⟨c,_,φ,hφ,hc⟩ := isCompact_Icc.tendsto_subseq hmem
  have hφ' := hφ.tendsto_atTop
  have hval := continuous_subtypeVal (p := fun v => v ∈ X.K.space)
  obtain ⟨h1,h2,h3⟩ := s.G.normalized_sequence t.G hmax z (s.y ∘ φ) (t.y ∘ φ)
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
  exact ⟨φ,hφ,h1,h3,h2 ▸ hc⟩

end LimitSide

/-- Positive-mass joins over a compact part of an exterior domain have a
subsequence with a fixed list of limiting exact contacts. -/
theorem exists_limitSide (st : SkeletonState X N axis) (θ : X.K.faces) (hθ : θ.val ∉ st.S)
    (K : Set (PL.𝔼 n)) (hK : IsCompact K)
    (hKs : ∀ y ∈ K, y ∈ X.chart θ '' simplex θ.val ∧ y ∈ st.extDom θ)
    (V : ℕ → PL.𝔼 n → PL.𝔼 N)
    (J : ∀ j, MarkedJoin (fun i : st.faceMarks θ => X.chart θ (st.marks i.val).p)
      (fun i : st.faceMarks θ => (st.marks i.val).q) (V j))
    (hJK : ∀ j, (J j).y ∈ K)
    (hV : Tendsto (fun j => V j (J j).y-st.extMap θ (J j).y) atTop (𝓝 0))
    (x : ℕ → X) (hx : ∀ j, (x j).val ∈ simplex θ.val)
    (hp : ∀ j, (J j).point = X.chart θ (x j).val) (hw : ∀ j, 0 < (J j).weight none) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ s : LimitSide st θ (x ∘ φ) (fun j => (J (φ j)).image),
        (∀ j, X.chart θ (s.y j) = (J (φ j)).y) ∧ ∀ j, s.ρ j = (J (φ j)).weight none := by
  classical
  let ι := st.faceMarks θ
  let F := st.extMap θ
  obtain ⟨S,φ₁,hφ₁,hS⟩ := finite_const_subseq
    (fun j => (Finset.univ.filter fun i : ι => 0 < (J j).weight (some i)))
  have hSmem (j) (i : ι) : i ∈ S ↔ 0 < (J (φ₁ j)).weight (some i) := by
    rw [← hS j]; simp
  choose y' hy' hyJ using fun j => (hKs _ (hJK (φ₁ j))).1
  have hsc : IsCompact (simplex θ.val) := θ.val.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨y₁,hy₁,φ₂,hφ₂,hylim⟩ := hsc.tendsto_subseq hy'
  have hwc : IsCompact (Set.univ.pi fun _ : Option ι => Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨w₀,_,φ₃,hφ₃,hwlim⟩ := hwc.tendsto_subseq
    (x := fun j => (J (φ₁ (φ₂ j))).weight) (fun j i _ => ⟨(J _).nonneg i,by
      rw [← (J (φ₁ (φ₂ j))).total]
      exact Finset.single_le_sum (fun i _ => (J _).nonneg i) (Finset.mem_univ i)⟩)
  let ψ := φ₂ ∘ φ₃
  have hψ : StrictMono ψ := hφ₂.comp hφ₃
  let φ := φ₁ ∘ ψ
  have hφ : StrictMono φ := hφ₁.comp hψ
  have hylim' : Tendsto (y' ∘ ψ) atTop (𝓝 y₁) := hylim.comp hφ₃.tendsto_atTop
  let y₀ := X.chart θ y₁
  have hchart : Continuous (X.chart θ) := (X.chart θ).continuous_of_finiteDimensional
  have hJy (j) : X.chart θ (y' (ψ j)) = (J (φ j)).y := hyJ (ψ j)
  have hJlim : Tendsto (fun j => (J (φ j)).y) atTop (𝓝 y₀) := by
    exact (hchart.continuousAt.tendsto.comp hylim').congr hJy
  have hy₀K : y₀ ∈ K := hK.isClosed.mem_of_tendsto hJlim (Eventually.of_forall fun j => hJK _)
  have hdom := (hKs _ hy₀K).2
  obtain ⟨c,hc,_,hshort⟩ := st.extMap_strict_short θ hθ
  have hFc : ContinuousOn F K :=
    (show LipschitzOnWith (⟨c,hc⟩ : NNReal) F K from
      LipschitzOnWith.of_dist_le_mul (fun a ha b hb => hshort a (hKs a ha).2 b (hKs b hb).2)).continuousOn
  have hFlim : Tendsto (fun j => F (J (φ j)).y) atTop (𝓝 (F y₀)) :=
    (hFc y₀ hy₀K).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hJlim,Eventually.of_forall fun j => hJK _⟩)
  have hVlim : Tendsto (fun j => V (φ j) (J (φ j)).y) atTop (𝓝 (F y₀)) := by
    have h := (hV.comp hφ.tendsto_atTop).add hFlim
    rw [zero_add] at h
    exact h.congr fun j => sub_add_cancel _ _
  have hle (i : ι) : ‖F y₀-(st.marks i.val).q‖ ≤ ‖y₀-X.chart θ (st.marks i.val).p‖ :=
    le_of_tendsto_of_tendsto (hVlim.sub_const _).norm (hJlim.sub_const _).norm
      (Eventually.of_forall fun j => (J (φ j)).admissible i)
  have hadm : y₀ ∈ st.extAdm θ := by
    rw [st.extAdm_eq θ hθ]
    refine ⟨hdom,mem_image_of_mem _ hy₁,fun i hi => ?_⟩
    have h := hle ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    unfold contactDefect
    rw [dist_eq_norm,dist_eq_norm]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have hcon (i : S) : contactDefect X θ F (st.marks i.val.val) y₀ = 0 := by
    have h1 := (hVlim.sub_const (st.marks i.val.val).q).norm
    have h2 := (hJlim.sub_const (X.chart θ (st.marks i.val.val).p)).norm
    have h := tendsto_nhds_unique h1 (h2.congr fun j =>
      ((J (φ j)).contact i.val ((hSmem (ψ j) i.val).mp i.property)).symm)
    unfold contactDefect
    rw [dist_eq_norm,dist_eq_norm,h]
    ring
  let G : OldActiveConfig st θ S := {
    unprocessed := hθ
    y := ⟨y₁,X.K.convexHull_subset_space θ.property hy₁⟩
    y_face := hy₁
    y_adm := hadm
    idx := fun i => i.val.val
    mark_face := fun i => st.faceMarks_mem θ i.val
    mark_active := hcon }
  let a (j : ℕ) (i : S) : ℝ := (J (φ j)).weight (some i.val)
  have hz (j) (i : ι) (hi : i ∉ S) : (J (φ j)).weight (some i) = 0 := by
    by_contra hne
    exact hi ((hSmem (ψ j) i).mpr (lt_of_le_of_ne ((J (φ j)).nonneg _) (Ne.symm hne)))
  have hsum {M : Type} [AddCommGroup M] [Module ℝ M] (j) (v : ι → M) :
      ∑ i : S,a j i • v i.val = ∑ i,(J (φ j)).weight (some i) • v i :=
    sum_restrict_support S (fun i => (J (φ j)).weight (some i) • v i)
      (fun i hi => by rw [hz j i hi,zero_smul])
  have hvalid (j) : JoinSide.Valid ((J (φ j)).weight none) (a j) := by
    refine ⟨(J (φ j)).nonneg _,fun i => (J (φ j)).nonneg _,?_⟩
    have h := hsum j (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at h
    rw [h,← Fintype.sum_option]
    exact (J (φ j)).total
  let s : LimitSide st θ (x ∘ φ) (fun j => (J (φ j)).image) := {
    I := S
    fintype := inferInstance
    G := G
    y := y' ∘ ψ
    Y := fun j => V (φ j) (J (φ j)).y
    ρ := fun j => (J (φ j)).weight none
    a := a
    r := w₀ none
    a₀ := fun i => w₀ (some i.val)
    hy := hylim'
    hY := hVlim
    hρ := (tendsto_pi_nhds.mp hwlim) none
    ha := fun i => (tendsto_pi_nhds.mp hwlim) (some i.val)
    pos := fun j => hw _
    valid := hvalid
    src := fun j => by
      let p' : Option S → PL.𝔼 X.m := fun i => i.elim (y' (ψ j)) G.p
      let w : Option S → ℝ := fun i => i.elim ((J (φ j)).weight none) (a j)
      have hws : ∑ i,w i = 1 := by rw [Fintype.sum_option]; exact (hvalid j).2.2
      have hmem : (J (φ j)).weight none • y' (ψ j)+∑ i,a j i • G.p i ∈ simplex θ.val := by
        have h := (convex_convexHull ℝ (θ.val : Set (PL.𝔼 X.m))).sum_mem (t := Finset.univ)
          (w := w) (z := p')
          (fun i _ => by
            cases i with
            | none => exact (hvalid j).1
            | some i => exact (hvalid j).2.1 i) hws
          (fun i _ => by
            cases i with
            | none => exact hy' _
            | some i => exact G.mark_face i)
        simpa [p',w,Fintype.sum_option,simplex] using h
      apply X.faithful θ hmem (hx _)
      have h := Finset.map_affineCombination (s := Finset.univ) p' w hws (X.chart θ)
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hws,
        Finset.affineCombination_eq_linear_combination _ _ _ hws] at h
      simp only [Fintype.sum_option,Function.comp_apply] at h
      refine h.trans ?_
      rw [← hp (φ j)]
      change (J (φ j)).weight none • X.chart θ (y' (ψ j))+
        ∑ i : S,a j i • X.chart θ (st.marks i.val.val).p = _
      rw [hJy,hsum j (fun i => X.chart θ (st.marks i.val).p)]
      simp only [MarkedJoin.point,barycenter,Fintype.sum_option]
      rfl
    tgt := fun j => by
      change (J (φ j)).weight none • V (φ j) (J (φ j)).y+
        ∑ i : S,a j i • (st.marks i.val.val).q = _
      rw [hsum j (fun i => (st.marks i.val).q)]
      simp only [MarkedJoin.image,barycenter,Fintype.sum_option]
      rfl }
  exact ⟨φ,hφ,s,hJy,fun _ => rfl⟩

/-- A positive-mass limiting side cannot collide with points of one
fixed processed face. -/
theorem LimitSide.no_processed {st : SkeletonState X N axis} {σ : X.K.faces}
    {x : ℕ → X} {R : ℕ → PL.𝔼 N} (s : LimitSide st σ x R)
    (ω : X.K.faces) (hω : ω.val ∈ st.S) (v : ℕ → X) (hv : ∀ j, (v j).val ∈ simplex ω.val)
    (hR : ∀ j, st.P (v j) = R j) (z : X)
    (hx : Tendsto x atTop (𝓝 z)) (hvz : Tendsto v atTop (𝓝 z)) : False := by
  classical
  obtain ⟨V,hVω,hV⟩ := finite_face_cut_vertices X ω st.S_hyperplanes
  choose η hηV hvη hsign using fun j => hV _ (hv j)
  obtain ⟨η₀,φ₁,hφ₁,hη₀⟩ := finite_const_subseq (A := {η : Finset (PL.𝔼 X.m) // η ⊆ V})
    (fun j => ⟨η j,hηV j⟩)
  let e := η₀.val
  have hηe (j) : η (φ₁ j) = e := congrArg Subtype.val (hη₀ j)
  have hev (j) : (v (φ₁ j)).val ∈ simplex e := hηe j ▸ hvη (φ₁ j)
  have hes : ∀ h ∈ st.S_hyperplanes, (∀ y ∈ simplex e, h y ≤ 0) ∨ (∀ y ∈ simplex e, 0 ≤ h y) :=
    hηe 0 ▸ hsign (φ₁ 0)
  have hesub : simplex e ⊆ simplex ω.val :=
    convexHull_min ((Finset.coe_subset.mpr η₀.property).trans hVω) (convex_convexHull ℝ _)
  let sg : st.S_hyperplanes → Bool := fun h => decide (∀ y ∈ simplex e, h.1 y ≤ 0)
  have hcell : simplex e ⊆ {y ∈ simplex ω.val |
      ∀ h : st.S_hyperplanes, if sg h then h.1 y ≤ 0 else 0 ≤ h.1 y} := by
    intro y hy
    refine ⟨hesub hy,fun h => ?_⟩
    dsimp [sg]
    split_ifs with hle
    · exact (of_decide_eq_true hle) y hy
    · rcases hes h.1 h.2 with h1 | h2
      · exact absurd (decide_eq_true h1) hle
      · exact h2 y hy
  obtain ⟨A,_,hA⟩ := st.S_isom ω hω sg ⟨_,hcell (hev 0)⟩
  have hspace {y} (hy : y ∈ simplex e) : y ∈ X.K.space :=
    X.K.convexHull_subset_space ω.property (hesub hy)
  have hen : e.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_,hev 0⟩)
  obtain ⟨v₀,hv₀⟩ := hen
  have hvert (i : e) : i.val ∈ simplex e := subset_convexHull ℝ _ i.property
  let T : JoinSide e (PL.𝔼 X.m) (HomTarget N) :=
    ⟨fun i => i.val,fun i => homLift (st.P ⟨i.val,hspace (hvert i)⟩),v₀,
      homLift (st.P ⟨v₀,hspace (hvert ⟨v₀,hv₀⟩)⟩)⟩
  have hmem (r : ℝ) (b : e → ℝ) (hb : JoinSide.Valid r b) : T.src r b ∈ simplex e := by
    let p' : Option e → PL.𝔼 X.m := fun i => i.elim v₀ (fun i => i.val)
    let w : Option e → ℝ := fun i => i.elim r b
    have hws : ∑ i,w i = 1 := by rw [Fintype.sum_option]; exact hb.2.2
    have h := (convex_convexHull ℝ (e : Set (PL.𝔼 X.m))).sum_mem (t := Finset.univ)
      (w := w) (z := p') (fun i _ => by
        cases i with
        | none => exact hb.1
        | some i => exact hb.2.1 i) hws (fun i _ => by
        cases i with
        | none => exact hvert ⟨v₀,hv₀⟩
        | some i => exact hvert i)
    simpa [p',w,Fintype.sum_option,simplex,T,JoinSide.src] using h
  have hreal (r : ℝ) (b : e → ℝ) (hb : JoinSide.Valid r b) :
      OldActiveConfig.ambientImage st (T.src r b) = T.tgt r b := by
    have hm := hmem r b hb
    unfold OldActiveConfig.ambientImage
    rw [dif_pos (hspace hm),hA ⟨_,hspace hm⟩ (hcell hm)]
    let B := A.comp (X.chart ω)
    let p' : Option e → PL.𝔼 X.m := fun i => i.elim v₀ (fun i => i.val)
    let w : Option e → ℝ := fun i => i.elim r b
    have hws : ∑ i,w i = 1 := by rw [Fintype.sum_option]; exact hb.2.2
    have h := Finset.map_affineCombination (s := Finset.univ) p' w hws B
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hws,
      Finset.affineCombination_eq_linear_combination _ _ _ hws] at h
    simp only [Fintype.sum_option,Function.comp_apply] at h
    have hB (y) (hy : y ∈ simplex e) : B y = st.P ⟨y,hspace hy⟩ :=
      (hA ⟨y,hspace hy⟩ (hcell hy)).symm
    have h' : A (X.chart ω (T.src r b)) = r • st.P ⟨v₀,hspace (hvert ⟨v₀,hv₀⟩)⟩+
        ∑ i : e,b i • st.P ⟨i.val,hspace (hvert i)⟩ := by
      refine h.trans ?_
      change r • B v₀+∑ i : e,b i • B i.val = _
      rw [hB v₀ (hvert ⟨v₀,hv₀⟩)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hB i.val (hvert i)]
    change homLift (A (X.chart ω (T.src r b))) = _
    rw [h',homLift_sum _ _ _ _ hb]
    rfl
  have hrep (j) : ∃ b : e → ℝ, JoinSide.Valid 0 b ∧ T.src 0 b = (v (φ₁ j)).val := by
    obtain ⟨c,hc,hcs,hce⟩ := Finset.mem_convexHull'.mp (hev j)
    refine ⟨fun i => c i.val,⟨le_rfl,fun i => hc _ i.property,?_⟩,?_⟩
    · rw [zero_add]
      exact (Finset.sum_coe_sort e c).trans hcs
    · change (0:ℝ) • v₀+∑ i : e,c i.val • i.val = _
      rw [zero_smul,zero_add]
      exact (Finset.sum_coe_sort e (fun i => c i • i)).trans hce
  choose b hb hbv using hrep
  have hbc : IsCompact (Set.univ.pi fun _ : e => Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨b₀,_,φ₂,hφ₂,hblim⟩ := hbc.tendsto_subseq (x := b) (fun j i _ => ⟨(hb j).2.1 i,by
    have hs := (hb j).2.2
    rw [zero_add] at hs
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => (hb j).2.1 i) (Finset.mem_univ i)⟩)
  let φ := φ₁ ∘ φ₂
  have hφ : Tendsto φ atTop atTop := (hφ₁.comp hφ₂).tendsto_atTop
  have hval := continuous_subtypeVal (p := fun v => v ∈ X.K.space)
  refine s.G.no_processed_collision_sequence T ω.val hω (fun _ => rfl) rfl
    (fun r b hb => hesub (hmem r b hb)) hreal z (s.y ∘ φ) (s.Y ∘ φ) (s.ρ ∘ φ) (s.a ∘ φ)
    (b ∘ φ₂) s.r s.a₀ b₀ (s.hy.comp hφ) (s.hY.comp hφ) (s.hρ.comp hφ)
    (fun i => (s.ha i).comp hφ) (fun i => (tendsto_pi_nhds.mp hblim) i) (fun j => s.pos _)
    (fun j => s.valid _) (fun j => hb _) ?_ ?_ ?_
  · have h := (hval.continuousAt.tendsto.comp hx).comp hφ
    exact h.congr fun j => (s.src (φ j)).symm
  · have h := (hval.continuousAt.tendsto.comp hvz).comp hφ
    exact h.congr fun j => (hbv (φ₂ j)).symm
  · intro j
    have h1 := homLift_sum (s.Y (φ j)) s.G.q (s.ρ (φ j)) (s.a (φ j)) (s.valid (φ j))
    rw [s.tgt (φ j)] at h1
    have h2 := hreal 0 (b (φ₂ j)) (hb _)
    refine h1.symm.trans (Eq.trans ?_ h2)
    rw [hbv]
    unfold OldActiveConfig.ambientImage
    rw [dif_pos (show (v (φ₁ (φ₂ j))).val ∈ X.K.space from (v _).property)]
    exact congrArg homLift (hR _).symm

end PL

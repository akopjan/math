module

public import JoinedFaceCommit
public import MaximalLimitSide
public import SeparationSequence
public import MaximalSecant

@[expose] public section

/-! Noncollision of joined replacements at a maximal face, for an arbitrary
sequence of short exterior approximations. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators
namespace PL

variable {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}

namespace LimitSide
variable {st : SkeletonState X N axis} {θ σ : X.K.faces}

def congr {x : ℕ → X} {R R' : ℕ → PL.𝔼 N} (s : LimitSide st θ x R) (h : ∀ j, R j = R' j) :
    LimitSide st θ x R' :=
  { s with tgt := fun j => (s.tgt j).trans (h j) }

/-- The source identity read in the chart. -/
theorem chart_src {x : ℕ → X} {R : ℕ → PL.𝔼 N} (s : LimitSide st θ x R) (j : ℕ) :
    s.ρ j • X.chart θ (s.y j)+∑ i,s.a j i • X.chart θ (s.G.p i) = X.chart θ (x j).val := by
  let p' : Option s.I → PL.𝔼 X.m := fun i => i.elim (s.y j) s.G.p
  let w : Option s.I → ℝ := fun i => i.elim (s.ρ j) (s.a j)
  have hw : ∑ i,w i = 1 := by rw [Fintype.sum_option]; exact (s.valid j).2.2
  have h := Finset.map_affineCombination (s := Finset.univ) p' w hw (X.chart θ)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw] at h
  simp only [Fintype.sum_option,Function.comp_apply] at h
  rw [← s.src j]
  exact h.symm

/-- Order-free version of `normalize`. -/
theorem normalize' {x x' : ℕ → X} {R : ℕ → PL.𝔼 N}
    (s : LimitSide st σ x R) (t : LimitSide st θ x' R)
    (hmax : (∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
        (∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val))
    (z : X) (hx : Tendsto x atTop (𝓝 z)) (hx' : Tendsto x' atTop (𝓝 z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ σ = θ ∧ s.G.y = t.G.y ∧
      Tendsto (fun j => t.ρ (φ j)/s.ρ (φ j)) atTop (𝓝 1) := by
  have hf : (∃ᶠ j in atTop, t.ρ j ≤ s.ρ j) ∨ (∃ᶠ j in atTop, s.ρ j ≤ t.ρ j) := by
    rw [← frequently_or_distrib]
    exact (Eventually.of_forall fun j => le_total _ _).frequently
  rcases hf with hf | hf
  · obtain ⟨φ,hφ,hle⟩ := extraction_of_frequently_atTop hf
    obtain ⟨ψ,hψ,h1,h2,h3⟩ := (s.comp φ hφ.tendsto_atTop).normalize (t.comp φ hφ.tendsto_atTop)
      (Or.inl hmax) z (hx.comp hφ.tendsto_atTop) (hx'.comp hφ.tendsto_atTop) hle
    exact ⟨φ ∘ ψ,hφ.comp hψ,h1,h2,h3⟩
  · obtain ⟨φ,hφ,hle⟩ := extraction_of_frequently_atTop hf
    obtain ⟨ψ,hψ,h1,h2,h3⟩ := (t.comp φ hφ.tendsto_atTop).normalize (s.comp φ hφ.tendsto_atTop)
      (Or.inr hmax) z (hx'.comp hφ.tendsto_atTop) (hx.comp hφ.tendsto_atTop) hle
    refine ⟨φ ∘ ψ,hφ.comp hψ,h1.symm,h2.symm,?_⟩
    have h := h3.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr fun j => ?_
    rw [inv_div]
    rfl

end LimitSide

variable {σ : X.K.faces} {st : SkeletonState X N axis}

/-- The joined value at `x` has positive mass on the new exterior. -/
def MaximalExteriorFamily.NewAt (f : MaximalExteriorFamily σ st)
    (U W : PL.𝔼 n → PL.𝔼 N) (x : X)
    (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) U) : Prop :=
  x.val ∈ simplex σ.val ∧ J.y ∈ f.D ∧ 0 < J.weight none ∧ J.point = X.chart σ x.val ∧
    J.image = faceReplacement st.P σ W x

/-- A join of zero exterior mass has the old value on a processed face. -/
theorem MaximalExteriorFamily.classify (f : MaximalExteriorFamily σ st) (hσ : σ.val ∉ st.S) :
    ∃ δ > 0, ∀ (U W : PL.𝔼 n → PL.𝔼 N), LipschitzWith 1 U →
      (∀ y ∈ f.D, ‖U y-st.extMap σ y‖ < f.κ) → (∀ y ∈ f.D, ‖U y-st.extMap σ y‖ < δ) →
      (∀ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) U,
        J.y ∈ f.D → J.point ∈ X.chart σ '' simplex σ.val → W J.point = J.image) →
      ∀ x : X, (∃ J, f.NewAt U W x J) ∨
        (faceReplacement st.P σ W x = st.P x ∧
          ((∃ ω : X.K.faces, ω.val ∈ st.S ∧ x.val ∈ simplex ω.val) ∨
            ∃ θ : X.K.faces, θ ≠ σ ∧ θ.val ∉ st.S ∧ x.val ∈ simplex θ.val ∧
              ∀ ω ∈ st.S, x.val ∉ simplex ω)) := by
  classical
  obtain ⟨δ,hδ,hproc⟩ := f.join_marks_processed hσ
  refine ⟨δ,hδ,?_⟩
  intro U W hU hκ hclose hW x
  by_cases hx : x.val ∈ simplex σ.val
  · obtain ⟨J,hJ,hJx⟩ := f.covered U hU hκ _ (mem_image_of_mem _ hx)
    have hval : J.image = faceReplacement st.P σ W x := by
      rw [faceReplacement,if_pos hx,← hJx]
      exact (hW J hJ (hJx ▸ mem_image_of_mem _ hx)).symm
    rcases (J.nonneg none).eq_or_lt with hz | hp
    · right
      have hz : J.weight none = 0 := hz.symm
      have htot := J.total
      rw [Fintype.sum_option,hz,zero_add] at htot
      rcases hproc U J hJ (hclose _ hJ) with h0 | ⟨ω,hω,hωσ,hm⟩
      · simp [h0] at htot
      have hi : J.image = st.P x := J.image_at_boundary hz _ fun i _ => by
        have h := st.P_short σ ⟨(st.marks i.val).p,(st.marks i.val).mem_space⟩ x
          (st.faceMarks_mem σ i) hx
        rw [← st.marks_eq_P,dist_eq_norm,dist_eq_norm] at h
        rw [hJx]; exact h
      refine ⟨hval.symm.trans hi,Or.inl ⟨⟨ω,st.S_sub ω hω⟩,hω,?_⟩⟩
      have hωn : ω.Nonempty := X.K.nonempty_of_mem_faces (st.S_sub ω hω)
      obtain ⟨v₀,hv₀⟩ := hωn
      let p' : st.faceMarks σ → PL.𝔼 X.m :=
        fun i => if 0 < J.weight (some i) then (st.marks i.val).p else v₀
      have hp' (i) : p' i ∈ simplex ω := by
        dsimp only [p']
        split_ifs with h
        · exact hm i h
        · exact subset_convexHull ℝ _ hv₀
      have hmem : ∑ i,J.weight (some i) • p' i ∈ simplex ω :=
        (convex_convexHull ℝ _).sum_mem (fun i _ => J.nonneg _) htot (fun i _ => hp' i)
      have hsub : simplex ω ⊆ simplex σ.val :=
        convexHull_mono (Finset.coe_subset.mpr hωσ.subset)
      have he := X.faithful σ (hsub hmem) hx (by
        rw [← hJx]
        have h := Finset.map_affineCombination (s := Finset.univ) p'
          (fun i => J.weight (some i)) htot (X.chart σ)
        rw [Finset.affineCombination_eq_linear_combination _ _ _ htot,
          Finset.affineCombination_eq_linear_combination _ _ _ htot] at h
        rw [h]
        simp only [MarkedJoin.point,barycenter,Fintype.sum_option,hz,zero_smul,zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : 0 < J.weight (some i)
        · change J.weight (some i) • X.chart σ (p' i) =
            J.weight (some i) • X.chart σ (st.marks i.val).p
          simp only [p',if_pos hi]
        · rw [le_antisymm (le_of_not_gt hi) (J.nonneg _),zero_smul,zero_smul])
      exact he ▸ hmem
    · exact Or.inl ⟨J,hx,hJ,hp,hJx,hval⟩
  · right
    refine ⟨by rw [faceReplacement,if_neg hx],?_⟩
    by_cases hS : ∃ ω ∈ st.S, x.val ∈ simplex ω
    · obtain ⟨ω,hω,hxω⟩ := hS
      exact Or.inl ⟨⟨ω,st.S_sub ω hω⟩,hω,hxω⟩
    · push_neg at hS
      obtain ⟨θ,hθ,hxθ⟩ := mem_iUnion₂.mp x.property
      refine Or.inr ⟨⟨θ,hθ⟩,?_,fun h => hS θ h hxθ,hxθ,hS⟩
      rintro rfl
      exact hx hxθ

set_option maxHeartbeats 2000000 in
/-- The noncollision property of joined replacements, reduced to pairs of joins
whose exterior arguments tend to one common old admissible point. -/
theorem MaximalExteriorFamily.noncollision_core (f : MaximalExteriorFamily σ st)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val)
    (U : ℕ → PL.𝔼 n → PL.𝔼 N) (hU : ∀ j, LipschitzWith 1 (U j))
    (hκ : ∀ j, ∀ y ∈ f.D, ‖U j y-st.extMap σ y‖ < f.κ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hUε : ∀ j, ∀ y ∈ f.D, ‖U j y-st.extMap σ y‖ ≤ ε j)
    (W : ℕ → PL.𝔼 n → PL.𝔼 N)
    (hW : ∀ j (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (U j)),
      J.y ∈ f.D → J.point ∈ X.chart σ '' simplex σ.val → W j J.point = J.image)
    (hsame : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ y₀ ∈ st.extAdm σ,
      ∀ (J L : ∀ j, MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (U (k j))),
      (∀ j, (J j).y ∈ f.D) → (∀ j, (L j).y ∈ f.D) →
      (∀ j, (J j).point ∈ X.chart σ '' simplex σ.val) →
      (∀ j, (L j).point ∈ X.chart σ '' simplex σ.val) →
      (∀ j, (J j).point ≠ (L j).point) → (∀ j, (J j).image = (L j).image) →
      Tendsto (fun j => (J j).y) atTop (𝓝 y₀) → Tendsto (fun j => (L j).y) atTop (𝓝 y₀) →
      (∀ j, 0 < (J j).weight none) →
      Tendsto (fun j => (L j).weight none/(J j).weight none) atTop (𝓝 1) →
      Tendsto (fun j => ((J j).weight none)⁻¹ • ((J j).point-(L j).point)) atTop (𝓝 0) → False)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (u v : ℕ → X) (z : X)
    (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 z))
    (hcol : ∀ i, u i ≠ v i ∧ faceReplacement st.P σ (W (k i)) (u i) =
      faceReplacement st.P σ (W (k i)) (v i)) : False := by
  classical
  have hKs : ∀ y ∈ f.D, y ∈ X.chart σ '' simplex σ.val ∧ y ∈ st.extDom σ := by
    intro y hy
    obtain ⟨x,hx,he,_,hd⟩ := f.located y hy
    exact ⟨⟨x,hx,he⟩,hd⟩
  -- the limiting side of a sequence of new points
  have hside : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (u : ℕ → X)
      (J : ∀ j, MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (U (k j))),
      (∀ j, f.NewAt (U (k j)) (W (k j)) (u j) (J j)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ s : LimitSide st σ (u ∘ φ) (fun j => (J (φ j)).image),
          (∀ j, X.chart σ (s.y j) = (J (φ j)).y) ∧ ∀ j, s.ρ j = (J (φ j)).weight none := by
    intro k hk u J hJ
    refine exists_limitSide st σ hσ f.D f.compact hKs (fun j => (U (k j))) J
      (fun j => (hJ j).2.1) ?_ u (fun j => (hJ j).1) (fun j => (hJ j).2.2.2.1) (fun j => (hJ j).2.2.1)
    exact squeeze_zero_norm (fun j => hUε (k j) _ (hJ j).2.1) (hε.comp hk)
  -- one point of the pair is new
  have hnew : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (u v : ℕ → X),
      Tendsto u atTop (𝓝 z) → Tendsto v atTop (𝓝 z) → (∀ i, u i ≠ v i) →
      (∀ i, faceReplacement st.P σ (W (k i)) (u i) = faceReplacement st.P σ (W (k i)) (v i)) →
      (∀ i, ∃ J, f.NewAt (U (k i)) (W (k i)) (u i) J) →
      ((∀ i, ∃ J, f.NewAt (U (k i)) (W (k i)) (v i) J) ∨
        (∀ i, faceReplacement st.P σ (W (k i)) (v i) = st.P (v i) ∧
          ∃ ω : X.K.faces, ω.val ∈ st.S ∧ (v i).val ∈ simplex ω.val) ∨
        (∀ i, faceReplacement st.P σ (W (k i)) (v i) = st.P (v i) ∧
          ∃ θ : X.K.faces, θ ≠ σ ∧ θ.val ∉ st.S ∧ (v i).val ∈ simplex θ.val ∧
            ∀ ω ∈ st.S, (v i).val ∉ simplex ω)) → False := by
    intro k hk u v hu hv hne heq hnu hcase
    choose J hJ using hnu
    obtain ⟨φ₁,hφ₁,s,hsy,hsρ⟩ := hside k hk u J hJ
    have hφ₁' := hφ₁.tendsto_atTop
    rcases hcase with hnv | hpv | hov
    · choose L hL using hnv
      obtain ⟨φ₂,hφ₂,t,hty,htρ⟩ := hside (k ∘ φ₁) (hk.comp hφ₁') (v ∘ φ₁)
        (fun j => L (φ₁ j)) (fun j => hL (φ₁ j))
      have hφ₂' := hφ₂.tendsto_atTop
      have himg (j) : (J j).image = (L j).image := by
        rw [(hJ j).2.2.2.2,(hL j).2.2.2.2]; exact heq j
      let s' : LimitSide st σ ((u ∘ φ₁) ∘ φ₂) (fun j => (L (φ₁ (φ₂ j))).image) :=
        (s.comp φ₂ hφ₂').congr fun j => himg _
      obtain ⟨φ₃,hφ₃,_,hyy,hratio⟩ := s'.normalize' t ⟨hbdry,hmax⟩ z
        ((hu.comp hφ₁').comp hφ₂') ((hv.comp hφ₁').comp hφ₂')
      have hφ₃' := hφ₃.tendsto_atTop
      let ψ (j : ℕ) := φ₁ (φ₂ (φ₃ j))
      have hψ : Tendsto ψ atTop atTop := hφ₁'.comp (hφ₂'.comp hφ₃')
      have hchart : Continuous (X.chart σ) := (X.chart σ).continuous_of_finiteDimensional
      have hsy' (j) : X.chart σ (s'.y (φ₃ j)) = (J (ψ j)).y := hsy (φ₂ (φ₃ j))
      have hty' (j) : X.chart σ (t.y (φ₃ j)) = (L (ψ j)).y := hty (φ₃ j)
      have hsρ' (j) : s'.ρ (φ₃ j) = (J (ψ j)).weight none := hsρ (φ₂ (φ₃ j))
      have htρ' (j) : t.ρ (φ₃ j) = (L (ψ j)).weight none := htρ (φ₃ j)
      have hJy : Tendsto (fun j => X.chart σ (s'.y (φ₃ j))) atTop (𝓝 (X.chart σ s'.G.y.val)) :=
        hchart.continuousAt.tendsto.comp (s'.hy.comp hφ₃')
      have hLy : Tendsto (fun j => X.chart σ (t.y (φ₃ j))) atTop (𝓝 (X.chart σ s'.G.y.val)) := by
        rw [hyy]
        exact hchart.continuousAt.tendsto.comp (t.hy.comp hφ₃')
      have hYY : s'.G.Y = t.G.Y := by unfold OldActiveConfig.Y; rw [hyy]
      have hnorm := OldActiveConfig.grouped_chart_normalization s'.G t.G hyy
        (fun j => X.chart σ (s'.y (φ₃ j))) (fun j => X.chart σ (t.y (φ₃ j)))
        (s'.Y ∘ φ₃) (t.Y ∘ φ₃) (s'.ρ ∘ φ₃) (t.ρ ∘ φ₃) (s'.a ∘ φ₃) (t.a ∘ φ₃)
        hJy hLy (s'.hY.comp hφ₃') (hYY ▸ t.hY.comp hφ₃') hratio (fun j => s'.pos _)
        (fun j => s'.valid _) (fun j => t.valid _)
        (fun j => (s'.tgt (φ₃ j)).trans (t.tgt (φ₃ j)).symm)
      refine hsame (k ∘ ψ) (hk.comp hψ) (X.chart σ s'.G.y.val) s'.G.y_adm
        (fun j => J (ψ j)) (fun j => L (ψ j))
        (fun j => (hJ _).2.1) (fun j => (hL _).2.1)
        (fun j => (hJ (ψ j)).2.2.2.1 ▸ mem_image_of_mem _ (hJ (ψ j)).1)
        (fun j => (hL (ψ j)).2.2.2.1 ▸ mem_image_of_mem _ (hL (ψ j)).1)
        (fun j he => ?_) (fun j => himg _) (hJy.congr hsy') (hLy.congr hty')
        (fun j => (hJ _).2.2.1) (hratio.congr fun j => by rw [htρ',hsρ'])
        (hnorm.congr fun j => ?_)
      · rw [(hJ (ψ j)).2.2.2.1,(hL (ψ j)).2.2.2.1] at he
        exact hne _ (Subtype.ext (X.faithful σ (hJ (ψ j)).1 (hL (ψ j)).1 he))
      · have h1 := s'.chart_src (φ₃ j)
        have h2 := t.chart_src (φ₃ j)
        change (s'.ρ (φ₃ j))⁻¹ • ((s'.ρ (φ₃ j) • X.chart σ (s'.y (φ₃ j))+
          ∑ i,s'.a (φ₃ j) i • X.chart σ (s'.G.p i))-(t.ρ (φ₃ j) • X.chart σ (t.y (φ₃ j))+
          ∑ i,t.a (φ₃ j) i • X.chart σ (t.G.p i))) = _
        rw [h1,h2,hsρ',(hJ (ψ j)).2.2.2.1,(hL (ψ j)).2.2.2.1]
        rfl
    · choose hval ω hω hvω using hpv
      haveI : Finite X.K.faces := X.finite.to_subtype
      obtain ⟨ω₀,φ₂,hφ₂,hω₀⟩ := finite_const_subseq (fun j => ω (φ₁ j))
      have hφ₂' := hφ₂.tendsto_atTop
      refine (s.comp φ₂ hφ₂').no_processed ω₀ (hω₀ 0 ▸ hω _) (fun j => v (φ₁ (φ₂ j)))
        (fun j => hω₀ j ▸ hvω _) (fun j => ?_) z ((hu.comp hφ₁').comp hφ₂')
        ((hv.comp hφ₁').comp hφ₂')
      change _ = (J (φ₁ (φ₂ j))).image
      rw [(hJ _).2.2.2.2,heq,hval]
    · choose hval θ hθσ hθS hvθ hvS using hov
      haveI : Finite X.K.faces := X.finite.to_subtype
      obtain ⟨θ₀,φ₂,hφ₂,hθ₀⟩ := finite_const_subseq (fun j => θ (φ₁ j))
      have hφ₂' := hφ₂.tendsto_atTop
      have h1 : θ₀ ≠ σ := hθ₀ 0 ▸ hθσ _
      have h2 : θ₀.val ∉ st.S := hθ₀ 0 ▸ hθS _
      have h3 (j) : (v (φ₁ (φ₂ j))).val ∈ simplex θ₀.val := hθ₀ j ▸ hvθ _
      choose L hLy hLw hLp hLi using fun j =>
        st.old_join_repr θ₀ h2 (v (φ₁ (φ₂ j))) (h3 j) (hvS _)
      obtain ⟨φ₃,hφ₃,t,_,_⟩ := exists_limitSide st θ₀ h2 (st.extAdm θ₀) (st.extAdm_compact θ₀ h2)
        (fun y hy => by
          have h := hy
          rw [st.extAdm_eq θ₀ h2] at h
          exact ⟨h.2.1,h.1⟩) (fun _ => st.extMap θ₀) L hLy (by simp)
        (fun j => v (φ₁ (φ₂ j))) h3 hLp hLw
      have hφ₃' := hφ₃.tendsto_atTop
      let s' : LimitSide st σ (((u ∘ φ₁) ∘ φ₂) ∘ φ₃) (fun j => (L (φ₃ j)).image) :=
        ((s.comp φ₂ hφ₂').comp φ₃ hφ₃').congr fun j => by
          change (J (φ₁ (φ₂ (φ₃ j)))).image = _
          rw [(hJ _).2.2.2.2,heq,hval,hLi]
      obtain ⟨_,_,h,_⟩ := s'.normalize' t ⟨hbdry,hmax⟩ z
        (((hu.comp hφ₁').comp hφ₂').comp hφ₃') (((hv.comp hφ₁').comp hφ₂').comp hφ₃')
      exact h1 h.symm
  obtain ⟨δ,hδ,hcl⟩ := f.classify hσ
  have hsmall : ∀ᶠ i in atTop, ε (k i) < δ := (hε.comp hk).eventually_lt_const hδ
  have hcls : ∀ᶠ i in atTop, ∀ x : X, (∃ J, f.NewAt (U (k i)) (W (k i)) x J) ∨
        (faceReplacement st.P σ (W (k i)) x = st.P x ∧
          ((∃ ω : X.K.faces, ω.val ∈ st.S ∧ x.val ∈ simplex ω.val) ∨
            ∃ θ : X.K.faces, θ ≠ σ ∧ θ.val ∉ st.S ∧ x.val ∈ simplex θ.val ∧
              ∀ ω ∈ st.S, x.val ∉ simplex ω)) := by
    filter_upwards [hsmall] with i hi
    exact hcl _ _ (hU _) (hκ _) (fun y hy => (hUε _ y hy).trans_lt hi) (hW _)
  -- a new point occurring infinitely often is impossible
  have hrare : ∀ (u v : ℕ → X), Tendsto u atTop (𝓝 z) → Tendsto v atTop (𝓝 z) →
      (∀ i, u i ≠ v i) →
      (∀ i, faceReplacement st.P σ (W (k i)) (u i) = faceReplacement st.P σ (W (k i)) (v i)) →
      ¬ ∃ᶠ i in atTop, ∃ J, f.NewAt (U (k i)) (W (k i)) (u i) J := by
    intro u v hu hv hne heq hfr
    have hfr' := (hfr.and_eventually hcls).mono fun i hi =>
      (show (((∃ J, f.NewAt (U (k i)) (W (k i)) (u i) J) ∧
          ∃ J, f.NewAt (U (k i)) (W (k i)) (v i) J) ∨
        ((∃ J, f.NewAt (U (k i)) (W (k i)) (u i) J) ∧
          faceReplacement st.P σ (W (k i)) (v i) = st.P (v i) ∧
          ∃ ω : X.K.faces, ω.val ∈ st.S ∧ (v i).val ∈ simplex ω.val)) ∨
        ((∃ J, f.NewAt (U (k i)) (W (k i)) (u i) J) ∧
          faceReplacement st.P σ (W (k i)) (v i) = st.P (v i) ∧
          ∃ θ : X.K.faces, θ ≠ σ ∧ θ.val ∉ st.S ∧ (v i).val ∈ simplex θ.val ∧
            ∀ ω ∈ st.S, (v i).val ∉ simplex ω) from by
        rcases hi.2 (v i) with h | ⟨h,h' | h'⟩
        · exact Or.inl (Or.inl ⟨hi.1,h⟩)
        · exact Or.inl (Or.inr ⟨hi.1,h,h'⟩)
        · exact Or.inr ⟨hi.1,h,h'⟩)
    rw [frequently_or_distrib,frequently_or_distrib] at hfr'
    rcases hfr' with (h | h) | h
    all_goals
      obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop h
      have hφ' := hφ.tendsto_atTop
      refine hnew (k ∘ φ) (hk.comp hφ') (u ∘ φ) (v ∘ φ) (hu.comp hφ') (hv.comp hφ')
        (fun i => hne _) (fun i => heq _) (fun i => (h i).1) ?_
    · exact Or.inl fun i => (h i).2
    · exact Or.inr (Or.inl fun i => (h i).2)
    · exact Or.inr (Or.inr fun i => (h i).2)
  have hu' := not_frequently.mp (hrare u v hu hv (fun i => (hcol i).1) (fun i => (hcol i).2))
  have hv' := not_frequently.mp (hrare v u hv hu (fun i => (hcol i).1.symm) (fun i => (hcol i).2.symm))
  obtain ⟨V,hV,hzV,hinj⟩ := st.P_locInj z
  obtain ⟨i,hc,h1,h2,h3,h4⟩ := (hcls.and (hu'.and (hv'.and
    ((hu.eventually (hV.mem_nhds hzV)).and (hv.eventually (hV.mem_nhds hzV)))))).exists
  have e1 := ((hc (u i)).resolve_left h1).1
  have e2 := ((hc (v i)).resolve_left h2).1
  exact (hcol i).1 (hinj h3 h4 (e1.symm.trans ((hcol i).2.trans e2)))

end PL

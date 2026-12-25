module

public import ExteriorNoncollision

@[expose] public section

/-! Noncollision of the joined replacement at a maximal face. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators
namespace PL

variable {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}
variable {σ : X.K.faces} {st : SkeletonState X N axis}

/-- The noncollision property of the joined replacements by rigid pieces. -/
theorem MaximalExteriorFamily.noncollision (f : MaximalExteriorFamily σ st)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) (hcard : 2 ≤ σ.val.card)
    (a : ∀ j : ℕ, f.Approx (1/((j:ℝ)+1))) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hUε : ∀ j, ∀ y ∈ f.D, ‖(a j).U y-st.extMap σ y‖ ≤ ε j)
    (hctrl : ∀ y₀ ∈ st.extAdm σ, ∃ J₀ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N, ∃ ρ > 0,
      ∀ᶠ j in atTop, ControlledPieces
        (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (a j).U f.D y₀ J₀ ρ)
    (W : ℕ → PL.𝔼 n → PL.𝔼 N) (hWc : ∀ j, ContinuousOn (W j) (X.chart σ '' simplex σ.val))
    (hW : ∀ j (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (a j).U),
      J.y ∈ f.D → J.point ∈ X.chart σ '' simplex σ.val → W j J.point = J.image)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (u v : ℕ → X) (z : X)
    (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 z))
    (hcol : ∀ i, u i ≠ v i ∧ faceReplacement st.P σ (W (k i)) (u i) =
      faceReplacement st.P σ (W (k i)) (v i)) : False := by
  refine f.noncollision_core hσ hbdry hmax (fun j => (a j).U) (fun j => (a j).short)
    (fun j => (a j).approxκ) ε hε hUε W hW ?_ k hk u v z hu hv hcol
  intro k hk y₀ hy₀ J L hJD hLD hJC hLC hne heq hJy hLy hpos hratio hnorm
  obtain ⟨J₀,r,hr,hev⟩ := hctrl y₀ hy₀
  exact f.no_joined_collision hσ hbdry hcard (fun j => (a (k j)).U) (fun j => W (k j))
    (fun j => (a _).short) (fun j => (a _).approxκ) (fun j => ε (k j)) (hε.comp hk)
    (fun j => hUε _) (fun j => hWc _) (fun j => hW _) y₀ hy₀ J₀ r hr (hk.eventually hev)
    J L hJD hLD hJC hLC hne heq hJy hLy hpos hratio hnorm

/-- Lemma D: joined replacements which separate points in the limit. -/
theorem maximal_noncolliding_sequence {n N : ℕ} (hcodim : n < N)
    (m_in : ℕ) (η_out : ℝ) (hη_out : 0 < η_out) :
    ∃ (ζ η_prep : ℝ), 0 < ζ ∧ 0 < η_prep ∧ η_prep ≤ η_out ∧
      ∀ (X : Polyhedron n) (st₀ : SkeletonState X N)
        (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces) (_ : τ ∉ st₀.S) (_ : 2 ≤ τ.card)
        (_ : ∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st₀.S)
        (_ : ∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ)
        {tol₁ : ℝ} (prep : PreparedFaceState X st₀ τ hτ_face ζ tol₁),
        prep.state.maxActiveMarks ≤ m_in → prep.state.η₀ ≤ η_prep →
        ∃ f : MaximalExteriorFamily ⟨τ,hτ_face⟩ prep.state,
          ∃ a : ∀ k : ℕ, f.Approx (1/((k:ℝ)+1)),
          ∃ W : ℕ → PL.𝔼 n → PL.𝔼 N,
          (∀ k (J : MarkedJoin
            (fun i : prep.state.faceMarks ⟨τ,hτ_face⟩ => X.chart ⟨τ,hτ_face⟩
              (prep.state.marks i.val).p)
            (fun i : prep.state.faceMarks ⟨τ,hτ_face⟩ => (prep.state.marks i.val).q)
            (a k).U),
            J.y ∈ f.D → J.point ∈ X.chart ⟨τ,hτ_face⟩ '' simplex τ →
              W k J.point = J.image) ∧
          (∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
            ∀ (u v : ℕ → X) (z : X), Tendsto u atTop (𝓝 z) → Tendsto v atTop (𝓝 z) →
            (∀ i, u i ≠ v i ∧
              faceReplacement prep.state.P ⟨τ,hτ_face⟩ (W (k i)) (u i) =
              faceReplacement prep.state.P ⟨τ,hτ_face⟩ (W (k i)) (v i)) → False) := by
  obtain ⟨θ,hθ,hrun⟩ := maximal_controlled_sequence hcodim m_in
  refine ⟨θ/2,min (θ/2) η_out,half_pos hθ,lt_min (half_pos hθ) hη_out,min_le_right _ _,?_⟩
  intro X st₀ τ hτ hnot hcard hbdry hmax tol prep hm hη
  have hnot' : τ ∉ prep.state.S := by rwa [prep.same_S]
  have hbdry' : ∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ prep.state.S := by
    simpa [prep.same_S] using hbdry
  obtain ⟨f,a,ε,hε,hUε,hctrl⟩ := hrun X st₀ τ hτ hcard prep (half_pos hθ).le (half_lt_self hθ) hm
    ((hη.trans (min_le_left _ _)).trans_lt (half_lt_self hθ)) hnot' hbdry'
  have hex (j : ℕ) := covered_join_map
    (fun i : prep.state.faceMarks ⟨τ,hτ⟩ => X.chart ⟨τ,hτ⟩ (prep.state.marks i.val).p)
    (fun i : prep.state.faceMarks ⟨τ,hτ⟩ => (prep.state.marks i.val).q) (a j).U
    (X.chart ⟨τ,hτ⟩ '' simplex τ) f.D (prep.state.face_marks_short ⟨τ,hτ⟩)
    (a j).short.lipschitzOnWith (f.covered (a j).U (a j).short (a j).approxκ)
  choose W hWL hW using hex
  exact ⟨f,a,W,hW,f.noncollision hnot' hbdry' hmax hcard a ε hε hUε hctrl W
    (fun j => (hWL j).continuousOn) hW⟩

end PL

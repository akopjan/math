module

public import ConicalAxis
public import AxisPrepare

@[expose] public section

/-! **Lemma A (§7) for faces of positive dimension with cofaces.** -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₚ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

namespace SkeletonState

set_option maxHeartbeats 2000000 in
/-- The orthogonal step gives the base of the conical step. -/
theorem exists_coneBase (st : SkeletonState X N) (hn : 0 < n) (hle : n ≤ N) (R : st.AxisReady τ)
    (hτ : τ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) {D₁ : Set (PL.𝔼 n)}
    (hD : IsOpen D₁) (hD₁ : D₁ ⊆ st.extDom τ) (hA : ContDiffOn ℝ ∞ₚ (st.extMap τ) D₁)
    (hE : st.extAdm τ ⊆ D₁) (h4 : st.η₀ ≤ 1/4) {η : ℝ} (hη : st.η₀ < η) {tol : ℝ} (htol : 0 < tol) :
    ∃ (st' : SkeletonState X N) (T : PL.𝔼 n → X.Fam N) (O : Set (PL.𝔼 n)) (ρ : ℝ),
      st'.AxisReady τ ∧ st'.S = st.S ∧ st'.maxActiveMarks = st.maxActiveMarks ∧ st'.η₀ = η ∧
      ‖st'.P-st.P‖ < tol ∧ (IsEmbedding st.P → IsEmbedding st'.P) ∧ st'.extAdm τ = st.extAdm τ ∧
      (∀ y ∈ st'.extAdm τ, ∀ v ∈ X.axSub τ τ,
        fderiv ℝ (st'.extMap τ) y v = fderiv ℝ (st.extMap τ) y v) ∧
      st'.ConeBase τ T O ∧ (∀ s σ, ‖T s σ‖ ≤ 1/2) ∧ 0 < ρ ∧
      ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ y, X.foot τ σ y ∈ O → ‖X.perp τ σ y‖ ≤ ρ →
        st'.extMap σ y = st'.extMap τ (X.foot τ σ y)+T (X.foot τ σ y) σ (X.perp τ σ y) := by
  obtain ⟨V,st₁,T,H,t1,t2,t3,t4,t5,t6,O,o1,o2,ρ,hρ,o3⟩ := orthogonalize hn hle R hτ hbdry hD hD₁ hA
    (st.extAdm_compact τ hτ) hE (ν := 1/4) (by norm_num) (by norm_num) h4 hη htol
  have hτ₁ : τ.val ∉ st₁.S := by rw [H.same_S]; exact hτ
  obtain ⟨st',R',e1,e2,e3,e4,e5,e6,e7⟩ := st₁.exists_ready hτ₁ (by rw [H.same_S]; exact hbdry)
  have hτ' : τ.val ∉ st'.S := by rw [e1]; exact hτ₁
  have hmap : st'.extMap = V := e5.trans H.map
  have hdom : st'.extDom τ ⊆ st.extDom τ := by
    refine e7.trans ?_; rw [H.dom]
  have hadm : st'.extAdm τ = st.extAdm τ := by
    rw [e6,H.adm τ hτ,st.extAdm_eq τ hτ]
    exact adm_transfer_marks (st := st) (st' := st) (fun p q => Iff.rfl) rfl t5
  have hder {y} (hy : y ∈ st'.extDom τ) (hp : y ∈ X.axPlane τ) {v} (hv : v ∈ X.axSub τ τ) :
      fderiv ℝ (st'.extMap τ) y v = fderiv ℝ (st.extMap τ) y v :=
    fderiv_plane hp hv (Eventually.of_forall fun z hz => by rw [hmap]; exact t5 z hz)
      (extMap_diffAt hτ' hy) (extMap_diffAt hτ (hdom hy))
  have htube (σ : X.K.faces) (h : τ.val ⊆ σ.val) (y) (hy : X.foot τ σ y ∈ O)
      (hy' : ‖X.perp τ σ y‖ ≤ ρ) :
      st'.extMap σ y = st'.extMap τ (X.foot τ σ y)+T (X.foot τ σ y) σ (X.perp τ σ y) := by
    rw [hmap,o3 σ h y hy hy',t5 _ (foot_mem_plane h y)]
  refine ⟨st',T,(D₁ ∩ O) ∩ st'.extDom τ,ρ,R',e1.trans H.same_S,e3.trans H.same_max,e4.trans H.eta,?_,
    fun h => ?_,hadm,fun y hy v hv => hder (st'.extAdm_sub τ hτ' hy) (st'.adm_plane hτ' hy) hv,?_,
    fun s σ => (t3 s σ).trans (by norm_num),hρ,fun σ h y hy hy' => htube σ h y hy.1.2 hy'⟩
  · rw [e2]; exact H.close
  · rw [e2]; exact H.emb h
  · refine ⟨(hD.inter o1).inter (st'.extDom_open τ hτ'),fun y hy => ?_,inter_subset_right,?_,t1,t2,
      fun s σ => (t3 s σ).trans (by norm_num),fun s hs hp σ z w hw => ?_,fun s hs hp σ h z => ?_⟩
    · have hy' : y ∈ st.extAdm τ := by rw [← hadm]; exact hy
      exact ⟨⟨hE hy',o2 hy'⟩,st'.extAdm_sub τ hτ' hy⟩
    · rw [hmap]; exact t6.mono fun y hy => hy.1.1
    · rw [hder hs.2 hp hw]; exact t4 s (hdom hs.2) σ z w hw
    · have hx := (R' s hs.2 hp).1
      have hc : X.chart τ (X.axPt τ s) = s := chart_axPt hp
      have h5 := fderiv_tube_form (X := X) h (t1.differentiable (by simp)) hx (A := st'.extMap τ)
        (by rw [hc]; exact extMap_diffAt hτ' hs.2) o1 (by rw [hc]; exact hs.1.2) hρ (htube σ h) z
      rwa [hc] at h5

end SkeletonState

set_option maxHeartbeats 2000000 in
/-- **Lemma A (§7)** for a face of positive dimension with cofaces. -/
theorem positive_conical_preparation {n N : ℕ} (hcodim : n < N) (m_in : ℕ) (ζ η_prep : ℝ)
    (hζ : 0 < ζ) (hη_prep : 0 < η_prep) (amp : ℝ → ℝ) (hamp : ∀ g, 0 < g → 0 < amp g) :
    ∃ η_in : ℝ, 0 < η_in ∧
      ∀ (X : Polyhedron n) (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces), 2 ≤ τ.card →
        st.maxActiveMarks ≤ m_in → st.η₀ ≤ η_in → τ ∉ st.S →
        (∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st.S) →
        (∃ σ ∈ X.K.faces, τ ⊂ σ) →
        ∀ (tol : ℝ), 0 < tol →
          ∃ prep : ConicalFaceState X st τ hτ_face ζ amp tol, prep.OpenForm ∧
            prep.state.maxActiveMarks ≤ m_in ∧ prep.state.η₀ ≤ η_prep := by
  let η₁ := min (1/256) (min (ζ/8) (η_prep/8))
  have hη₁ : 0 < η₁ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have b1 : η₁ ≤ 1/256 := min_le_left _ _
  have b2 : η₁ ≤ ζ/8 := (min_le_right _ _).trans (min_le_left _ _)
  have b3 : η₁ ≤ η_prep/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η₁,hη₁,fun X st τ' hτ_face hcard hm hη hS hbdry hcof tol htol => ?_⟩
  let τ : X.K.faces := ⟨τ',hτ_face⟩
  obtain ⟨σ',hσ',hσ''⟩ := hcof
  have hcof : ∃ σ : X.K.faces, τ.val ⊂ σ.val := ⟨⟨σ',hσ'⟩,hσ''⟩
  have hle := hcodim.le
  have hn : 0 < n := by
    have h1 := finrank_axSub τ
    have h2 := Submodule.finrank_le (X.axSub τ τ)
    rw [finrank_euclideanSpace_fin] at h2
    have h3 : 2 ≤ τ.val.card := hcard
    omega
  have hτ : τ.val ∉ st.S := hS
  have hb : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S := hbdry
  -- smoothing along the face
  obtain ⟨s₁,R₁,p1,p2,p3,p4,p5,p6,p7⟩ := st.exists_ready hτ hb
  have hτ₁ : τ.val ∉ s₁.S := by rw [p1]; exact hτ
  have hb₁ : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ s₁.S := by rw [p1]; exact hb
  obtain ⟨V,s₂,D₁,H₂,q1,q2,q3,q4⟩ := SkeletonState.axis_smooth hn hle R₁ hτ₁ hb₁ (by rw [p4]; linarith)
    (η := st.η₀+η₁) (by rw [p4]; linarith) (tol := tol/8) (by positivity)
  have hτ₂ : τ.val ∉ s₂.S := by rw [H₂.same_S]; exact hτ₁
  have hb₂ : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ s₂.S := by rw [H₂.same_S]; exact hb₁
  obtain ⟨s₃,R₃,r1,r2,r3,r4,r5,r6,r7⟩ := s₂.exists_ready hτ₂ hb₂
  have hτ₃ : τ.val ∉ s₃.S := by rw [r1]; exact hτ₂
  have hb₃ : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ s₃.S := by rw [r1]; exact hb₂
  have h3η : s₃.η₀ = st.η₀+η₁ := r4.trans H₂.eta
  have h0 : 0 ≤ s₃.η₀ := s₃.η₀_pos.le
  -- waves
  let θ := min (ζ^2/4) (min η₁ (tol/8))
  have hθ : 0 < θ := lt_min (by positivity) (lt_min hη₁ (by positivity))
  have c1 : θ ≤ ζ^2/4 := min_le_left _ _
  have c2 : θ ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : θ ≤ tol/8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s₄,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩ := s₃.prepare_axis τ hn hcodim R₃ hτ₃ hb₃
    (D₁ := D₁ ∩ s₃.extDom τ) (q1.inter (s₃.extDom_open τ hτ₃)) inter_subset_right
    (by rw [r5]; exact q3.mono inter_subset_left)
    (fun y hy => ⟨q4 (by rw [← r6]; exact hy),s₃.extAdm_sub τ hτ₃ hy⟩)
    (by rw [h3η]; linarith) (ζ^2/2) (by
      have h1 : 2*s₃.η₀ ≤ ζ/2 := by rw [h3η]; linarith
      have h2 := pow_le_pow_left₀ (by linarith) h1 2
      nlinarith [pow_pos hζ 2]) θ hθ
  have hτ₄ : τ.val ∉ s₄.S := by rw [u1]; exact hτ₃
  have hb₄ : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ s₄.S := by rw [u1]; exact hb₃
  have h4η : s₄.η₀ ≤ 5*η₁ := by rw [h3η] at u3; linarith
  obtain ⟨s₅,R₅,v1,v2,v3,v4,v5,v6,v7⟩ := s₄.exists_ready hτ₄ hb₄
  have hτ₅ : τ.val ∉ s₅.S := by rw [v1]; exact hτ₄
  have hb₅ : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ s₅.S := by rw [v1]; exact hb₄
  -- orthogonal tube form
  obtain ⟨s₆,T,O,ρ,R₆,w1,w2,w3,w4,w5,w6,w7,B,w8,hρ,w9⟩ := s₅.exists_coneBase hn hle R₅ hτ₅ hb₅
    (D₁ := (D₁ ∩ s₃.extDom τ) ∩ s₅.extDom τ)
    ((q1.inter (s₃.extDom_open τ hτ₃)).inter (s₅.extDom_open τ hτ₅)) inter_subset_right
    (by rw [v5]; exact u7.mono inter_subset_left)
    (fun y hy => ⟨u8 (by rw [← v6]; exact hy),s₅.extAdm_sub τ hτ₅ hy⟩)
    (by rw [v4]; linarith) (η := s₄.η₀+η₁) (by rw [v4]; linarith) (tol := tol/8) (by positivity)
  have hτ₆ : τ.val ∉ s₆.S := by rw [w1]; exact hτ₅
  have hb₆ : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ s₆.S := by rw [w1]; exact hb₅
  obtain ⟨prep,k0,k1,k2⟩ := B.exists_conical (st₀ := st) hn hcodim R₆ hτ₆ hb₆ hcof w8 hρ w9
    (by rw [w1,v1,u1,r1,H₂.same_S,p1]) (tol₁ := tol/2) (tol := tol) (by
      have e1 : s₆.P-st.P = (s₆.P-s₅.P)+((s₄.P-s₃.P)+(s₂.P-s₁.P)) := by
        rw [v2,r2,p2]; abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have := norm_add_le (s₄.P-s₃.P) (s₂.P-s₁.P)
      have := H₂.close
      linarith) (by linarith)
    (fun h => w5 (by rw [v2]; exact u6 (by rw [r2]; exact H₂.emb (by rw [p2]; exact h))))
    (ζ := ζ) (fun y hy v hv => by
      rw [w7 y hy v hv,v5]
      have hy' : y ∈ s₄.extAdm τ := by rw [← v6,← w6]; exact hy
      refine (u9 y hy' v (by rw [faceDir_eq_axSub]; exact hv)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [pow_pos hζ 2]) (sq_nonneg _))
    (lam := max (1/2) (1-ζ/2)) (lt_max_of_lt_left (by norm_num))
    (max_lt (by norm_num) (by linarith)) (lt_max_of_lt_right (by linarith)) hamp
    (by rw [w3]; linarith) (η := s₄.η₀+2*η₁) (by rw [w3]; linarith)
  refine ⟨prep,k0,?_,?_⟩
  · rw [k1,w2,v3,u2,r3,H₂.same_max,p3]; exact hm
  · rw [k2]; linarith

end PL

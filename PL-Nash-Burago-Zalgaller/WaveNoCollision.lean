module

public import ContactFrames
public import SecantLimit
public import SecantCluster

@[expose] public section

/-! The noncollision property for exterior maps whose derivatives have only
cluster values which are, on the contact directions, equal to the old
derivative and which do not lose any distance to the contact image. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

/-- Comparison of a derivative cluster value `B` with the old derivative `A`
relative to the space `T` of contact directions. -/
structure DerivCluster {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) (T : Submodule ℝ E) (κ : ℝ) (B : E →L[ℝ] F) : Prop where
  same : ∀ z ∈ T, B z = A z
  inner : ∀ z ∈ T, ∀ h, ⟪B z,B h⟫ = ⟪A z,A h⟫
  lower : ∀ v, ‖A v‖ ≤ κ*‖B v‖

variable {n N : ℕ} {X : Polyhedron n}

/-- Derivatives of the new exterior maps cluster only at admissible values,
and all their averages stay in one compact convex set. -/
def SkeletonState.WaveLimit (st : SkeletonState X N) (σ : X.K.faces)
    (V : ℕ → PL.𝔼 n → PL.𝔼 N) : Prop :=
  ∀ y₀ ∈ st.extAdm σ, ∃ S : Set (PL.𝔼 n →L[ℝ] PL.𝔼 N), Convex ℝ S ∧ IsCompact S ∧
    (∀ B ∈ S, DerivCluster (fderiv ℝ (st.extMap σ) y₀) (st.contactSpan σ y₀) 2 B) ∧
    ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ x : ℕ → PL.𝔼 n, Tendsto x atTop (𝓝 y₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B ∈ S,
        DerivCluster (fderiv ℝ (st.extMap σ) y₀) (st.contactSpan σ y₀) 1 B ∧
        Tendsto (fun j => fderiv ℝ (V (k (φ j))) (x (φ j))) atTop (𝓝 B)

set_option maxHeartbeats 1000000 in
theorem SkeletonState.ExteriorSequence.noCollision {st : SkeletonState X N} {σ : X.K.faces}
    {V : ℕ → PL.𝔼 n → PL.𝔼 N} {G : Set (PL.𝔼 n)} (A : st.ExteriorSequence σ V G)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hW : st.WaveLimit σ V) (hη : st.η₀ ≤ 1/8) : st.NoCollision σ V := by
  classical
  intro k hk y₀ hy₀ J K hJd hKd hJa hKa hne heq hJy hKy hpos
  have hd₀ := st.extAdm_sub σ hσ hy₀
  have hη0 := st.η₀_pos
  have hy₀' : y₀ ∈ st.adm σ (st.extMap σ) := by
    have h := hy₀
    rw [st.extAdm_eq σ hσ] at h
    exact h
  let D₀ := fderiv ℝ (st.extMap σ) y₀
  obtain ⟨r,L,W,α,hLr,hα⟩ := st.exists_contact_frame σ hσ y₀ hy₀
  obtain ⟨ell,hell⟩ := st.active_mass_functional σ hσ y₀ hy₀
  let I : Finset (Fin st.numMarks) := Finset.univ.filter fun i =>
    (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0
  have hIact : ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hspan : st.contactSpan σ y₀ = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y₀} := by
    unfold SkeletonState.contactSpan
    congr 1
    ext v
    constructor
    · rintro ⟨i,h1,h2,rfl⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,(hIact i hi).1,(hIact i hi).2,rfl⟩
  have hLT (z) : L z ∈ st.contactSpan σ y₀ := by rw [← hLr]; exact ⟨z,rfl⟩
  have hLα (i) (hi : i ∈ I) : L (α i) = X.chart σ (st.marks i).p-y₀ :=
    (hα i (hIact i hi).1 (hIact i hi).2).1
  -- the differential conditions of the old state
  have hcond : (∀ z, ‖z‖^2-‖D₀ (L z)‖^2 ≤ st.η₀^2*‖z‖^2) ∧ (∀ z, z ≠ 0 → ‖D₀ (L z)‖ < ‖z‖) ∧
      (∀ z, ‖W z-D₀ (L z)‖^2 ≤ st.η₀^2*(‖z‖^2-‖D₀ (L z)‖^2)) ∧
      ∀ h ∈ X.faceDir σ, (∀ z, ⟪L z,h⟫ = 0) → ∀ z s,
        |⟪D₀ (L z),D₀ h⟫| ≤ Real.sqrt (‖z‖^2-‖D₀ (L z)‖^2)*(st.η₀*‖D₀ h-D₀ (L s)‖) := by
    by_cases hI : I.Nonempty
    · have h1 := st.old_contact σ hσ y₀ hy₀' I hI hIact r L W (hLr.trans hspan)
        (fun i hi u hu => by
          have : u = α i := L.injective (hu.trans (hLα i hi).symm)
          rw [this]; exact (hα i (hIact i hi).1 (hIact i hi).2).2)
      exact ⟨h1.defect_bound,h1.defect_pos,h1.slope_bound,
        fun h hh hLh z s => st.old_fan σ hσ hbdry y₀ hy₀' I hI hIact r L (hLr.trans hspan) h hh hLh z s⟩
    · have hbot : st.contactSpan σ y₀ = ⊥ := by
        rw [hspan,Finset.not_nonempty_iff_eq_empty.mp hI]
        simp
      have h0 (z : PL.𝔼 r) : z = 0 := by
        have := hLT z
        rw [hbot,Submodule.mem_bot] at this
        exact L.injective (this.trans L.map_zero.symm)
      refine ⟨fun z => by simp [h0 z],fun z hz => (hz (h0 z)).elim,fun z => by simp [h0 z],
        fun h _ _ z s => by simp [h0 z]⟩
  obtain ⟨hc1,hc2,hc3,hc4⟩ := hcond
  have hηsq : st.η₀^2 ≤ (1/4)^2 := pow_le_pow_left₀ hη0.le (by linarith) 2
  have hdefnn (z) : 0 ≤ ‖z‖^2-‖D₀ (L z)‖^2 := by
    by_cases hz : z = 0
    · simp [hz]
    · have := hc2 z hz
      nlinarith [norm_nonneg (D₀ (L z)),norm_nonneg z]
  have hJU := A.tendsto_value hσ k hk _ y₀ hd₀ hJy
  have hKU := A.tendsto_value hσ k hk _ y₀ hd₀ hKy
  have hactI (i : st.faceMarks σ) (hi : ‖st.extMap σ y₀-(st.marks i.val).q‖ =
      ‖y₀-X.chart σ (st.marks i.val).p‖) : i.val ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,st.faceMarks_mem σ i,contactDefect_zero_iff.mpr hi⟩
  refine no_limit_collision (fun j => V (k j)) J K y₀ (st.extMap σ y₀) hJy hKy hJU hKU
    (fun j => ?_) hpos heq hne L W (fun i => α i.val) (ell ∘ₗ L.toLinearMap)
    (fun i hi => hLα i.val (hactI i hi))
    (fun i hi => (hα i.val (hIact _ (hactI i hi)).1 (hIact _ (hactI i hi)).2).2)
    (fun i hi => ?_) ?_
  · obtain ⟨c,_,hc1,hs⟩ := A.short (k j)
    have := hs _ (hJd j) _ (hKd j)
    rw [dist_eq_norm,dist_eq_norm] at this
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  · change ell (L (α i.val)) = 1
    rw [hLα i.val (hactI i hi)]
    exact hell i.val (st.faceMarks_mem σ i) (contactDefect_zero_iff.mpr hi)
  · intro φ hφ h u hh1 hh hu _
    have hφ' := hφ.tendsto_atTop
    obtain ⟨S,hSc,hSk,hS,hcl⟩ := hW y₀ hy₀
    obtain ⟨B,hB,hBu⟩ := secant_cluster (fun j => V (k (φ j))) S hSc hSk (st.extDom σ)
      (st.extDom_open σ hσ) (fun j => (A.smooth _).differentiableOn (by norm_num)) y₀ hd₀
      (fun χ hχ x hx => by
        obtain ⟨ψ,hψ,B,hB,_,hlim⟩ := hcl (fun j => k (φ (χ j)))
          (hk.comp (hφ'.comp hχ.tendsto_atTop)) x hx
        exact ⟨ψ,hψ,B,hB,hlim⟩)
      (fun j => (J (φ j)).y) (fun j => (K (φ j)).y) (hJy.comp hφ') (hKy.comp hφ') h u hh hu
    have hBc := hS B hB
    have hhdir : h ∈ X.faceDir σ := by
      have hcl : IsClosed (X.faceDir σ : Set (PL.𝔼 n)) := (X.faceDir σ).closed_of_finiteDimensional
      refine hcl.mem_of_tendsto hh (Eventually.of_forall fun j => ?_)
      exact (X.faceDir σ).smul_mem _ (AffineSubspace.vsub_mem_direction (hJa _) (hKa _))
    let a := LinearMap.adjoint L.toLinearMap h
    have ha (z) : ⟪L z,h⟫ = ⟪z,a⟫ := (LinearMap.adjoint_inner_right L.toLinearMap z h).symm
    have hLa : L a ∈ X.faceDir σ := st.contactSpan_le_faceDir σ hσ y₀ hy₀ (hLT a)
    have hBL (z) : B (L z) = D₀ (L z) := hBc.same _ (hLT z)
    have hperp (z) : ⟪L z,h-L a⟫ = 0 := by
      rw [inner_sub_right,L.inner_map_map,ha,sub_self]
    refine ⟨D₀.toLinearMap ∘ₗ L.toLinearMap,a,B (h-L a),ha,?_,?_,?_,hc2,?_,?_⟩
    · change u = D₀ (L a)+B (h-L a)
      rw [map_sub,hBL,hBu]; abel
    · intro h0
      have h1 := hBc.lower h
      rw [← hBu,h0,norm_zero,mul_zero] at h1
      have h2 : D₀ h = D₀ 0 := by rw [map_zero]; exact norm_le_zero_iff.mp h1
      have h3 := st.extMap_imm σ hσ y₀ hd₀ h2
      rw [h3,norm_zero] at hh1
      exact zero_ne_one hh1
    · exact fun z => (hc1 z).trans (mul_le_mul_of_nonneg_right hηsq (sq_nonneg _))
    · exact fun z => (hc3 z).trans (mul_le_mul_of_nonneg_right hηsq (hdefnn z))
    · intro z s
      change |⟪D₀ (L z),B (h-L a)⟫| ≤ Real.sqrt (‖z‖^2-‖D₀ (L z)‖^2)*((1/4)*‖B (h-L a)-D₀ (L s)‖)
      rw [← hBL z,hBc.inner _ (hLT z)]
      refine (hc4 (h-L a) ((X.faceDir σ).sub_mem hhdir hLa) hperp z s).trans ?_
      rw [hBL z]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have h1 := hBc.lower (h-L a-L s)
      rw [map_sub,map_sub B (h-L a),hBL s] at h1
      have h2 := mul_le_mul hη h1 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/8)
      linarith

end PL
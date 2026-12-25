module

public import AxisTransfer

@[expose] public section

/-! The orthogonal step together with the conditions along `τ`. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

namespace SkeletonState
variable {st : SkeletonState X N}

theorem extMap_diffAt (hτ : τ.val ∉ st.S) {y : PL.𝔼 n} (h : y ∈ st.extDom τ) :
    DifferentiableAt ℝ (st.extMap τ) y :=
  ((st.extMap_smooth τ hτ).differentiableOn (by norm_num)).differentiableAt
    ((st.extDom_open τ hτ).mem_nhds h)

/-- Derivative of a map in orthogonal tube form at a point of `τ`. -/
theorem fderiv_tube_form (h : τ.val ⊆ σ.val) {A : PL.𝔼 n → PL.𝔼 N} {T : PL.𝔼 n → X.Fam N}
    (hT : Differentiable ℝ T) {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val)
    (hA : DifferentiableAt ℝ A (X.chart τ x)) {V : PL.𝔼 n → PL.𝔼 N} {O : Set (PL.𝔼 n)}
    (hO : IsOpen O) (hxO : X.chart τ x ∈ O) {ρ : ℝ} (hρ : 0 < ρ)
    (hV : ∀ y, X.foot τ σ y ∈ O → ‖X.perp τ σ y‖ ≤ ρ →
      V y = A (X.foot τ σ y)+T (X.foot τ σ y) σ (X.perp τ σ y)) (z : PL.𝔼 n) :
    fderiv ℝ V (X.chart σ x) z = fderiv ℝ A (X.chart τ x) (X.footLin τ σ z)+
      T (X.chart τ x) σ (X.perpLin τ σ z) := by
  have f0 : X.foot τ σ (X.chart σ x) = X.chart τ x := foot_axis h hx
  have p0 : X.perp τ σ (X.chart σ x) = 0 := perp_axis hx
  have h1 : HasFDerivAt (fun y => A (X.foot τ σ y)) ((fderiv ℝ A (X.chart τ x)).comp (X.footLin τ σ))
      (X.chart σ x) :=
    HasFDerivAt.comp (g := A) (X.chart σ x) (by rw [f0]; exact hA.hasFDerivAt) (hasFDerivAt_foot _)
  have hTσ : Differentiable ℝ fun s => T s σ := differentiable_pi.mp hT σ
  have h2 : HasFDerivAt (fun y => T (X.foot τ σ y) σ)
      ((fderiv ℝ (fun s => T s σ) (X.chart τ x)).comp (X.footLin τ σ)) (X.chart σ x) :=
    HasFDerivAt.comp (g := fun s => T s σ) (X.chart σ x)
      (by rw [f0]; exact (hTσ _).hasFDerivAt) (hasFDerivAt_foot _)
  have h3 := h1.add (h2.clm_apply (hasFDerivAt_perp (τ := τ) (σ := σ) (X.chart σ x)))
  have h4 : V =ᶠ[𝓝 (X.chart σ x)] (fun y => A (X.foot τ σ y))+
      fun y => T (X.foot τ σ y) σ (X.perp τ σ y) := by
    have e1 : ∀ᶠ y in 𝓝 (X.chart σ x), X.foot τ σ y ∈ O :=
      (foot_continuous (X := X) (τ := τ) (σ := σ)).continuousAt.eventually
        (hO.mem_nhds (by rw [f0]; exact hxO))
    have e2 : ∀ᶠ y in 𝓝 (X.chart σ x), ‖X.perp τ σ y‖ < ρ :=
      (perp_continuous (X := X) (τ := τ) (σ := σ)).norm.continuousAt.eventually
        (gt_mem_nhds (by change ‖X.perp τ σ (X.chart σ x)‖ < ρ; rw [p0,norm_zero]; exact hρ))
    filter_upwards [e1,e2] with y h5 h6
    exact hV y h5 h6.le
  rw [h4.fderiv_eq,h3.fderiv,f0,p0]
  simp

/-- The orthogonal step. All data along `τ` are preserved. -/
theorem axis_orth (hn : 0 < n) (hle : n ≤ N) (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) {D₁ K : Set (PL.𝔼 n)} (hD : IsOpen D₁)
    (hD₁ : D₁ ⊆ st.extDom τ) (hA : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁) (hK : IsCompact K) (hKD : K ⊆ D₁)
    {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (h4 : st.η₀ ≤ 1/4) {η : ℝ} (hη : st.η₀ < η) {tol : ℝ}
    (htol : 0 < tol) {η₁ : ℝ} (hC : st.ContactOK τ (st.extMap τ) η₁)
    (hF : st.FanOK τ (st.extMap τ) η₁) :
    ∃ (V : X.K.faces → PL.𝔼 n → PL.𝔼 N) (st' : SkeletonState X N),
      st.MultiReplaced st' V η tol ∧ st'.ContactOK τ (st'.extMap τ) η₁ ∧
      st'.FanOK τ (st'.extMap τ) η₁ ∧ ContDiffOn ℝ ∞ₛ (st'.extMap τ) D₁ ∧
      (∀ y ∈ X.axPlane τ, st'.extMap τ y = st.extMap τ y) ∧
      (∀ y ∈ st.extDom τ, y ∈ X.axPlane τ → ∀ v ∈ X.axSub τ τ,
        fderiv ℝ (st'.extMap τ) y v = fderiv ℝ (st.extMap τ) y v) ∧
      ∀ s ∈ K, s ∈ X.axPlane τ → st'.OrthAt τ (2*ν) s := by
  obtain ⟨V,st',T,H,t1,t2,t3,t4,t5,t6,O,o1,o2,ρ,hρ,o3⟩ :=
    orthogonalize hn hle R hτ hbdry hD hD₁ hA hK hKD hν hν1 h4 hη htol
  have hmap : st'.extMap τ = V τ := by rw [H.map]
  have hτ' : τ.val ∉ st'.S := by rw [H.same_S]; exact hτ
  have hdom : st'.extDom τ = st.extDom τ := by rw [H.dom]
  have hval : ∀ y ∈ X.axPlane τ, st'.extMap τ y = st.extMap τ y := fun y hy => by
    rw [hmap]; exact t5 y hy
  have hder : ∀ y ∈ st.extDom τ, y ∈ X.axPlane τ → ∀ v ∈ X.axSub τ τ,
      fderiv ℝ (st'.extMap τ) y v = fderiv ℝ (st.extMap τ) y v := fun y hy hp v hv =>
    fderiv_plane hp hv (Eventually.of_forall fun z hz => hval z hz)
      (extMap_diffAt hτ' (by rw [hdom]; exact hy)) (extMap_diffAt hτ hy)
  have hadm : ∀ y ∈ st.adm τ (st.extMap τ), ∀ w ∈ X.axSub τ τ,
      fderiv ℝ (st'.extMap τ) y w = fderiv ℝ (st.extMap τ) y w :=
    fun y hy w hw => hder y hy.1 (simplex_plane hy.2.1) w hw
  refine ⟨V,st',H,ContactOK.transfer H.marks hdom hval hτ hadm hC,
    FanOK.transfer H.marks hdom hval hτ hadm hF,by rw [hmap]; exact t6,hval,hder,?_⟩
  intro s hs hp σ h
  have hsD := hD₁ (hKD hs)
  have hx := (R s hsD hp).1
  have hc : X.chart τ (X.axPt τ s) = s := chart_axPt hp
  have h5 (z) := fderiv_tube_form (X := X) h (t1.differentiable (by simp)) hx
    (A := st.extMap τ) (by rw [hc]; exact extMap_diffAt hτ hsD) o1 (by rw [hc]; exact o2 hs) hρ (o3 σ h) z
  rw [hc] at h5
  refine ⟨T s σ,fun z => ((T s σ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (t3 s σ) (norm_nonneg _)),
    fun z w hw => ?_,fun z => ?_⟩
  · rw [hder s hsD hp w hw]; exact t4 s hsD σ z w hw
  · rw [H.map,h5]
    congr 1
    rw [← H.map]; exact (hder s hsD hp _ (footLin_mem h z)).symm

section Small
variable {C : Set (PL.𝔼 n)} {r₀ : ℝ} {U : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}

/-- Perturbations which are small together with the derivatives. -/
theorem small_tube (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ)
    (hz : ∀ σ : X.K.faces, ¬τ.val ⊆ σ.val → ∀ m y, U m σ y = 0)
    (hs : ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 0) ∧ (∀ m, L m ≤ r₀) ∧ ∀ σ : X.K.faces, τ.val ⊆ σ.val →
      ∀ m y, U m σ y ≠ 0 → ‖X.perp τ σ y‖ ≤ L m ∧ X.foot τ σ y ∈ C)
    (hsm : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ m, ContDiff ℝ 2 (U m σ))
    (hco : ∀ m, ∀ σ θ : X.K.faces, τ.val ⊆ σ.val → τ.val ⊆ θ.val → ∀ x, x ∈ simplex σ.val →
      x ∈ simplex θ.val → U m σ (X.chart σ x) = U m θ (X.chart θ x))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h0 : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ m y, ‖U m σ y‖ ≤ ε m)
    (h1 : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ m y, ‖fderiv ℝ (U m σ) y‖ ≤ ε m) :
    st.TubePert τ C r₀ none U (fun _ _ => {0}) st.η₀ := by
  have hlip (σ : X.K.faces) (h : τ.val ⊆ σ.val) (m) (y z) : ‖U m σ y-U m σ z‖ ≤ ε m*‖y-z‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => (hsm σ h m).differentiable (by norm_num) w) (fun w _ => h1 σ h m w)
      convex_univ (mem_univ z) (mem_univ y)
  refine ⟨hz,hs,⟨ε,hε,h0⟩,fun m σ θ a b x hx hx' _ => hco m σ θ a b x hx hx',
    fun σ h m => (hsm σ h m).contDiffOn,?_,?_,?_,?_,?_⟩
  · intro σ h
    have hσ := st.coface_not_mem hτ h
    obtain ⟨c,c0,c1,hc⟩ := st.extMap_strict_short σ hσ
    refine ⟨(1+c)/2,by linarith,fun s hs hp => ?_⟩
    have hd := (R s (hCD s hs hp) hp).2.2 σ h
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (st.extDom_open σ hσ) _ hd
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hε.eventually (gt_mem_nhds (by linarith : 0 < (1-c)/2))] with m hm y z hy hz
    have b1 := hc y (hsub hy) z (hsub hz)
    have b2 := hlip σ h m y z
    rw [dist_eq_norm] at b1 ⊢
    rw [dist_eq_norm] at b1 ⊢
    have e : st.newMap U m σ y-st.newMap U m σ z =
      (st.extMap σ y-st.extMap σ z)+(U m σ y-U m σ z) := by simp only [newMap]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right hm.le (norm_nonneg (y-z))
    linarith
  · intro σ h s hs hp k hk y _ _
    refine ⟨id,strictMono_id,0,rfl,?_⟩
    exact squeeze_zero_norm (fun j => h1 σ h _ _) (hε.comp hk)
  · rintro σ h s hs hp _ rfl
    rw [add_zero]
    exact st.extMap_imm σ (st.coface_not_mem hτ h) _ ((R s (hCD s hs hp) hp).2.2 σ h)
  · rintro σ h x hx _ _ _ rfl i hi hc; rfl
  · intro σ θ a b x hx had hxC
    have hp : X.axPt τ (X.chart τ x) = x := axPt_chart hx
    have hd : ∀ ω : X.K.faces, τ.val ⊆ ω.val → X.chart ω x ∈ st.extDom ω := fun ω ho => by
      have := (R _ (hCD _ hxC (chart_mem_plane hx)) (chart_mem_plane hx)).2.2 ω ho
      rwa [hp] at this
    have hσ := st.coface_not_mem hτ a
    have hθ := st.coface_not_mem hτ b
    have haσ := (st.adm_face_trace σ τ hσ a x hx).mpr had
    have hxσ := simplex_mono a hx
    have hxθ := simplex_mono b hx
    obtain ⟨c,hc,hlow⟩ := st.incident_secant_lower x
    obtain ⟨C₁,hC₁,htube⟩ := exists_tube_lip (X := X) a b
    refine ⟨c,hc,fun e he => ⟨1,one_pos,?_⟩⟩
    have hl : Tendsto (fun m => ε m*C₁) atTop (𝓝 0) := by
      have := hε.mul_const C₁; rwa [zero_mul] at this
    filter_upwards [hl.eventually (gt_mem_nhds he)] with m hm y hy z hz _ _
    have hu := sub_mem_sector hxσ hy
    have hv := sub_mem_sector hxθ hz
    refine ⟨0,?_,?_,?_⟩
    · obtain ⟨-,-,p,hp1,hp2,-,hp3⟩ := htube y hy z hz
      have b1 := hlip σ a m (X.chart σ y) (X.chart σ p)
      have b2 := hlip θ b m (X.chart θ p) (X.chart θ z)
      have b3 := hco m σ θ a b p hp1 hp2
      have hε0 : 0 ≤ ε m := (norm_nonneg _).trans (h0 σ a m 0)
      have e1 : U m σ (X.chart σ y)-U m θ (X.chart θ z)-0 =
          (U m σ (X.chart σ y)-U m σ (X.chart σ p))+(U m θ (X.chart θ p)-U m θ (X.chart θ z)) := by
        rw [b3]; abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have b4 := mul_le_mul_of_nonneg_left hp3 hε0
      have b5 := mul_le_mul_of_nonneg_right hm.le (norm_nonneg (y-z))
      linarith
    · have := hlow σ θ hσ hθ hxσ hxθ haσ ((st.adm_face_trace θ τ hθ b x hx).mpr had)
        (hd σ a) (hd θ b) _ hu _ hv
      rw [sub_sub_sub_cancel_right] at this
      rw [add_zero]; exact this
    · rw [add_zero]; exact st.pair_bound hσ hθ hxσ hxθ haσ hu hv

end Small
end SkeletonState
end PL
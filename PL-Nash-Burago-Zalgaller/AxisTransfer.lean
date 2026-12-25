module

public import WaveLim
public import Orthogonalize
public import WaveTools

@[expose] public section

/-! One wave along `τ` in the presence of cofaces, committed as a new state
together with the conditions on the map of `τ` itself. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

theorem plane_add {s w : PL.𝔼 n} (hs : s ∈ X.axPlane τ) (hw : w ∈ X.axSub τ τ) (t : ℝ) :
    s+t • w ∈ X.axPlane τ := by
  change s+t • w-X.chart τ (X.ctr τ) ∈ X.axSub τ τ
  have : s+t • w-X.chart τ (X.ctr τ) = (s-X.chart τ (X.ctr τ))+t • w := by abel
  rw [this]; exact Submodule.add_mem _ hs (Submodule.smul_mem _ _ hw)

theorem foot_self {s : PL.𝔼 n} (hs : s ∈ X.axPlane τ) : X.foot τ τ s = s ∧ X.perp τ τ s = 0 := by
  have h1 : τ.val ⊆ τ.val := Finset.Subset.refl _
  have e0 : X.perp τ τ s = 0 := perpLin_of_mem hs
  have := tube_point (X := X) h1 s
  rw [e0,add_zero,chart_axPt (foot_mem_plane h1 s)] at this
  exact ⟨this,e0⟩

theorem footLin_self {w : PL.𝔼 n} (hw : w ∈ X.axSub τ τ) : X.footLin τ τ w = w := by
  obtain ⟨u,hu,rfl⟩ := hw
  exact footLin_lin (Finset.Subset.refl _) hu

/-- Longitudinal derivatives depend only on the values along `τ`. -/
theorem fderiv_plane {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : PL.𝔼 n → F}
    {s w : PL.𝔼 n} (hs : s ∈ X.axPlane τ) (hw : w ∈ X.axSub τ τ)
    (h : ∀ᶠ y in 𝓝 s, y ∈ X.axPlane τ → f y = g y) (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g s) : fderiv ℝ f s w = fderiv ℝ g s w := by
  have hl : HasDerivAt (fun t : ℝ => s+t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add s
  have e0 : s+(0:ℝ) • w = s := by rw [zero_smul,add_zero]
  have h1 : HasDerivAt (fun t : ℝ => f (s+t • w)) (fderiv ℝ f s w) 0 :=
    HasFDerivAt.comp_hasDerivAt (0:ℝ) (by rw [e0]; exact hf.hasFDerivAt) hl
  have h2 : HasDerivAt (fun t : ℝ => g (s+t • w)) (fderiv ℝ g s w) 0 :=
    HasFDerivAt.comp_hasDerivAt (0:ℝ) (by rw [e0]; exact hg.hasFDerivAt) hl
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hc : Tendsto (fun t : ℝ => s+t • w) (𝓝 0) (𝓝 s) := by
    have := hl.continuousAt.tendsto; rwa [e0] at this
  filter_upwards [hc.eventually h] with t ht
  exact ht (plane_add hs hw t)

namespace SkeletonState

/-- The marks of two states agree. -/
def SameMarks (st st' : SkeletonState X N) : Prop :=
  ∀ p q, (∃ i, (st'.marks i).p = p ∧ (st'.marks i).q = q) ↔ ∃ i, (st.marks i).p = p ∧ (st.marks i).q = q

section Transfer
variable {st st' : SkeletonState X N} (hm : st.SameMarks st') (hd : st'.extDom τ = st.extDom τ)
  {V V' : PL.𝔼 n → PL.𝔼 N} (hV : ∀ y ∈ X.axPlane τ, V' y = V y)

theorem contactDefect_congr {mk mk' : SkeletonMark X N} {y : PL.𝔼 n} (h : V' y = V y)
    (hp : mk'.p = mk.p) (hq : mk'.q = mk.q) : contactDefect X τ V' mk' y = contactDefect X τ V mk y := by
  unfold contactDefect; rw [h,hp,hq]

theorem simplex_plane {y : PL.𝔼 n} (h : y ∈ X.chart τ '' simplex τ.val) : y ∈ X.axPlane τ := by
  obtain ⟨x,hx,rfl⟩ := h; exact chart_mem_plane hx

include hm hd hV in
theorem adm_transfer_marks : st'.adm τ V' = st.adm τ V := by
  ext y
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨hd ▸ h1,h2,fun i hi => ?_⟩
    obtain ⟨j,hp,hq⟩ := (hm _ _).mpr ⟨i,rfl,rfl⟩
    rw [← contactDefect_congr (hV y (simplex_plane h2)) hp hq]
    exact h3 j (by rw [hp]; exact hi)
  · rintro ⟨h1,h2,h3⟩
    refine ⟨hd ▸ h1,h2,fun i hi => ?_⟩
    obtain ⟨j,hp,hq⟩ := (hm _ _).mp ⟨i,rfl,rfl⟩
    rw [← contactDefect_congr (hV y (simplex_plane h2)).symm hp hq]
    exact h3 j (by rw [hp]; exact hi)

include hm hV in
/-- A family of active marks can be moved to the other state. -/
theorem active_transfer {y : PL.𝔼 n} (hy : y ∈ X.axPlane τ) (I : Finset (Fin st'.numMarks))
    (hI : ∀ i ∈ I, (st'.marks i).p ∈ simplex τ.val ∧ contactDefect X τ V' (st'.marks i) y = 0) :
    ∃ J : Finset (Fin st.numMarks), (I.Nonempty → J.Nonempty) ∧
      (∀ i ∈ J, (st.marks i).p ∈ simplex τ.val ∧ contactDefect X τ V (st.marks i) y = 0) ∧
      (∀ i ∈ J, ∃ j ∈ I, (st'.marks j).p = (st.marks i).p ∧ (st'.marks j).q = (st.marks i).q) ∧
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart τ (st'.marks i).p-y} =
        {v : PL.𝔼 n | ∃ i ∈ J, v = X.chart τ (st.marks i).p-y} := by
  classical
  have h (i : Fin st'.numMarks) := (hm (st'.marks i).p (st'.marks i).q).mp ⟨i,rfl,rfl⟩
  choose f hp hq using h
  refine ⟨I.image f,fun hn => hn.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    refine ⟨by rw [hp]; exact (hI j hj).1,?_⟩
    rw [contactDefect_congr (hV y hy).symm (hp j) (hq j)]; exact (hI j hj).2
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,hj,(hp j).symm,(hq j).symm⟩
  · ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨f i,Finset.mem_image_of_mem f hi,by rw [hp]⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨j,hj,by rw [hp]⟩

theorem range_axSub (hτ : τ.val ∉ st.S) {y : PL.𝔼 n} (hy : y ∈ X.chart τ '' simplex τ.val)
    {I : Finset (Fin st.numMarks)} (hI : ∀ i ∈ I, (st.marks i).p ∈ simplex τ.val) {r : ℕ}
    {L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n} (hL : LinearMap.range L.toLinearMap = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart τ (st.marks i).p-y}) (u : PL.𝔼 r) : L u ∈ X.axSub τ τ := by
  have h3 : L u ∈ LinearMap.range L.toLinearMap := ⟨u,rfl⟩
  rw [hL] at h3
  refine Submodule.span_le.mpr ?_ h3
  rintro v ⟨i,hi,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hy
  rw [← X.lin_sub]; exact lin_mem_axSub (sub_mem_faceSpan (hI i hi) hx)

variable (hτ : τ.val ∉ st.S)
  (hD : ∀ y ∈ st.adm τ V, ∀ w ∈ X.axSub τ τ, fderiv ℝ V' y w = fderiv ℝ V y w)
include hm hd hV hτ hD

theorem ContactOK.transfer {η : ℝ} (h : st.ContactOK τ V η) : st'.ContactOK τ V' η := by
  intro y hy I hn hI r L W hL hW
  rw [adm_transfer_marks hm hd hV] at hy
  have hyp := simplex_plane hy.2.1
  obtain ⟨J,j1,j2,j3,j4⟩ := active_transfer hm hV hyp I hI
  rw [j4] at hL
  have h1 := h y hy J (j1 hn) j2 r L W hL (fun i hi u hu => by
    obtain ⟨j,hj,e1,e2⟩ := j3 i hi
    rw [← e2,← hV y hyp]
    exact hW j hj u (by rw [e1]; exact hu))
  have h2 (u) : fderiv ℝ V' y (L u) = fderiv ℝ V y (L u) :=
    hD y hy _ (range_axSub hτ hy.2.1 (fun i hi => (j2 i hi).1) hL u)
  exact ⟨fun u => by rw [h2]; exact h1.defect_bound u,fun u hu => by rw [h2]; exact h1.defect_pos u hu,
    fun u => by rw [h2]; exact h1.slope_bound u⟩

theorem FanOK.transfer {η : ℝ} (h : st.FanOK τ V η) : st'.FanOK τ V' η := by
  intro y hy I hn hI r L hL k hk hLk z s
  rw [adm_transfer_marks hm hd hV] at hy
  have hyp := simplex_plane hy.2.1
  obtain ⟨J,j1,j2,j3,j4⟩ := active_transfer hm hV hyp I hI
  rw [j4] at hL
  have h1 := h y hy J (j1 hn) j2 r L hL k hk hLk z s
  have h2 (u) : fderiv ℝ V' y (L u) = fderiv ℝ V y (L u) :=
    hD y hy _ (range_axSub hτ hy.2.1 (fun i hi => (j2 i hi).1) hL u)
  rw [h2,h2,hD y hy k (by rw [← faceDir_eq_axSub]; exact hk)]
  exact h1

end Transfer
end SkeletonState
end PL
module

public import AxisSmooth
public import AxisWave

@[expose] public section

/-! A finite plan of waves along a face with cofaces. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {st : SkeletonState X N} {τ : X.K.faces} {κ : ℝ}

/-- The state `st'` realizes the waves `ws` along `τ` with total error `θ`. -/
structure SkeletonState.AxReached (st st' : SkeletonState X N) (τ : X.K.faces) {κ : ℝ}
    (ws : List (st.PlanWave τ κ)) (D₁ : Set (PL.𝔼 n)) (θ : ℝ) : Prop where
  same_S : st'.S = st.S
  same_max : st'.maxActiveMarks = st.maxActiveMarks
  eta : st'.η₀ ≤ 2*st.η₀+3*θ
  dom : st'.extDom = st.extDom
  marks : st.SameMarks st'
  contact : st'.ContactOK τ (st'.extMap τ) (st.η₀+θ)
  fan : st'.FanOK τ (st'.extMap τ) (st.η₀+θ)
  smooth : ContDiffOn ℝ ∞ₛ (st'.extMap τ) D₁
  near : ∀ y ∈ X.axPlane τ, ‖st'.extMap τ y-st.extMap τ y‖ ≤ θ
  far : ∀ y ∈ X.axPlane τ, (∀ w ∈ ws, y ∉ w.K) → st'.extMap τ y = st.extMap τ y
  close : ‖st'.P-st.P‖ ≤ θ
  emb : IsEmbedding st.P → IsEmbedding st'.P
  lower : ∀ y ∈ st.extDom τ, y ∈ X.axPlane τ → ∀ v ∈ X.axSub τ τ,
    ‖fderiv ℝ (st.extMap τ) y v‖^2+planForm ws y v-θ*‖v‖^2 ≤ ‖fderiv ℝ (st'.extMap τ) y v‖^2
  upper : ∀ y ∈ st.extDom τ, y ∈ X.axPlane τ → ∀ v ∈ X.axSub τ τ,
    ‖fderiv ℝ (st'.extMap τ) y v‖^2 ≤ ‖fderiv ℝ (st.extMap τ) y v‖^2+planForm ws y v+θ*‖v‖^2

theorem SkeletonState.AxReached.refl (st : SkeletonState X N) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) (κ : ℝ) {D₁ : Set (PL.𝔼 n)}
    (hs : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁) :
    st.AxReached st τ ([] : List (st.PlanWave τ κ)) D₁ 0 where
  same_S := rfl
  same_max := rfl
  eta := by linarith [st.η₀_pos]
  dom := rfl
  marks := fun _ _ => Iff.rfl
  contact := by rw [add_zero]; exact st.old_contact τ hτ
  fan := by rw [add_zero]; exact st.old_fan τ hτ hbdry
  smooth := hs
  near := fun y _ => by simp
  far := fun _ _ _ => rfl
  close := by simp
  emb := id
  lower := fun y _ _ v _ => by rw [planForm_nil]; linarith
  upper := fun y _ _ v _ => by rw [planForm_nil]; linarith

/-- A wave directed along `τ` within the smooth part of the domain. -/
def SkeletonState.PlanWave.Along (w : st.PlanWave τ κ) (D₁ : Set (PL.𝔼 n)) : Prop :=
  w.K ⊆ D₁ ∧ ∃ y ∈ w.K, y ∈ X.axPlane τ

set_option maxHeartbeats 1000000 in
theorem SkeletonState.AxReached.step {st₁ : SkeletonState X N} {ws : List (st.PlanWave τ κ)}
    {D₁ : Set (PL.𝔼 n)} {θ : ℝ} (R : st.AxReached st₁ τ ws D₁ θ) (hn : 0 < n) (hcodim : n < N)
    (hR : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) (hD : IsOpen D₁) (hD₁ : D₁ ⊆ st.extDom τ)
    (w : st.PlanWave τ κ) (hw : w.Along D₁)
    (t : ℝ) (ht1 : t ≤ 1/32) (hθ0 : 0 ≤ θ) (hθκ : θ < κ) (hη : st.η₀+θ ≤ 1/32)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/4) (hδt : δ^4 < t) (μ : ℝ) (hμ : 0 < μ) (hθμ : θ ≤ μ/2)
    (hμA : ∀ y ∈ w.K, ∀ v, μ*‖v‖^2 ≤ ‖fderiv ℝ (st.extMap τ) y v‖^2)
    (hsize : ∀ y ∈ w.K, ∀ v, w.form y v ≤ δ^2*(μ/2)*‖v‖^2)
    (c₀ : ℝ) (hc0 : 0 ≤ c₀) (hcθ : (1+2*δ)^2*(c₀+θ) < 1)
    (hc : ∀ y ∈ w.K, ∀ v, ‖fderiv ℝ (st.extMap τ) y v‖^2+planForm (w :: ws) y v ≤ c₀*‖v‖^2) :
    ∃ st₂, st.AxReached st₂ τ (w :: ws) D₁ (θ+t) := by
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hδt
  have he0 := st.η₀_pos
  have hτ₁ : τ.val ∉ st₁.S := by rw [R.same_S]; exact hτ
  have hbdry₁ : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st₁.S := by rw [R.same_S]; exact hbdry
  have hR₁ : st₁.AxisReady τ := hR.of_same R.same_S R.dom
  have hD₁₁ : D₁ ⊆ st₁.extDom τ := by rw [R.dom]; exact hD₁
  -- the orthogonal step
  let s := t/4
  have hs : 0 < s := by simp only [s]; positivity
  let gap := 1-(1+2*δ)^2*(c₀+θ)
  have hgap : 0 < gap := by simp only [gap]; linarith
  let ν := min (1/2) (gap/8)
  have hν : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν1 : ν ≤ 1/2 := min_le_left _ _
  have hν2 : ν ≤ gap/8 := min_le_right _ _
  obtain ⟨V₁,st₂,H₂,c2,f2,s2,v2,d2,o2⟩ := axis_orth hn hcodim.le hR₁ hτ₁ hbdry₁ hD hD₁₁ R.smooth w.compact
    hw.1 hν (by linarith) (by linarith [R.eta] : st₁.η₀ ≤ 1/4) (lt_add_of_pos_right _ hs) hs R.contact R.fan
  have hτ₂ : τ.val ∉ st₂.S := by rw [H₂.same_S]; exact hτ₁
  have hbdry₂ : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st₂.S := by rw [H₂.same_S]; exact hbdry₁
  have hdom₂ : st₂.extDom = st.extDom := H₂.dom.trans R.dom
  have hR₂ : st₂.AxisReady τ := hR.of_same (H₂.same_S.trans R.same_S) hdom₂
  have hd2 (y) (hy : y ∈ st.extDom τ) (hp : y ∈ X.axPlane τ) (v) (hv : v ∈ X.axSub τ τ) :
      fderiv ℝ (st₂.extMap τ) y v = fderiv ℝ (st₁.extMap τ) y v :=
    d2 y (by rw [R.dom]; exact hy) hp v hv
  have hlow (y) (hy : y ∈ w.K) (hp : y ∈ X.axPlane τ) (v) (hv : v ∈ X.axSub τ τ) :
      μ/2*‖v‖^2 ≤ ‖fderiv ℝ (st₂.extMap τ) y v‖^2 := by
    have h1 := R.lower y (w.sub hy) hp v hv
    have h2 := hμA y hy v
    have h3 := planForm_nonneg ws y v
    have h4 := mul_le_mul_of_nonneg_right hθμ (sq_nonneg ‖v‖)
    rw [hd2 y (w.sub hy) hp v hv]
    linarith
  have hup (y) (hy : y ∈ w.K) (hp : y ∈ X.axPlane τ) (v) (hv : v ∈ X.axSub τ τ) :
      ‖fderiv ℝ (st₂.extMap τ) y v‖ ≤ Real.sqrt (c₀+θ)*‖v‖ := by
    have h1 := R.upper y (w.sub hy) hp v hv
    have h2 := hc y hy v
    have h3 := w.form_nonneg y v
    rw [planForm_cons] at h2
    rw [hd2 y (w.sub hy) hp v hv]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    linarith
  have hmk (i : Fin st₂.numMarks) : ∃ j : Fin st.numMarks,
      (st.marks j).p = (st₂.marks i).p ∧ (st.marks j).q = (st₂.marks i).q :=
    (R.marks _ _).mp ((H₂.marks _ _).mp ⟨i,rfl,rfl⟩)
  -- the wave
  have hform (y v) : w.form y v = (w.a y*fderiv ℝ w.ψ y v)^2 := rfl
  let t' := min s (t-δ^4)
  have ht' : 0 < t' := lt_min hs (by linarith)
  have hδ' : 0 < 1-2*δ := by linarith
  have hq2 : (st.η₀+θ)/(1-2*δ) ≤ 2*(st.η₀+θ) := by
    rw [div_le_iff₀ hδ']; nlinarith
  obtain ⟨V₃,st₃,H₃,c3,f3,s3,r3,n3,m3⟩ := axis_wave hn hcodim hR₂ hτ₂ hbdry₂ (D₁ := D₁) (K := w.K)
    (by rw [hdom₂]; exact hD₁) s2 w.compact w.convex hw.2 (by rw [hdom₂]; exact w.sub)
    (by positivity : 0 ≤ st.η₀+θ) c2 f2 (ν := 2*ν) (c₁ := Real.sqrt (c₀+θ)) (δ := δ) (by positivity) o2
    (Real.sqrt_nonneg _) hup hδ0 hδ1
    (by
      rw [mul_pow,Real.sq_sqrt (by linarith)]
      have h1 : (2*ν)^2 ≤ gap/4 := by nlinarith
      have h2 : (1+2*δ)^2*(c₀+θ) = 1-gap := by simp only [gap]; ring
      rw [h2]; linarith)
    w.ψ w.a w.smooth w.cont w.supp
    (by
      intro y hy hp v hv
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow δ,← hform]
      have h1 := mul_le_mul_of_nonneg_left (hlow y hy hp v hv) (sq_nonneg δ)
      have h2 := hsize y hy v
      linarith)
    (by
      intro y hyA hy z hz
      have hp := st₂.adm_plane hτ₂ hyA
      have hle : st₂.contactSpan τ y ≤ LinearMap.ker (fderiv ℝ w.ψ y).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro v ⟨i,hi,h0,rfl⟩
        change fderiv ℝ w.ψ y _ = 0
        obtain ⟨j,hjp,hjq⟩ := hmk i
        have hk := w.kill y hy j (by rw [hjp]; exact hi)
        rw [hjp,hjq] at hk
        rcases hk with h | h
        · exact h
        · exfalso
          have h1 := contactDefect_zero_iff.mp h0
          have h2 := R.near y hp
          rw [v2 y hp] at h1
          have h3 := norm_sub_le_norm_sub_add_norm_sub (st₁.extMap τ y) (st.extMap τ y) (st₂.marks i).q
          linarith
      have : fderiv ℝ w.ψ y z = 0 := hle hz
      rw [this,mul_zero])
    (η' := max (st₁.η₀+s) ((st.η₀+θ)/(1-2*δ))) (η := max (st₁.η₀+s) ((st.η₀+θ)/(1-2*δ))+s)
    (η₂ := st.η₀+(θ+t)) (by rw [H₂.eta]; exact le_max_left _ _) (le_max_right _ _)
    (max_le (by have := R.eta; simp only [s]; linarith) (by linarith)) (lt_add_of_pos_right _ hs)
    (by linarith) ht'
  have hs4 : 4*s = t := by simp only [s]; ring
  have t1 : t' ≤ s := min_le_left _ _
  have t2 : t' ≤ t-δ^4 := min_le_right _ _
  have hδ4 : 0 ≤ δ^4 := by positivity
  refine ⟨st₃,?_,?_,?_,?_,?_,c3,f3,s3,?_,?_,?_,?_,?_,?_⟩
  · exact H₃.same_S.trans (H₂.same_S.trans R.same_S)
  · exact H₃.same_max.trans (H₂.same_max.trans R.same_max)
  · rw [H₃.eta]
    have h1 := R.eta
    have h2 : max (st₁.η₀+s) ((st.η₀+θ)/(1-2*δ)) ≤ 2*st.η₀+3*θ+s := max_le (by linarith) (by linarith)
    linarith
  · exact H₃.dom.trans hdom₂
  · exact fun p q => (H₃.marks p q).trans ((H₂.marks p q).trans (R.marks p q))
  · intro y hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub (st₃.extMap τ y) (st₂.extMap τ y) (st.extMap τ y)
    have h2 := n3 y hy
    have h3 := R.near y hy
    rw [v2 y hy] at h1 h2
    linarith
  · intro y hy h
    rw [r3 y hy (h w List.mem_cons_self),v2 y hy]
    exact R.far y hy fun w' hw' => h w' (List.mem_cons_of_mem _ hw')
  · have h1 := norm_sub_le_norm_sub_add_norm_sub st₃.P st₂.P st.P
    have h2 := norm_sub_le_norm_sub_add_norm_sub st₂.P st₁.P st.P
    linarith [H₃.close,H₂.close,R.close]
  · exact fun h => H₃.emb (H₂.emb (R.emb h))
  · intro y hy hp v hv
    have h1 := (m3 y (by rw [hdom₂]; exact hy) hp v hv).1
    have h2 := R.lower y hy hp v hv
    rw [hd2 y hy hp v hv] at h1
    rw [planForm_cons,hform]
    have h3 := mul_le_mul_of_nonneg_right (by linarith : t' ≤ t) (sq_nonneg ‖v‖)
    linarith
  · intro y hy hp v hv
    have h1 := (m3 y (by rw [hdom₂]; exact hy) hp v hv).2
    have h2 := R.upper y hy hp v hv
    rw [hd2 y hy hp v hv] at h1
    rw [planForm_cons,hform]
    have h3 := mul_le_mul_of_nonneg_right (by linarith : δ^4+t' ≤ t) (sq_nonneg ‖v‖)
    linarith

/-- Every plan with small waves along `τ` can be carried out. -/
theorem SkeletonState.run_axis_plan (st : SkeletonState X N) (τ : X.K.faces) (κ : ℝ)
    (hn : 0 < n) (hcodim : n < N) (hR : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) {D₁ : Set (PL.𝔼 n)} (hD : IsOpen D₁)
    (hD₁ : D₁ ⊆ st.extDom τ) (hsm : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁) (t θ : ℝ) (ht1 : t ≤ 1/32)
    (hθκ : θ < κ) (hη : st.η₀+θ ≤ 1/32)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/4) (hδt : δ^4 < t) (μ : ℝ) (hμ : 0 < μ) (hθμ : θ ≤ μ/2)
    (c₀ : ℝ) (hc0 : 0 ≤ c₀) (hcθ : (1+2*δ)^2*(c₀+θ) < 1) (ws : List (st.PlanWave τ κ))
    (hal : ∀ w ∈ ws, w.Along D₁)
    (hμA : ∀ w ∈ ws, ∀ y ∈ w.K, ∀ v, μ*‖v‖^2 ≤ ‖fderiv ℝ (st.extMap τ) y v‖^2)
    (hsize : ∀ w ∈ ws, ∀ y ∈ w.K, ∀ v, w.form y v ≤ δ^2*(μ/2)*‖v‖^2)
    (hc : ∀ w ∈ ws, ∀ y ∈ w.K, ∀ v,
      ‖fderiv ℝ (st.extMap τ) y v‖^2+planForm ws y v ≤ c₀*‖v‖^2)
    (hlen : (ws.length:ℝ)*t ≤ θ) :
    ∃ st', st.AxReached st' τ ws D₁ ((ws.length:ℝ)*t) := by
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hδt
  induction ws with
  | nil => exact ⟨st,by simpa using SkeletonState.AxReached.refl st hτ hbdry κ hsm⟩
  | cons w ws ih =>
    have hl : ((w :: ws).length:ℝ)*t = (ws.length:ℝ)*t+t := by
      rw [List.length_cons]; push_cast; ring
    rw [hl] at hlen
    obtain ⟨st₁,R⟩ := ih (fun w' hw' => hal w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' => hμA w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' => hsize w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' y hy v => by
        have h1 := hc w' (List.mem_cons_of_mem _ hw') y hy v
        rw [planForm_cons] at h1
        linarith [w.form_nonneg y v])
      (by linarith)
    rw [hl]
    have hp : 0 ≤ (1+2*δ)^2 := sq_nonneg _
    have hθ' : (ws.length:ℝ)*t ≤ θ := by linarith
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hθ' c₀) hp
    exact R.step hn hcodim hR hτ hbdry hD hD₁ w (hal w List.mem_cons_self) t ht1 (by positivity)
      (by linarith) (by linarith) δ hδ0 hδ1 hδt μ hμ (by linarith) (hμA w List.mem_cons_self)
      (hsize w List.mem_cons_self) c₀ hc0 (by first | linarith | nlinarith) (hc w List.mem_cons_self)

end PL
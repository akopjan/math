module

public import WaveStep

@[expose] public section

/-! A finite plan of waves on a maximal face. Each wave is committed as a new
state; the errors add up, the prescribed rank-one metric terms add up. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- One wave of a plan. Marks not killed by the phase are inactive on `K`
with margin `κ`. -/
structure SkeletonState.PlanWave (st : SkeletonState X N) (σ : X.K.faces) (κ : ℝ) where
  ψ : PL.𝔼 n → ℝ
  a : PL.𝔼 n → ℝ
  K : Set (PL.𝔼 n)
  smooth : ContDiff ℝ 2 ψ
  cont : Continuous a
  compact : IsCompact K
  convex : Convex ℝ K
  nonempty : K.Nonempty
  sub : K ⊆ st.extDom σ
  supp : tsupport a ⊆ interior K
  avoid : ∀ x ∈ simplex σ.val, X.chart σ x ∈ K → ∀ ω ∈ st.S, x ∉ simplex ω
  kill : ∀ y ∈ K, ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
    fderiv ℝ ψ y (X.chart σ (st.marks i).p-y) = 0 ∨
      ‖st.extMap σ y-(st.marks i).q‖+κ ≤ ‖y-X.chart σ (st.marks i).p‖

variable {st : SkeletonState X N} {σ : X.K.faces} {κ : ℝ}

def SkeletonState.PlanWave.form (w : st.PlanWave σ κ) (y v : PL.𝔼 n) : ℝ :=
  (w.a y*fderiv ℝ w.ψ y v)^2

def planForm (ws : List (st.PlanWave σ κ)) (y v : PL.𝔼 n) : ℝ :=
  (ws.map fun w => w.form y v).sum

theorem planForm_nil (y v : PL.𝔼 n) : planForm ([] : List (st.PlanWave σ κ)) y v = 0 := rfl

theorem planForm_cons (w : st.PlanWave σ κ) (ws : List (st.PlanWave σ κ)) (y v : PL.𝔼 n) :
    planForm (w :: ws) y v = w.form y v+planForm ws y v := by
  simp only [planForm,List.map_cons,List.sum_cons]

theorem SkeletonState.PlanWave.form_nonneg (w : st.PlanWave σ κ) (y v : PL.𝔼 n) :
    0 ≤ w.form y v := sq_nonneg _

theorem planForm_nonneg (ws : List (st.PlanWave σ κ)) (y v : PL.𝔼 n) : 0 ≤ planForm ws y v := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih => rw [planForm_cons]; exact add_nonneg (w.form_nonneg y v) ih

/-- The state `st'` realizes the waves `ws` over `st` with total error `θ`. -/
structure SkeletonState.PlanReached (st st' : SkeletonState X N) (σ : X.K.faces) {κ : ℝ}
    (ws : List (st.PlanWave σ κ)) (θ : ℝ) : Prop where
  same_S : st'.S = st.S
  same_max : st'.maxActiveMarks = st.maxActiveMarks
  eta : st'.η₀ ≤ st.η₀+θ
  dom : st'.extDom σ = st.extDom σ
  marks : ∀ p q, (∃ i, (st'.marks i).p = p ∧ (st'.marks i).q = q) ↔
    ∃ i, (st.marks i).p = p ∧ (st.marks i).q = q
  near : ∀ y, ‖st'.extMap σ y-st.extMap σ y‖ ≤ θ
  far : ∀ y, (∀ w ∈ ws, y ∉ w.K) → st'.extMap σ y = st.extMap σ y
  close : ‖st'.P-st.P‖ ≤ θ
  emb : IsEmbedding st.P → IsEmbedding st'.P
  lower : ∀ y ∈ st.extDom σ, ∀ v,
    ‖fderiv ℝ (st.extMap σ) y v‖^2+planForm ws y v-θ*‖v‖^2 ≤ ‖fderiv ℝ (st'.extMap σ) y v‖^2
  upper : ∀ y ∈ st.extDom σ, ∀ v,
    ‖fderiv ℝ (st'.extMap σ) y v‖^2 ≤ ‖fderiv ℝ (st.extMap σ) y v‖^2+planForm ws y v+θ*‖v‖^2

theorem SkeletonState.PlanReached.refl (st : SkeletonState X N) (σ : X.K.faces) (κ : ℝ) :
    st.PlanReached st σ ([] : List (st.PlanWave σ κ)) 0 where
  same_S := rfl
  same_max := rfl
  eta := (add_zero _).ge
  dom := rfl
  marks := fun _ _ => Iff.rfl
  near := fun y => by simp
  far := fun _ _ => rfl
  close := by simp
  emb := id
  lower := fun y _ v => by rw [planForm_nil]; linarith
  upper := fun y _ v => by rw [planForm_nil]; linarith

set_option maxHeartbeats 1000000 in
theorem SkeletonState.PlanReached.step {st₁ : SkeletonState X N} {ws : List (st.PlanWave σ κ)}
    {θ : ℝ} (R : st.PlanReached st₁ σ ws θ) (hn : 0 < n) (hcodim : n < N) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) (w : st.PlanWave σ κ)
    (t : ℝ) (hθ0 : 0 ≤ θ) (hθκ : θ < κ) (hη : st.η₀+θ ≤ 1/8)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/2) (hδt : δ^4 < t) (μ : ℝ) (hμ : 0 < μ) (hθμ : θ ≤ μ/2)
    (hμA : ∀ y ∈ w.K, ∀ v, μ*‖v‖^2 ≤ ‖fderiv ℝ (st.extMap σ) y v‖^2)
    (hsize : ∀ y ∈ w.K, ∀ v, w.form y v ≤ δ^2*(μ/2)*‖v‖^2)
    (c₀ : ℝ) (hc0 : 0 ≤ c₀) (hcθ : c₀+θ+t < 1)
    (hc : ∀ y ∈ w.K, ∀ v, ‖fderiv ℝ (st.extMap σ) y v‖^2+planForm (w :: ws) y v ≤ c₀*‖v‖^2) :
    ∃ st₂, st.PlanReached st₂ σ (w :: ws) (θ+t) := by
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hδt
  have hσ₁ : σ.val ∉ st₁.S := by rw [R.same_S]; exact hσ
  have hbdry₁ : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st₁.S := by rw [R.same_S]; exact hbdry
  have hKD : w.K ⊆ st₁.extDom σ := by rw [R.dom]; exact w.sub
  have hGK : tsupport w.a ⊆ w.K := w.supp.trans interior_subset
  have hlow (y) (hy : y ∈ w.K) (v) : μ/2*‖v‖^2 ≤ ‖fderiv ℝ (st₁.extMap σ) y v‖^2 := by
    have h1 := R.lower y (w.sub hy) v
    have h2 := hμA y hy v
    have h3 := planForm_nonneg ws y v
    have h4 := mul_le_mul_of_nonneg_right hθμ (sq_nonneg ‖v‖)
    linarith
  have hup (y) (hy : y ∈ w.K) (v) :
      ‖fderiv ℝ (st₁.extMap σ) y v‖^2+w.form y v ≤ (c₀+θ)*‖v‖^2 := by
    have h1 := R.upper y (w.sub hy) v
    have h2 := hc y hy v
    rw [planForm_cons] at h2
    linarith
  obtain ⟨V,hV,hW,hmet⟩ := st₁.wave_sequence σ hσ₁ hcodim w.ψ w.a w.smooth w.cont w.K w.compact
    w.convex w.nonempty hKD w.supp (by rw [R.same_S]; exact w.avoid)
    (by
      intro y _ ha z hz
      have hy : y ∈ w.K := hGK (subset_tsupport _ ha)
      have hle : st₁.contactSpan σ y ≤ LinearMap.ker (fderiv ℝ w.ψ y).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro v ⟨i,hi,h0,rfl⟩
        change fderiv ℝ w.ψ y _ = 0
        obtain ⟨j,hjp,hjq⟩ := (R.marks _ _).mp ⟨i,rfl,rfl⟩
        have hk := w.kill y hy j (by rw [hjp]; exact hi)
        rw [hjp,hjq] at hk
        rcases hk with h | h
        · exact h
        · exfalso
          have h1 := contactDefect_zero_iff.mp h0
          have h2 := R.near y
          have h3 := norm_sub_le_norm_sub_add_norm_sub (st₁.extMap σ y) (st.extMap σ y) (st₁.marks i).q
          linarith
      exact hle hz)
    δ hδ0 hδ1
    (by
      intro y hy v
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow δ]
      have h1 := mul_le_mul_of_nonneg_left (hlow y hy v) (sq_nonneg δ)
      have h2 := hsize y hy v
      have h3 : w.form y v = (w.a y*fderiv ℝ w.ψ y v)^2 := rfl
      rw [← h3]
      linarith)
    (c₀+θ+t) (by linarith) hcθ
    (by
      intro y hy v
      have h1 := hup y hy v
      have h2 := w.form_nonneg y v
      have h3 : w.form y v = (w.a y*fderiv ℝ w.ψ y v)^2 := rfl
      have h4 : ‖fderiv ℝ (st₁.extMap σ) y v‖^2 ≤ ‖v‖^2 := by
        have := mul_le_mul_of_nonneg_right (by linarith : c₀+θ ≤ 1) (sq_nonneg ‖v‖)
        linarith
      have h5 : δ^4*‖fderiv ℝ (st₁.extMap σ) y v‖^2 ≤ t*‖v‖^2 :=
        mul_le_mul hδt.le h4 (sq_nonneg _) ht.le
      rw [← h3]
      linarith)
    (t-δ^4) (by linarith)
  obtain ⟨ε,hε,hconv⟩ := hV.conv
  obtain ⟨m,hm,st₂,H⟩ := ((hε.eventually (gt_mem_nhds ht)).and
    (hV.commit_wave hn hcodim.le hσ₁ hbdry₁ hmax hW (by linarith [R.eta]) (st₁.η₀+t) (by linarith)
      t ht)).exists
  have hmet' (y) (hy : y ∈ st.extDom σ) (v) := hmet m y (by rw [R.dom]; exact hy) v
  refine ⟨st₂,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact H.same_S.trans R.same_S
  · exact H.same_max.trans R.same_max
  · rw [H.eta]; linarith [R.eta]
  · exact H.dom.trans R.dom
  · exact fun p q => (H.marks p q).trans (R.marks p q)
  · intro y
    rw [H.map]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (V m y) (st₁.extMap σ y) (st.extMap σ y)
    linarith [hconv m y,R.near y]
  · intro y hy
    rw [H.map,hV.supp m y fun h => hy w List.mem_cons_self (hGK h)]
    exact R.far y fun w' hw' => hy w' (List.mem_cons_of_mem _ hw')
  · have h1 := norm_sub_le_norm_sub_add_norm_sub st₂.P st₁.P st.P
    linarith [H.close,R.close]
  · exact fun h => H.emb (R.emb h)
  · intro y hy v
    have h1 := (hmet' y hy v).1
    have h2 := R.lower y hy v
    have h3 : w.form y v = (w.a y*fderiv ℝ w.ψ y v)^2 := rfl
    have h4 : 0 ≤ δ^4*‖v‖^2 := by positivity
    rw [H.map,planForm_cons,h3]
    linarith
  · intro y hy v
    have h1 := (hmet' y hy v).2
    have h2 := R.upper y hy v
    have h3 : w.form y v = (w.a y*fderiv ℝ w.ψ y v)^2 := rfl
    rw [H.map,planForm_cons,h3]
    linarith

/-- Every plan with small waves can be carried out. -/
theorem SkeletonState.run_plan (st : SkeletonState X N) (σ : X.K.faces) (κ : ℝ)
    (hn : 0 < n) (hcodim : n < N) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) (t θ : ℝ)
    (hθκ : θ < κ) (hη : st.η₀+θ ≤ 1/8)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/2) (hδt : δ^4 < t) (μ : ℝ) (hμ : 0 < μ) (hθμ : θ ≤ μ/2)
    (c₀ : ℝ) (hc0 : 0 ≤ c₀) (hcθ : c₀+θ < 1) (ws : List (st.PlanWave σ κ))
    (hμA : ∀ w ∈ ws, ∀ y ∈ w.K, ∀ v, μ*‖v‖^2 ≤ ‖fderiv ℝ (st.extMap σ) y v‖^2)
    (hsize : ∀ w ∈ ws, ∀ y ∈ w.K, ∀ v, w.form y v ≤ δ^2*(μ/2)*‖v‖^2)
    (hc : ∀ w ∈ ws, ∀ y ∈ w.K, ∀ v,
      ‖fderiv ℝ (st.extMap σ) y v‖^2+planForm ws y v ≤ c₀*‖v‖^2)
    (hlen : (ws.length:ℝ)*t ≤ θ) :
    ∃ st', st.PlanReached st' σ ws ((ws.length:ℝ)*t) := by
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hδt
  induction ws with
  | nil => exact ⟨st,by simpa using SkeletonState.PlanReached.refl st σ κ⟩
  | cons w ws ih =>
    have hl : ((w :: ws).length:ℝ)*t = (ws.length:ℝ)*t+t := by
      rw [List.length_cons]; push_cast; ring
    rw [hl] at hlen
    obtain ⟨st₁,R⟩ := ih (fun w' hw' => hμA w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' => hsize w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' y hy v => by
        have h1 := hc w' (List.mem_cons_of_mem _ hw') y hy v
        rw [planForm_cons] at h1
        linarith [w.form_nonneg y v])
      (by linarith)
    rw [hl]
    exact R.step hn hcodim hσ hbdry hmax w t (by positivity) (by linarith) (by linarith) δ hδ0 hδ1 hδt
      μ hμ (by linarith) (hμA w List.mem_cons_self) (hsize w List.mem_cons_self) c₀ hc0 (by linarith)
      (hc w List.mem_cons_self)

end PL
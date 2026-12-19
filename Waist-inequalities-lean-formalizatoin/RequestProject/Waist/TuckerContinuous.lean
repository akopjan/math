module

public import RequestProject.Waist.TuckerTree

/-!
# A continuous Tucker-type theorem for the cube with block-wise boundary symmetries

From the combinatorial lemma `exists_complementary_pair` we deduce: a map `G` from the cube
`[-1,1]^C` to `ℝ^C` which is continuous and equivariant on the boundary with respect to the
block-wise signed permutations `actR` vanishes somewhere.  An auxiliary "tie-breaking key",
equivariant on the boundary as well, is needed to choose a maximal coordinate equivariantly.
-/

@[expose] public section

namespace Waist.Tucker

open Finset

variable {C β : Type*} [Fintype C] [DecidableEq C] (Φ : Flips C β)

/-- The action of the signed permutations on real points. -/
def actR (b : β) (y : C → ℝ) : C → ℝ := fun d => (Φ.ε b d : ℝ) * y (Φ.p b d)

/-- `c` is a coordinate where `|f|` is maximal, with minimal key among those. -/
def IsSel (f : C → ℝ) (key : C → ℕ) (c : C) : Prop :=
  (∀ d, |f d| ≤ |f c|) ∧ ∀ d, |f d| = |f c| → key c ≤ key d

omit [DecidableEq C] in
theorem exists_isSel [Nonempty C] (f : C → ℝ) (key : C → ℕ) : ∃ c, IsSel f key c := by
  obtain ⟨c0, -, hc0⟩ := exists_max_image univ (fun d => |f d|) univ_nonempty
  set S := univ.filter fun d => |f d| = |f c0|
  have hS : S.Nonempty := ⟨c0, by simp [S]⟩
  obtain ⟨c, hcS, hc⟩ := exists_min_image S key hS
  have hc' : |f c| = |f c0| := (mem_filter.1 hcS).2
  refine ⟨c, fun d => hc' ▸ hc0 d (mem_univ _), fun d hd => hc d ?_⟩
  simp [S, hd, hc']

omit [Fintype C] [DecidableEq C] in
theorem isSel_unique {f : C → ℝ} {key : C → ℕ} (hk : Function.Injective key) {c c' : C}
    (h : IsSel f key c) (h' : IsSel f key c') : c = c' := by
  have he : |f c| = |f c'| := le_antisymm (h'.1 c) (h.1 c')
  exact hk (le_antisymm (h.2 c' he.symm) (h'.2 c he))

/-- The selected coordinate. -/
noncomputable def sel [Nonempty C] (f : C → ℝ) (key : C → ℕ) : C :=
  (exists_isSel f key).choose

omit [DecidableEq C] in
theorem sel_spec [Nonempty C] (f : C → ℝ) (key : C → ℕ) : IsSel f key (sel f key) :=
  (exists_isSel f key).choose_spec

omit [DecidableEq C] in
theorem sel_equivariant [Nonempty C] (b : β) {f f' : C → ℝ} {key key' : C → ℕ}
    (hk' : Function.Injective key') (hf : ∀ d, |f' (Φ.p b d)| = |f d|)
    (hkey : ∀ d, key' (Φ.p b d) = key d) : sel f' key' = Φ.p b (sel f key) := by
  refine isSel_unique hk' (sel_spec f' key') ⟨fun d => ?_, fun d hd => ?_⟩
  · rw [← Φ.p_p b d, hf, hf]; exact (sel_spec f key).1 _
  · rw [← Φ.p_p b d, hf, hf] at hd
    rw [← Φ.p_p b d, hkey, hkey]; exact (sel_spec f key).2 _ hd

/-- The labelling of the grid `ℤ^C` (scaled by `1/M`) induced by `G` and the key. -/
noncomputable def lab [Nonempty C] (G : (C → ℝ) → (C → ℝ)) (key : (C → ℝ) → C → ℕ) (M : ℕ)
    (x : C → ℤ) : C × Bool :=
  let y : C → ℝ := fun c => (x c : ℝ) / M
  (sel (G y) (key y), decide (0 < G y (sel (G y) (key y))))

omit [Fintype C] [DecidableEq C] in
theorem ne_zero_of_isSel {f : C → ℝ} {key : C → ℕ} {c : C} (h : IsSel f key c) (hf : f ≠ 0) :
    f c ≠ 0 := by
  intro h0
  apply hf
  funext d
  have := h.1 d
  rw [h0, abs_zero] at this
  exact abs_nonpos_iff.1 this

omit [Fintype C] [DecidableEq C] in
theorem act_div (b : β) (x : C → ℤ) (M : ℝ) :
    (fun c => ((Φ.act b x c : ℤ) : ℝ) / M) = actR Φ b (fun c => (x c : ℝ) / M) := by
  funext d
  simp [Flips.act, actR, mul_div_assoc]

omit [Fintype C] [DecidableEq C] in
theorem sign_mul_decide (e : ℤ) (r : ℝ) (hr : r ≠ 0) (he : e = 1 ∨ e = -1) :
    decide (0 < (e : ℝ) * r) = if e = 1 then decide (0 < r) else !decide (0 < r) := by
  rcases he with rfl | rfl
  · simp
  · rcases lt_or_gt_of_ne hr with h | h
    · simp [h, h.le]
    · simp [h, not_lt.2 h.le]

/-- **Continuous Tucker-type theorem.** -/
theorem exists_zero_of_equivariant [Nonempty C] (G : (C → ℝ) → (C → ℝ))
    (hG : ContinuousOn G (Set.pi Set.univ fun _ => Set.Icc (-1) 1))
    (key : (C → ℝ) → C → ℕ) (hkey : ∀ y, Function.Injective (key y))
    (hGeq : ∀ y : C → ℝ, (∀ c, |y c| ≤ 1) → ∀ c, |y c| = 1 →
      G (actR Φ (Φ.blk c) y) = actR Φ (Φ.blk c) (G y))
    (hkeq : ∀ y : C → ℝ, (∀ c, |y c| ≤ 1) → ∀ c, |y c| = 1 → ∀ d,
      key (actR Φ (Φ.blk c) y) (Φ.p (Φ.blk c) d) = key y d) :
    ∃ y : C → ℝ, (∀ c, |y c| ≤ 1) ∧ G y = 0 := by
  classical
  set Q : Set (C → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1) 1 with hQ
  have memQ : ∀ y, y ∈ Q ↔ ∀ c, |y c| ≤ 1 := fun y => by
    simp only [Q, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
  by_contra hcon
  push_neg at hcon
  have hQc : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hQne : Q.Nonempty := ⟨0, (memQ 0).2 fun c => by simp⟩
  obtain ⟨y0, hy0Q, hy0⟩ := hQc.exists_isMinOn hQne (continuous_norm.comp_continuousOn hG)
  set δ := ‖G y0‖ with hδ
  have hδpos : 0 < δ := norm_pos_iff.2 (hcon y0 ((memQ y0).1 hy0Q))
  have hbig : ∀ y ∈ Q, ∃ c, δ ≤ |G y c| := by
    intro y hy
    by_contra h
    push_neg at h
    have : ‖G y‖ < δ := (pi_norm_lt_iff hδpos).2 fun c => by simpa using h c
    exact absurd (hy0 hy) (not_le.2 this)
  obtain ⟨η, hη, hunif⟩ :=
    Metric.uniformContinuousOn_iff.1 (hQc.uniformContinuousOn_of_continuous hG) δ hδpos
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  set M : ℕ := m + 1 with hMdef
  have hMpos : (0 : ℝ) < M := by positivity
  set l := lab G key M with hl
  have scaleQ : ∀ x : C → ℤ, (∀ c, |x c| ≤ (M : ℤ)) → (fun c => (x c : ℝ) / M) ∈ Q := by
    intro x hx
    refine (memQ _).2 fun c => ?_
    rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
    exact_mod_cast hx c
  -- the labels at points of `Q`
  have lab_spec : ∀ x : C → ℤ, (∀ c, |x c| ≤ (M : ℤ)) → ∀ c t, l x = (c, t) →
      (t = true → δ ≤ G (fun c => (x c : ℝ) / M) c) ∧
      (t = false → G (fun c => (x c : ℝ) / M) c ≤ -δ) := by
    intro x hx c t hlx
    set y : C → ℝ := fun c => (x c : ℝ) / M
    have hyQ := scaleQ x hx
    simp only [hl, lab, Prod.mk.injEq] at hlx
    obtain ⟨hc, ht⟩ := hlx
    have hs := sel_spec (G y) (key y)
    rw [hc] at hs
    obtain ⟨d, hd⟩ := hbig y hyQ
    have hδc : δ ≤ |G y c| := hd.trans (hs.1 d)
    subst ht
    constructor
    · intro h
      have hpos : 0 < G y c := by simpa [hc] using h
      rwa [abs_of_pos hpos] at hδc
    · intro h
      have hneg : ¬ 0 < G y c := by simpa [hc] using h
      push_neg at hneg
      rw [abs_of_nonpos hneg] at hδc
      linarith
  have hlab : ∀ x : C → ℤ, (∀ c, |x c| ≤ (M : ℤ)) → ∀ c, |x c| = (M : ℤ) →
      l (Φ.act (Φ.blk c) x) = Φ.lact (Φ.blk c) (l x) := by
    intro x hx c hc
    set b := Φ.blk c
    set y : C → ℝ := fun c => (x c : ℝ) / M
    have hyQ := scaleQ x hx
    have hyb : |y c| = 1 := by
      simp only [y]
      rw [abs_div, abs_of_pos hMpos, div_eq_one_iff_eq hMpos.ne']
      exact_mod_cast hc
    have hyQ' := (memQ y).1 hyQ
    have hGy : G (actR Φ b y) = actR Φ b (G y) := hGeq y hyQ' c hyb
    have hky : ∀ d, key (actR Φ b y) (Φ.p b d) = key y d := hkeq y hyQ' c hyb
    have hact := act_div Φ b x M
    have hne : G y ≠ 0 := hcon y hyQ'
    have habs : ∀ d, |G (actR Φ b y) (Φ.p b d)| = |G y d| := by
      intro d
      rw [hGy]; simp only [actR, Φ.p_p, abs_mul]
      rcases Φ.ε_pm b (Φ.p b d) with h | h <;> simp [h]
    have hsel := sel_equivariant Φ b (hkey _) habs hky
    simp only [hl, lab, Flips.lact]
    rw [hact, hsel]
    simp only [Prod.mk.injEq]
    set c0 := sel (G y) (key y)
    have hc0 : G y c0 ≠ 0 := ne_zero_of_isSel (sel_spec _ _) hne
    rw [hGy]
    simp only [actR, Φ.p_p, Φ.ε_p]
    exact ⟨trivial, sign_mul_decide _ _ hc0 (Φ.ε_pm b c0)⟩
  obtain ⟨x, x', hx, hx', hxx', c, hlx, hlx'⟩ :=
    exists_complementary_pair (Φ := Φ) (M := (M : ℤ)) (by simp [M]) hlab
  have h1 := (lab_spec x hx c true hlx).1 rfl
  have h2 := (lab_spec x' hx' c false hlx').2 rfl
  have hdist : dist (fun c => (x c : ℝ) / M) (fun c => (x' c : ℝ) / M) < η := by
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun d => ?_) hm
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hMpos,
      show (1 : ℝ) / (m + 1) = 1 / M by simp [M]]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hxx' d) hMpos.le
  have := hunif _ (scaleQ x hx) _ (scaleQ x' hx') hdist
  have h3 := lt_of_le_of_lt (dist_le_pi_dist _ _ c) this
  rw [Real.dist_eq] at h3
  have := le_abs_self (G (fun c => (x c : ℝ) / M) c - G (fun c => (x' c : ℝ) / M) c)
  linarith

end Waist.Tucker

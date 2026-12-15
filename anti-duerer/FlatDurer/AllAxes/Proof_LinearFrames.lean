module

public import FlatDurer.AllAxes.Proof_LinearSurf

public section

/-!
# Robust analysis: frames of a layout of a general surface (generalizes `Analysis/Frames.lean`)
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

/-- Frames close to the identity, hinged along the non-parent interior edges. -/
structure GFrames (S : Surf) (t : ℝ) (par : ℕ → ℕ) where
  ρ : ℕ × ℕ × ℕ → ℂ
  τ : ℕ × ℕ × ℕ → ℂ
  hρ : ∀ f ∈ templateFaces, normSq (ρ f) = 1
  hρ1 : ∀ f ∈ templateFaces, ‖ρ f - 1‖ ≤ 2 ^ 13 * t
  hτ : ∀ f ∈ templateFaces, ‖τ f‖ ≤ 2 ^ 15 * t
  hinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v →
    ρ (leftFace u v) * flat t (S.G (leftFace u v)) (S.P u) + τ (leftFace u v) =
      ρ (leftFace v u) * flat t (S.G (leftFace v u)) (S.P u) + τ (leftFace v u) ∧
    ρ (leftFace u v) * flat t (S.G (leftFace u v)) (S.P v) + τ (leftFace u v) =
      ρ (leftFace v u) * flat t (S.G (leftFace v u)) (S.P v) + τ (leftFace v u)

/-- Position of the point `p` of face `f` in the frame of `face0`. -/
@[expose] noncomputable def GFrames.X {S : Surf} {t : ℝ} {par : ℕ → ℕ} (F : GFrames S t par)
    (f : ℕ × ℕ × ℕ) (p : ℂ) : ℂ :=
  F.ρ f * flat t (S.G f) p + F.τ f


/-! ## Helpers -/

/-- A rotation-invariant property of the corners of a face can be read off any directed edge. -/

theorem flat_len {S : Surf} {t : ℝ} (ht : 0 ≤ t) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    {i j : ℕ} (hi : tmem i f) (hj : tmem j f) :
    normSq (flat t (S.G f) (S.P i) - flat t (S.G f) (S.P j)) =
      normSq (S.P i - S.P j) + t * (S.H i - S.H j) ^ 2 := by
  rw [flat_sub, normSq_flat ht, S.hgrad _ hf _ _ hj hi]

/-- The flattened face is counterclockwise. -/
theorem flat_orient {S : Surf} {t : ℝ} (ht : 0 ≤ t) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    0 < cdet (flat t (S.G f) (S.P f.2.1) - flat t (S.G f) (S.P f.1))
      (flat t (S.G f) (S.P f.2.2) - flat t (S.G f) (S.P f.1)) := by
  rw [flat_sub, flat_sub, cdet_flat]
  have h1 := S.hface _ hf
  have h2 := flatK_nonneg ht (S.G f)
  have h3 := normSq_nonneg (S.G f)
  have h4 : (0 : ℝ) < (1 / 2) ^ 290 := by positivity
  have h5 : 0 < 1 + flatK t (S.G f) * normSq (S.G f) := by positivity
  exact mul_pos h5 (lt_of_lt_of_le h4 h1)

theorem trans_step6 {t : ℝ} (ht : 0 ≤ t) {ρf τf ρg τg Gf Gg pu pv : ℂ}
    (hρf : normSq ρf = 1) (hρg : normSq ρg = 1) (hGf : ‖Gf‖ ≤ 6) (hGg : ‖Gg‖ ≤ 6)
    (hu : ‖pu‖ ≤ 2) (huv : pu ≠ pv)
    (eu : ρf * flat t Gf pu + τf = ρg * flat t Gg pu + τg)
    (ev : ρf * flat t Gf pv + τf = ρg * flat t Gg pv + τg) :
    ‖ρg - 1‖ ≤ ‖ρf - 1‖ + 36 * t ∧ ‖τg‖ ≤ ‖τf‖ + 144 * t := by
  set d := pv - pu
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have nf := norm_eq_one_of_normSq hρf
  have ng := norm_eq_one_of_normSq hρg
  set A := flat t Gf d
  set Bv := flat t Gg d
  have hAB : ρf * A = ρg * Bv := by
    simp only [A, Bv, d, ← flat_sub]; linear_combination ev - eu
  have hBd : ‖d‖ ≤ ‖Bv‖ := by
    have := normSq_flat ht Gg d
    have h2 : normSq d ≤ normSq Bv := by rw [this]; nlinarith [sq_nonneg (cdot Gg d)]
    rw [Complex.norm_def, Complex.norm_def]; exact Real.sqrt_le_sqrt h2
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hBpos : 0 < ‖Bv‖ := lt_of_lt_of_le hdpos hBd
  have hB0 : Bv ≠ 0 := norm_pos_iff.mp hBpos
  -- |A - Bv| ≤ 4 t |d|
  have hAmB : ‖A - Bv‖ ≤ 36 * t * ‖d‖ := by
    have e : A - Bv = ((flatK t Gf * cdot Gf d : ℝ) : ℂ) * Gf -
        ((flatK t Gg * cdot Gg d : ℝ) : ℂ) * Gg := by simp only [A, Bv, flat]; ring
    rw [e]
    have k1 := flatK_le ht Gf
    have k2 := flatK_le ht Gg
    have k1' := flatK_nonneg ht Gf
    have k2' := flatK_nonneg ht Gg
    have c1 := abs_cdot_le Gf d
    have c2 := abs_cdot_le Gg d
    have hn1 : ‖((flatK t Gf * cdot Gf d : ℝ) : ℂ) * Gf‖ ≤ 18 * t * ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg k1']
      calc flatK t Gf * |cdot Gf d| * ‖Gf‖ ≤ (t / 2) * (6 * ‖d‖) * 6 := by
            gcongr
            · nlinarith [norm_nonneg d]
        _ = 18 * t * ‖d‖ := by ring
    have hn2 : ‖((flatK t Gg * cdot Gg d : ℝ) : ℂ) * Gg‖ ≤ 18 * t * ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg k2']
      calc flatK t Gg * |cdot Gg d| * ‖Gg‖ ≤ (t / 2) * (6 * ‖d‖) * 6 := by
            gcongr
            · nlinarith [norm_nonneg d]
        _ = 18 * t * ‖d‖ := by ring
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 18 * t * ‖d‖ + 18 * t * ‖d‖ := add_le_add hn1 hn2
      _ = 36 * t * ‖d‖ := by ring
  have hρgf : ρg = ρf * A / Bv := by rw [eq_div_iff hB0]; linear_combination -hAB
  have hdiff : ‖ρf - ρg‖ ≤ 36 * t := by
    have e : ρf - ρg = ρf * (Bv - A) / Bv := by rw [hρgf]; field_simp
    rw [e, norm_div, norm_mul, nf, one_mul, norm_sub_rev, div_le_iff₀ hBpos]
    calc ‖A - Bv‖ ≤ 36 * t * ‖d‖ := hAmB
      _ ≤ 36 * t * ‖Bv‖ := by gcongr
  refine ⟨?_, ?_⟩
  · calc ‖ρg - 1‖ = ‖(ρf - 1) - (ρf - ρg)‖ := by ring_nf
      _ ≤ ‖ρf - 1‖ + ‖ρf - ρg‖ := norm_sub_le _ _
      _ ≤ ‖ρf - 1‖ + 36 * t := by gcongr
  · have eτ : τg = τf + (ρf * (flat t Gf pu - pu) - ρg * (flat t Gg pu - pu) + (ρf - ρg) * pu) := by
      linear_combination -eu
    have f1 := norm_flat_sub_le ht Gf pu
    have f2 := norm_flat_sub_le ht Gg pu
    have b1 : t / 2 * ‖Gf‖ ^ 2 * ‖pu‖ ≤ 36 * t := by
      have : ‖Gf‖ ^ 2 ≤ 36 := by nlinarith [norm_nonneg Gf]
      calc t / 2 * ‖Gf‖ ^ 2 * ‖pu‖ ≤ t / 2 * 36 * 2 := by gcongr
        _ = 36 * t := by ring
    have b2 : t / 2 * ‖Gg‖ ^ 2 * ‖pu‖ ≤ 36 * t := by
      have : ‖Gg‖ ^ 2 ≤ 36 := by nlinarith [norm_nonneg Gg]
      calc t / 2 * ‖Gg‖ ^ 2 * ‖pu‖ ≤ t / 2 * 36 * 2 := by gcongr
        _ = 36 * t := by ring
    rw [eτ]
    calc _ ≤ ‖τf‖ + ‖ρf * (flat t Gf pu - pu) - ρg * (flat t Gg pu - pu) + (ρf - ρg) * pu‖ :=
          norm_add_le _ _
      _ ≤ ‖τf‖ + (‖ρf * (flat t Gf pu - pu)‖ + ‖ρg * (flat t Gg pu - pu)‖ + ‖(ρf - ρg) * pu‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖τf‖ + (36 * t + 36 * t + 36 * t * 2) := by
          rw [norm_mul, norm_mul, norm_mul, nf, ng, one_mul, one_mul]
          gcongr
          · exact f1.trans b1
          · exact f2.trans b2
      _ ≤ ‖τf‖ + 144 * t := by nlinarith

variable {S : Surf} {t : ℝ} {par : ℕ → ℕ} {Q : ℕ × ℕ × ℕ → ℕ → ℂ}

theorem GLayout.conj (hL : GLayout S t par Q) :
    GLayout S t par (fun f i => (starRingEnd ℂ) (Q f i)) := by
  refine ⟨fun f hf i j hi hj => ?_, fun u v h1 h2 => ?_⟩
  · show normSq ((starRingEnd ℂ) (Q f i) - (starRingEnd ℂ) (Q f j)) = _
    rw [← map_sub, normSq_conj]; exact hL.len f hf i j hi hj
  · obtain ⟨a, b⟩ := hL.hinge u v h1 h2
    exact ⟨congrArg _ a, congrArg _ b⟩

/-- Tiles are non-degenerate. -/
theorem GLayout.orient_ne (hL : GLayout S t par Q) (ht : 0 ≤ t) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) : tileOrient Q f ≠ 0 := by
  intro h0
  obtain ⟨ha, hb, hc⟩ := tmem_corners f
  have hpos := flat_orient (S := S) ht hf
  have e : cdet (Q f f.2.1 - Q f f.1) (Q f f.2.2 - Q f f.1) ^ 2 =
      cdet (flat t (S.G f) (S.P f.2.1) - flat t (S.G f) (S.P f.1))
        (flat t (S.G f) (S.P f.2.2) - flat t (S.G f) (S.P f.1)) ^ 2 := by
    apply cdet_sq_eq
    · rw [hL.len f hf _ _ hb ha, flat_len ht hf hb ha]
    · rw [hL.len f hf _ _ hc ha, flat_len ht hf hc ha]
    · rw [show Q f f.2.1 - Q f f.1 - (Q f f.2.2 - Q f f.1) = Q f f.2.1 - Q f f.2.2 by ring,
        show flat t (S.G f) (S.P f.2.1) - flat t (S.G f) (S.P f.1) -
          (flat t (S.G f) (S.P f.2.2) - flat t (S.G f) (S.P f.1)) =
          flat t (S.G f) (S.P f.2.1) - flat t (S.G f) (S.P f.2.2) by ring,
        hL.len f hf _ _ hb hc, flat_len ht hf hb hc]
  unfold tileOrient at h0
  rw [h0] at e
  have : (0 : ℝ) < _ ^ 2 := pow_pos hpos 2
  linarith

/-- Hinged tiles of opposite orientation overlap. -/
theorem GLayout.orient_hinge (hL : GLayout S t par Q) {f g : ℕ × ℕ × ℕ}
    (h : HingeRel par f g) (hf : 0 < tileOrient Q f) (hg : tileOrient Q g < 0) : OverlapC Q := by
  obtain ⟨u, v, h1, h2, rfl, rfl⟩ := h
  have E := edgeFacts_of_int h1
  obtain ⟨hu, hv⟩ := hL.hinge u v h1 h2
  set L := leftFace u v
  set R := leftFace v u
  have hfL := cdet_face_eq E.memL E.dL (Q L)
  have hfR := cdet_face_eq E.memR E.dR (Q R)
  unfold tileOrient at hf hg
  rw [hfL] at hf
  rw [hfR, ← hu, ← hv] at hg
  have hg' : 0 < cdet (Q L v - Q L u) (Q R (succIn u R) - Q L u) := by
    have : cdet (Q L u - Q L v) (Q R (succIn u R) - Q L v) =
        - cdet (Q L v - Q L u) (Q R (succIn u R) - Q L u) := by simp [cdet]; ring
    linarith
  obtain ⟨y, hy1, hy2⟩ := sameSide_overlap hf hg'
  refine ⟨L, E.memL, R, E.memR, ⟨succIn v L, ?_, ?_⟩, y, ?_, ?_⟩
  · exact tmem_succIn v L
  · rw [← tmemB_iff]; simp [E.thirdL, L, R]
  · exact (insideTri_face_iff E.memL E.dL (Q L) y).mpr hy1
  · rw [insideTri_face_iff E.memR E.dR (Q R) y, ← hu, ← hv]; exact hy2

/-- Either two tiles overlap, or all tiles have the same orientation. -/
theorem GLayout.orient_cases (hL : GLayout S t par Q) (ht : 0 ≤ t) (hpar : IsRimForest par) :
    OverlapC Q ∨ (∀ f ∈ templateFaces, 0 < tileOrient Q f) ∨
      (∀ f ∈ templateFaces, tileOrient Q f < 0) := by
  by_cases hov : OverlapC Q
  · exact Or.inl hov
  right
  have key : ∀ f, Relation.ReflTransGen (HingeRel par) face0 f →
      (0 < tileOrient Q f ↔ 0 < tileOrient Q face0) := by
    intro f hr
    induction hr with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      rename_i b c
      obtain ⟨hb, hc⟩ := hbc.mem
      have nb := hL.orient_ne ht hb
      have nc := hL.orient_ne ht hc
      rw [← ih]
      constructor
      · intro h
        by_contra h'
        exact hov (hL.orient_hinge hbc.symm h (lt_of_le_of_ne (not_lt.mp h') nb))
      · intro h
        by_contra h'
        exact hov (hL.orient_hinge hbc h (lt_of_le_of_ne (not_lt.mp h') nc))
  have n0 := hL.orient_ne ht face0_mem
  rcases lt_or_gt_of_ne n0 with h0 | h0
  · right
    intro f hf
    have := key f (hinge_connected par hpar f hf)
    have nf := hL.orient_ne ht hf
    rcases lt_or_gt_of_ne nf with h | h
    · exact h
    · exact absurd (this.mp h) (not_lt.mpr h0.le)
  · left
    intro f hf
    exact (key f (hinge_connected par hpar f hf)).mpr h0

/-- Frames of a positively oriented layout. -/
theorem GLayout.frames (hL : GLayout S t par Q) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) (hpos : ∀ f ∈ templateFaces, 0 < tileOrient Q f) :
    ∃ F : GFrames S t par, ∃ ρ₀ τ₀ : ℂ, ρ₀ ≠ 0 ∧
      ∀ f ∈ templateFaces, ∀ i, tmem i f → Q f i = ρ₀ * F.X f (S.P i) + τ₀ := by
  have ht' : 0 ≤ t := ht0.le
  -- the motions `M_f`
  have hM : ∀ f : ℕ × ℕ × ℕ, ∃ ρ τ : ℂ, f ∈ templateFaces → normSq ρ = 1 ∧
      ∀ i, tmem i f → Q f i = ρ * flat t (S.G f) (S.P i) + τ := by
    intro f
    by_cases hf : f ∈ templateFaces
    · obtain ⟨ha, hb, hc⟩ := tmem_corners f
      have hlen : ∀ i j, tmem i f → tmem j f →
          normSq (flat t (S.G f) (S.P i) - flat t (S.G f) (S.P j)) = normSq (Q f i - Q f j) := by
        intro i j hi hj; rw [flat_len ht' hf hi hj, hL.len f hf i j hi hj]
      obtain ⟨ρ, τ, hρ, e1, e2, e3⟩ := direct_congr (flat_orient ht' hf) (hpos f hf)
        (hlen _ _ hb ha) (hlen _ _ hc ha) (hlen _ _ hc hb)
      refine ⟨ρ, τ, fun _ => ⟨hρ, ?_⟩⟩
      intro i hi
      rcases hi with rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact e3
    · exact ⟨1, 0, fun h => absurd h hf⟩
  choose ρM τM hM using hM
  set ρ₀ := ρM face0
  set τ₀ := τM face0
  have hρ₀ : normSq ρ₀ = 1 := (hM face0 face0_mem).1
  have hρ₀ne : ρ₀ ≠ 0 := by intro h; rw [h, map_zero] at hρ₀; norm_num at hρ₀
  let ρ : ℕ × ℕ × ℕ → ℂ := fun f => ρM f / ρ₀
  let τ : ℕ × ℕ × ℕ → ℂ := fun f => (τM f - τ₀) / ρ₀
  have hQ : ∀ f ∈ templateFaces, ∀ i, tmem i f →
      Q f i = ρ₀ * (ρ f * flat t (S.G f) (S.P i) + τ f) + τ₀ := by
    intro f hf i hi
    rw [(hM f hf).2 i hi]; simp only [ρ, τ]; field_simp; ring
  have hunit : ∀ f ∈ templateFaces, normSq (ρ f) = 1 := by
    intro f hf; simp only [ρ, map_div₀, (hM f hf).1, hρ₀]; norm_num
  have hhinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v →
      ρ (leftFace u v) * flat t (S.G (leftFace u v)) (S.P u) + τ (leftFace u v) =
        ρ (leftFace v u) * flat t (S.G (leftFace v u)) (S.P u) + τ (leftFace v u) ∧
      ρ (leftFace u v) * flat t (S.G (leftFace u v)) (S.P v) + τ (leftFace u v) =
        ρ (leftFace v u) * flat t (S.G (leftFace v u)) (S.P v) + τ (leftFace v u) := by
    intro u v h1 h2
    have E := edgeFacts_of_int h1
    obtain ⟨hu, hv⟩ := hL.hinge u v h1 h2
    obtain ⟨tuL, tvL⟩ := tmem_of_hasDEdge E.dL
    obtain ⟨tvR, tuR⟩ := tmem_of_hasDEdge E.dR
    rw [hQ _ E.memL u tuL, hQ _ E.memR u tuR] at hu
    rw [hQ _ E.memL v tvL, hQ _ E.memR v tvR] at hv
    constructor
    · exact mul_left_cancel₀ hρ₀ne (add_right_cancel hu)
    · exact mul_left_cancel₀ hρ₀ne (add_right_cancel hv)
  -- bounds along short hinge paths
  have hb := hinge_bounded par hpar
    (fun f n => ‖ρ f - 1‖ ≤ 36 * n * t ∧ ‖τ f‖ ≤ 144 * n * t)
    (by
      have e1 : ρ face0 = 1 := div_self hρ₀ne
      have e2 : τ face0 = 0 := by simp only [τ, τ₀, sub_self, zero_div]
      rw [e1, e2]; norm_num)
    (by
      intro f g n hf hg hfg ⟨h1, h2⟩
      obtain ⟨u, v, he, hnp, rfl, rfl⟩ := hfg
      have E := edgeFacts_of_int he
      obtain ⟨eu, ev⟩ := hhinge u v he hnp
      have hfa := face_facts _ E.memL
      obtain ⟨tuL, tvL⟩ := tmem_of_hasDEdge E.dL
      have hu71 : u < 71 := by
        rcases tuL with h | h | h <;> rw [h] <;> omega
      have huv : S.P u ≠ S.P v := by
        intro h
        have := S.hedge _ _ he
        rw [h, sub_self, map_zero] at this
        have : (0 : ℝ) < (1 / 2) ^ 240 := by positivity
        linarith
      obtain ⟨k1, k2⟩ := trans_step6 ht' (hunit _ E.memL) (hunit _ E.memR)
        (S.hG _ E.memL) (S.hG _ E.memR) (S.hP u hu71) huv eu ev
      push_cast
      constructor <;> linarith)
    (by
      intro f n m hnm ⟨h1, h2⟩
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      constructor
      · calc _ ≤ 36 * (n : ℝ) * t := h1
          _ ≤ 36 * m * t := by gcongr
      · calc _ ≤ 144 * (n : ℝ) * t := h2
          _ ≤ 144 * m * t := by gcongr)
  refine ⟨⟨ρ, τ, hunit, ?_, ?_, hhinge⟩, ρ₀, τ₀, hρ₀ne, fun f hf i hi => hQ f hf i hi⟩
  · intro f hf; have := (hb f hf).1; push_cast at this; linarith
  · intro f hf; have := (hb f hf).2; push_cast at this; linarith

end Lin
end AllAxes
end FlatDurer

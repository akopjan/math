module

public import FlatDurer.Analysis.Heights
public import FlatDurer.Analysis.Connect

public section

/-!
# Analysis: layouts, orientations and frames

A *layout* `Q f i` gives the planar position of corner `i` of template face `f`; it has the side
lengths of the cell (`Layout.len`) and is hinged along the non-parent interior edges
(`Layout.hinge`).  Either two tiles overlap, or (after a reflection of the whole layout) every tile
is `M₀ ∘ N_f ∘ Φ_f` with a fixed motion `M₀` and frames `N_f = (z ↦ ρ_f z + τ_f)` close to the
identity.
-/

namespace FlatDurer
namespace Analysis

open Complex

/-- The layout hypotheses. -/
structure Layout (hp : HParams) (t : ℝ) (par : ℕ → ℕ) (Q : ℕ × ℕ × ℕ → ℕ → ℂ) : Prop where
  len : ∀ f ∈ templateFaces, ∀ i j, tmem i f → tmem j f →
    normSq (Q f i - Q f j) = normSq (Pc i - Pc j) + t * (hp.H i - hp.H j) ^ 2
  hinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v →
    Q (leftFace u v) u = Q (leftFace v u) u ∧ Q (leftFace u v) v = Q (leftFace v u) v

/-- Two different tiles of the layout have a common interior point. -/
@[expose] def OverlapC (Q : ℕ × ℕ × ℕ → ℕ → ℂ) : Prop :=
  ∃ f ∈ templateFaces, ∃ g ∈ templateFaces, (∃ i, tmem i f ∧ ¬ tmem i g) ∧
    ∃ y, InsideTri (Q f f.1) (Q f f.2.1) (Q f f.2.2) y ∧ InsideTri (Q g g.1) (Q g g.2.1) (Q g g.2.2) y

/-- Orientation of a tile. -/
@[expose] def tileOrient (Q : ℕ × ℕ × ℕ → ℕ → ℂ) (f : ℕ × ℕ × ℕ) : ℝ :=
  cdet (Q f f.2.1 - Q f f.1) (Q f f.2.2 - Q f f.1)

/-- Frames close to the identity, hinged along the non-parent interior edges. -/
structure Frames (hp : HParams) (t : ℝ) (par : ℕ → ℕ) where
  ρ : ℕ × ℕ × ℕ → ℂ
  τ : ℕ × ℕ × ℕ → ℂ
  hρ : ∀ f ∈ templateFaces, normSq (ρ f) = 1
  hρ1 : ∀ f ∈ templateFaces, ‖ρ f - 1‖ ≤ 2 ^ 10 * t
  hτ : ∀ f ∈ templateFaces, ‖τ f‖ ≤ 2 ^ 11 * t
  hinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v →
    ρ (leftFace u v) * flat t (hp.G (leftFace u v)) (Pc u) + τ (leftFace u v) =
      ρ (leftFace v u) * flat t (hp.G (leftFace v u)) (Pc u) + τ (leftFace v u) ∧
    ρ (leftFace u v) * flat t (hp.G (leftFace u v)) (Pc v) + τ (leftFace u v) =
      ρ (leftFace v u) * flat t (hp.G (leftFace v u)) (Pc v) + τ (leftFace v u)

/-- Position of the point `p` of face `f` in the frame of `face0`. -/
@[expose] noncomputable def Frames.X {hp : HParams} {t : ℝ} {par : ℕ → ℕ} (F : Frames hp t par)
    (f : ℕ × ℕ × ℕ) (p : ℂ) : ℂ :=
  F.ρ f * flat t (hp.G f) p + F.τ f


/-! ## Helpers -/

/-- A rotation-invariant property of the corners of a face can be read off any directed edge. -/
theorem face_rot_iff {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {u v : ℕ} (h : hasDEdge f u v = true)
    (P : ℕ → ℕ → ℕ → Prop) (hP : ∀ a b c, P a b c ↔ P b c a) :
    P f.1 f.2.1 f.2.2 ↔ P u v (succIn v f) := by
  have hd := face_facts f hf
  obtain ⟨a, b, c⟩ := f
  simp only at hd
  obtain ⟨_, h1, h2, h3, _⟩ := hd
  simp only [hasDEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · simp [succIn, Ne.symm h1]
  · rw [show succIn c (a, b, c) = a by simp [succIn, Ne.symm h3, Ne.symm h2]]; exact hP a b c
  · rw [show succIn a (a, b, c) = b by simp [succIn]]; exact (hP a b c).trans (hP b c a)

theorem cdet_rot (a b c : ℂ) : cdet (b - a) (c - a) = cdet (c - b) (a - b) := by
  simp [cdet]; ring

theorem insideTri_face_iff {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {u v : ℕ}
    (h : hasDEdge f u v = true) (q : ℕ → ℂ) (y : ℂ) :
    InsideTri (q f.1) (q f.2.1) (q f.2.2) y ↔ InsideTri (q u) (q v) (q (succIn v f)) y :=
  face_rot_iff hf h (fun a b c => InsideTri (q a) (q b) (q c) y) (fun _ _ _ => insideTri_rotate)

theorem cdet_face_eq {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {u v : ℕ}
    (h : hasDEdge f u v = true) (q : ℕ → ℂ) :
    cdet (q f.2.1 - q f.1) (q f.2.2 - q f.1) = cdet (q v - q u) (q (succIn v f) - q u) := by
  have := face_rot_iff hf h (fun a b c => cdet (q b - q a) (q c - q a) =
      cdet (q v - q u) (q (succIn v f) - q u)) (fun a b c => by rw [cdet_rot (q a)])
  exact this.mpr rfl

/-- Determinants are determined by the side lengths up to sign. -/
theorem cdet_sq_eq {u v u' v' : ℂ} (h1 : normSq u = normSq u') (h2 : normSq v = normSq v')
    (h3 : normSq (u - v) = normSq (u' - v')) : cdet u v ^ 2 = cdet u' v' ^ 2 := by
  have l1 := lagrange u v
  have l2 := lagrange u' v'
  have e1 := normSq_sub_eq u v
  have e2 := normSq_sub_eq u' v'
  rw [cdot_comm] at e1 e2
  have hc : cdot u v = cdot u' v' := by linarith
  rw [hc, h1, h2] at l1
  linarith

theorem HingeRel.symm {par : ℕ → ℕ} {f g : ℕ × ℕ × ℕ} (h : HingeRel par f g) : HingeRel par g f := by
  obtain ⟨u, v, h1, h2, rfl, rfl⟩ := h
  refine ⟨v, u, by rw [tIntEdgeB_comm]; exact h1, ?_, rfl, rfl⟩
  intro hp; apply h2
  rcases hp with hp | hp
  · exact Or.inr hp
  · exact Or.inl hp

theorem HingeRel.mem {par : ℕ → ℕ} {f g : ℕ × ℕ × ℕ} (h : HingeRel par f g) :
    f ∈ templateFaces ∧ g ∈ templateFaces := by
  obtain ⟨u, v, h1, -, rfl, rfl⟩ := h
  exact ⟨(edgeFacts_of_int h1).memL, (edgeFacts_of_int h1).memR⟩

/-- Squared side lengths of the flattened face. -/
theorem flat_len {hp : HParams} {t : ℝ} (ht : 0 ≤ t) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    {i j : ℕ} (hi : tmem i f) (hj : tmem j f) :
    normSq (flat t (hp.G f) (Pc i) - flat t (hp.G f) (Pc j)) =
      normSq (Pc i - Pc j) + t * (hp.H i - hp.H j) ^ 2 := by
  rw [flat_sub, normSq_flat ht, hp.cdot_G hf hj hi]

/-- The flattened face is counterclockwise. -/
theorem flat_orient {hp : HParams} {t : ℝ} (ht : 0 ≤ t) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    0 < cdet (flat t (hp.G f) (Pc f.2.1) - flat t (hp.G f) (Pc f.1))
      (flat t (hp.G f) (Pc f.2.2) - flat t (hp.G f) (Pc f.1)) := by
  rw [flat_sub, flat_sub, cdet_flat]
  have h1 := face_cdet_ge hf
  have h2 := flatK_nonneg ht (hp.G f)
  have h3 := normSq_nonneg (hp.G f)
  have h4 : (0 : ℝ) < (1 / 2) ^ 282 := by positivity
  have h5 : 0 < 1 + flatK t (hp.G f) * normSq (hp.G f) := by positivity
  exact mul_pos h5 (lt_of_lt_of_le h4 h1)

theorem tmem_succIn (z : ℕ) (f : ℕ × ℕ × ℕ) : tmem (succIn z f) f := by
  unfold succIn tmem; split_ifs <;> simp

theorem tmem_corners (f : ℕ × ℕ × ℕ) : tmem f.1 f ∧ tmem f.2.1 f ∧ tmem f.2.2 f := by
  simp [tmem]


theorem norm_eq_one_of_normSq {z : ℂ} (h : normSq z = 1) : ‖z‖ = 1 := by
  rw [Complex.norm_def, h, Real.sqrt_one]

/-- One step of frame propagation across a hinge. -/
theorem trans_step {t : ℝ} (ht : 0 ≤ t) {ρf τf ρg τg Gf Gg pu pv : ℂ}
    (hρf : normSq ρf = 1) (hρg : normSq ρg = 1) (hGf : ‖Gf‖ ≤ 2) (hGg : ‖Gg‖ ≤ 2)
    (hu : ‖pu‖ ≤ 1) (huv : pu ≠ pv)
    (eu : ρf * flat t Gf pu + τf = ρg * flat t Gg pu + τg)
    (ev : ρf * flat t Gf pv + τf = ρg * flat t Gg pv + τg) :
    ‖ρg - 1‖ ≤ ‖ρf - 1‖ + 4 * t ∧ ‖τg‖ ≤ ‖τf‖ + 9 * t := by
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
  have hAmB : ‖A - Bv‖ ≤ 4 * t * ‖d‖ := by
    have e : A - Bv = ((flatK t Gf * cdot Gf d : ℝ) : ℂ) * Gf -
        ((flatK t Gg * cdot Gg d : ℝ) : ℂ) * Gg := by simp only [A, Bv, flat]; ring
    rw [e]
    have k1 := flatK_le ht Gf
    have k2 := flatK_le ht Gg
    have k1' := flatK_nonneg ht Gf
    have k2' := flatK_nonneg ht Gg
    have c1 := abs_cdot_le Gf d
    have c2 := abs_cdot_le Gg d
    have hn1 : ‖((flatK t Gf * cdot Gf d : ℝ) : ℂ) * Gf‖ ≤ 2 * t * ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg k1']
      calc flatK t Gf * |cdot Gf d| * ‖Gf‖ ≤ (t / 2) * (2 * ‖d‖) * 2 := by
            gcongr
            · nlinarith [norm_nonneg d]
        _ = 2 * t * ‖d‖ := by ring
    have hn2 : ‖((flatK t Gg * cdot Gg d : ℝ) : ℂ) * Gg‖ ≤ 2 * t * ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg k2']
      calc flatK t Gg * |cdot Gg d| * ‖Gg‖ ≤ (t / 2) * (2 * ‖d‖) * 2 := by
            gcongr
            · nlinarith [norm_nonneg d]
        _ = 2 * t * ‖d‖ := by ring
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * t * ‖d‖ + 2 * t * ‖d‖ := add_le_add hn1 hn2
      _ = 4 * t * ‖d‖ := by ring
  have hρgf : ρg = ρf * A / Bv := by rw [eq_div_iff hB0]; linear_combination -hAB
  have hdiff : ‖ρf - ρg‖ ≤ 4 * t := by
    have e : ρf - ρg = ρf * (Bv - A) / Bv := by rw [hρgf]; field_simp
    rw [e, norm_div, norm_mul, nf, one_mul, norm_sub_rev, div_le_iff₀ hBpos]
    calc ‖A - Bv‖ ≤ 4 * t * ‖d‖ := hAmB
      _ ≤ 4 * t * ‖Bv‖ := by gcongr
  refine ⟨?_, ?_⟩
  · calc ‖ρg - 1‖ = ‖(ρf - 1) - (ρf - ρg)‖ := by ring_nf
      _ ≤ ‖ρf - 1‖ + ‖ρf - ρg‖ := norm_sub_le _ _
      _ ≤ ‖ρf - 1‖ + 4 * t := by gcongr
  · have eτ : τg = τf + (ρf * (flat t Gf pu - pu) - ρg * (flat t Gg pu - pu) + (ρf - ρg) * pu) := by
      linear_combination -eu
    have f1 := norm_flat_sub_le ht Gf pu
    have f2 := norm_flat_sub_le ht Gg pu
    have b1 : t / 2 * ‖Gf‖ ^ 2 * ‖pu‖ ≤ 2 * t := by
      have : ‖Gf‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg Gf]
      calc t / 2 * ‖Gf‖ ^ 2 * ‖pu‖ ≤ t / 2 * 4 * 1 := by gcongr
        _ = 2 * t := by ring
    have b2 : t / 2 * ‖Gg‖ ^ 2 * ‖pu‖ ≤ 2 * t := by
      have : ‖Gg‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg Gg]
      calc t / 2 * ‖Gg‖ ^ 2 * ‖pu‖ ≤ t / 2 * 4 * 1 := by gcongr
        _ = 2 * t := by ring
    rw [eτ]
    calc _ ≤ ‖τf‖ + ‖ρf * (flat t Gf pu - pu) - ρg * (flat t Gg pu - pu) + (ρf - ρg) * pu‖ :=
          norm_add_le _ _
      _ ≤ ‖τf‖ + (‖ρf * (flat t Gf pu - pu)‖ + ‖ρg * (flat t Gg pu - pu)‖ + ‖(ρf - ρg) * pu‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖τf‖ + (2 * t + 2 * t + 4 * t * 1) := by
          rw [norm_mul, norm_mul, norm_mul, nf, ng, one_mul, one_mul]
          gcongr
          · exact f1.trans b1
          · exact f2.trans b2
      _ ≤ ‖τf‖ + 9 * t := by nlinarith

variable {hp : HParams} {t : ℝ} {par : ℕ → ℕ} {Q : ℕ × ℕ × ℕ → ℕ → ℂ}

theorem Layout.conj (hL : Layout hp t par Q) :
    Layout hp t par (fun f i => (starRingEnd ℂ) (Q f i)) := by
  refine ⟨fun f hf i j hi hj => ?_, fun u v h1 h2 => ?_⟩
  · show normSq ((starRingEnd ℂ) (Q f i) - (starRingEnd ℂ) (Q f j)) = _
    rw [← map_sub, normSq_conj]; exact hL.len f hf i j hi hj
  · obtain ⟨a, b⟩ := hL.hinge u v h1 h2
    exact ⟨congrArg _ a, congrArg _ b⟩

theorem OverlapC.of_conj (h : OverlapC (fun f i => (starRingEnd ℂ) (Q f i))) : OverlapC Q := by
  obtain ⟨f, hf, g, hg, hfg, y, h1, h2⟩ := h
  refine ⟨f, hf, g, hg, hfg, (starRingEnd ℂ) y, ?_, ?_⟩
  · rw [← insideTri_conj]; simpa using h1
  · rw [← insideTri_conj]; simpa using h2

/-- Tiles are non-degenerate. -/
theorem Layout.orient_ne (hL : Layout hp t par Q) (ht : 0 ≤ t) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) : tileOrient Q f ≠ 0 := by
  intro h0
  obtain ⟨ha, hb, hc⟩ := tmem_corners f
  have hpos := flat_orient (hp := hp) ht hf
  have e : cdet (Q f f.2.1 - Q f f.1) (Q f f.2.2 - Q f f.1) ^ 2 =
      cdet (flat t (hp.G f) (Pc f.2.1) - flat t (hp.G f) (Pc f.1))
        (flat t (hp.G f) (Pc f.2.2) - flat t (hp.G f) (Pc f.1)) ^ 2 := by
    apply cdet_sq_eq
    · rw [hL.len f hf _ _ hb ha, flat_len ht hf hb ha]
    · rw [hL.len f hf _ _ hc ha, flat_len ht hf hc ha]
    · rw [show Q f f.2.1 - Q f f.1 - (Q f f.2.2 - Q f f.1) = Q f f.2.1 - Q f f.2.2 by ring,
        show flat t (hp.G f) (Pc f.2.1) - flat t (hp.G f) (Pc f.1) -
          (flat t (hp.G f) (Pc f.2.2) - flat t (hp.G f) (Pc f.1)) =
          flat t (hp.G f) (Pc f.2.1) - flat t (hp.G f) (Pc f.2.2) by ring,
        hL.len f hf _ _ hb hc, flat_len ht hf hb hc]
  unfold tileOrient at h0
  rw [h0] at e
  have : (0 : ℝ) < _ ^ 2 := pow_pos hpos 2
  linarith

/-- Hinged tiles of opposite orientation overlap. -/
theorem Layout.orient_hinge (hL : Layout hp t par Q) {f g : ℕ × ℕ × ℕ}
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
theorem Layout.orient_cases (hL : Layout hp t par Q) (ht : 0 ≤ t) (hpar : IsRimForest par) :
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
theorem Layout.frames (hL : Layout hp t par Q) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) (hpos : ∀ f ∈ templateFaces, 0 < tileOrient Q f) :
    ∃ F : Frames hp t par, ∃ ρ₀ τ₀ : ℂ, ρ₀ ≠ 0 ∧
      ∀ f ∈ templateFaces, ∀ i, tmem i f → Q f i = ρ₀ * F.X f (Pc i) + τ₀ := by
  have ht' : 0 ≤ t := ht0.le
  -- the motions `M_f`
  have hM : ∀ f : ℕ × ℕ × ℕ, ∃ ρ τ : ℂ, f ∈ templateFaces → normSq ρ = 1 ∧
      ∀ i, tmem i f → Q f i = ρ * flat t (hp.G f) (Pc i) + τ := by
    intro f
    by_cases hf : f ∈ templateFaces
    · obtain ⟨ha, hb, hc⟩ := tmem_corners f
      have hlen : ∀ i j, tmem i f → tmem j f →
          normSq (flat t (hp.G f) (Pc i) - flat t (hp.G f) (Pc j)) = normSq (Q f i - Q f j) := by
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
      Q f i = ρ₀ * (ρ f * flat t (hp.G f) (Pc i) + τ f) + τ₀ := by
    intro f hf i hi
    rw [(hM f hf).2 i hi]; simp only [ρ, τ]; field_simp; ring
  have hunit : ∀ f ∈ templateFaces, normSq (ρ f) = 1 := by
    intro f hf; simp only [ρ, map_div₀, (hM f hf).1, hρ₀]; norm_num
  have hhinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v →
      ρ (leftFace u v) * flat t (hp.G (leftFace u v)) (Pc u) + τ (leftFace u v) =
        ρ (leftFace v u) * flat t (hp.G (leftFace v u)) (Pc u) + τ (leftFace v u) ∧
      ρ (leftFace u v) * flat t (hp.G (leftFace u v)) (Pc v) + τ (leftFace u v) =
        ρ (leftFace v u) * flat t (hp.G (leftFace v u)) (Pc v) + τ (leftFace v u) := by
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
    (fun f n => ‖ρ f - 1‖ ≤ 4 * n * t ∧ ‖τ f‖ ≤ 9 * n * t)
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
      have huv : Pc u ≠ Pc v := by
        intro h
        have := normSq_edge_ge he
        rw [h, sub_self, map_zero] at this
        have : (0 : ℝ) < (1 / 2) ^ 232 := by positivity
        linarith
      obtain ⟨k1, k2⟩ := trans_step ht' (hunit _ E.memL) (hunit _ E.memR)
        (hp.norm_G_le E.memL) (hp.norm_G_le E.memR) (norm_Pc_le hu71) huv eu ev
      push_cast
      constructor <;> linarith)
    (by
      intro f n m hnm ⟨h1, h2⟩
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      constructor
      · calc _ ≤ 4 * (n : ℝ) * t := h1
          _ ≤ 4 * m * t := by gcongr
      · calc _ ≤ 9 * (n : ℝ) * t := h2
          _ ≤ 9 * m * t := by gcongr)
  refine ⟨⟨ρ, τ, hunit, ?_, ?_, hhinge⟩, ρ₀, τ₀, hρ₀ne, fun f hf i hi => hQ f hf i hi⟩
  · intro f hf; have := (hb f hf).1; push_cast at this; linarith
  · intro f hf; have := (hb f hf).2; push_cast at this; linarith

end Analysis
end FlatDurer

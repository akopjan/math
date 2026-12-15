module

public import FlatDurer.Final
public import FlatDurer.AllAxes.Main
public import FlatDurer.ConjectureDefs
public import FlatDurer.Geometry.CapAngles

public section

/-!
# The conjectures refuted

Dürer's conjecture and the strong and weak flat Dürer conjectures (`Defs.lean`) are false: the
strong form by the 276-vertex polyhedron squeezed vertically (`Final.final_fixedAxisClosed`), the
weak form by the polyhedron for every axis (`axes_oneSolidAllAxes`), and Dürer's conjecture by any
one of the squeezed 276-vertex polyhedra.  The same polyhedra refute the forms that only ask for
arbitrarily strong squeezes with a net (`ConjectureDefs.lean`).  The three forms of the flat cap
conjecture are refuted by the cap below `ABD`: the uniform form by the caps of
`Final.final_arbitrarilyFlatOpenCap`, the squeeze forms by the squeezes of that cap, and the form
whose threshold depends on the number of vertices and faces and on a lower bound on the face angles
by the same squeezes, whose 71 vertices, 137 faces and lower bound on the face angles
(`geom_cap_angles`) do not change.  `squeezedOpenCap'` exhibits the cap and its squeezes.
-/

namespace FlatDurer
namespace Conjectures

theorem norm_e₃ : ‖e₃‖ = 1 := by
  simp [e₃]

/-- The strong flat Dürer conjecture is false. -/
theorem not_strongFlatDurer' : ¬ StrongFlatDurer := by
  intro h
  obtain ⟨S, -, -, hS, hsq⟩ := Final.final_fixedAxisClosed
  obtain ⟨s₀, hs₀, H⟩ := h S hS e₃ norm_e₃
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 32768 := by positivity
  obtain ⟨φ, hφ⟩ := H (min s₀ ((1 / 2 : ℝ) ^ 32768)) (lt_min hs₀ hpos) (min_le_left _ _)
  exact (hsq _ (lt_min hs₀ hpos) (min_le_right _ _)).2.2.2 φ hφ

/-- The weak flat Dürer conjecture is false. -/
theorem not_weakFlatDurer' : ¬ WeakFlatDurer := by
  intro h
  obtain ⟨S, -, -, hS, -, hsq⟩ := axes_oneSolidAllAxes
  obtain ⟨u, hu, s₀, hs₀, H⟩ := h S hS
  obtain ⟨φ, hφ⟩ := H (min s₀ 1) (lt_min hs₀ one_pos) (min_le_left _ _)
  exact (hsq u hu _ (lt_min hs₀ one_pos) (min_le_right _ _)).2.2 φ hφ

/-- Dürer's conjecture is false. -/
theorem not_durerConjecture' : ¬ DurerConjecture := by
  intro h
  obtain ⟨S, -, -, -, hsq⟩ := Final.final_fixedAxisClosed
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 32768 := by positivity
  obtain ⟨hP, -, hno⟩ := hsq _ hpos le_rfl
  obtain ⟨φ, hφ⟩ := h _ hP
  exact hno.2 φ hφ

/-! ## Arbitrarily flat squeezes -/

/-- The strong flat Dürer conjecture is false even in its weakest form. -/
theorem not_strongFlatDurerArbitrarilyFlat' : ¬ StrongFlatDurerArbitrarilyFlat := by
  intro h
  obtain ⟨S, -, -, hS, hsq⟩ := Final.final_fixedAxisClosed
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 32768 := by positivity
  obtain ⟨s, hs0, hs, φ, hφ⟩ := h S hS e₃ norm_e₃ _ hpos
  exact (hsq s hs0 hs).2.2.2 φ hφ

/-- The weak flat Dürer conjecture is false even in its weakest form. -/
theorem not_weakFlatDurerArbitrarilyFlat' : ¬ WeakFlatDurerArbitrarilyFlat := by
  intro h
  obtain ⟨S, -, -, hS, -, hsq⟩ := axes_oneSolidAllAxes
  obtain ⟨u, hu, H⟩ := h S hS
  obtain ⟨s, hs0, hs1, φ, hφ⟩ := H 1 one_pos
  exact (hsq u hu s hs0 hs1).2.2 φ hφ

/-! ## Nearly flat convex caps -/

/-- Uniform threshold: refuted by the caps of `final_arbitrarilyFlatOpenCap`. -/
theorem not_flatCapUniform' : ¬ FlatCapUniform := by
  rintro ⟨Φ, hΦ, H⟩
  obtain ⟨S, n, c, hP, hn, hcap, htilt, -, -, hno⟩ := Final.final_arbitrarilyFlatOpenCap Φ hΦ
  obtain ⟨φ, hφ⟩ := H S n c hP hn hcap htilt
  exact hno.2 φ hφ

theorem squeeze_neg (v : E3) (s : ℝ) : squeeze (-v) s = squeeze v s := by
  funext x
  simp only [squeeze, inner_neg_left, neg_smul, smul_neg, mul_neg, neg_neg]

theorem squeezed_capAxis (s : ℝ) : squeezed solid capAxis s = squeezed solid e₃ s := by
  simp only [squeezed, capAxis, squeeze_neg]

theorem solid_isTriangulatedPolytope : IsTriangulatedPolytope solid := by
  have := geom_squeezed_isTriangulatedPolytope (s := 1) one_pos
  rwa [Final.squeezed_one'] at this

theorem solid_isCap : IsCap solid capAxis 0 := by
  have := geom_squeezed_isCap (s := 1) one_pos
  rwa [Final.squeezed_one'] at this

/-- The squeezes of the cap below `ABD` along its axis have no net. -/
theorem capSqueeze_hasNoNet {s : ℝ} (hs0 : 0 < s) (hs : s ≤ (1 / 2 : ℝ) ^ 32768) :
    HasNoNet (capFaces (squeezed solid capAxis s) capAxis (s * 0)) := by
  rw [squeezed_capAxis, mul_zero, geom_capFaces_squeezed hs0]
  exact Final.cell_hasNoNet' (by norm_num) hs0 hs

/-- The cap below `ABD`, with 71 of the 276 vertices and 137 faces: its squeezes along its axis by
`0 < s ≤ 2⁻³²⁷⁶⁸` are convex caps without a net. -/
theorem squeezedOpenCap' :
    ∃ (S : Finset E3) (n : E3) (c : ℝ), S.card = 276 ∧ IsTriangulatedPolytope S ∧ ‖n‖ = 1 ∧
      IsCap S n c ∧ (S.filter fun p => c ≤ inner ℝ n p).card = 71 ∧ (capFaces S n c).card = 137 ∧
      ∀ s : ℝ, 0 < s → s ≤ (1 / 2 : ℝ) ^ 32768 →
        IsCap (squeezed S n s) n (s * c) ∧ HasNoNet (capFaces (squeezed S n s) n (s * c)) := by
  refine ⟨solid, capAxis, 0, geom_solid_card, solid_isTriangulatedPolytope, geom_norm_capAxis,
    solid_isCap, ?_, ?_, ?_⟩
  · have := geom_cap_vertices_card (s := 1) one_pos
    rwa [Final.squeezed_one'] at this
  · have := geom_capFaces_card (s := 1) one_pos
    rwa [Final.squeezed_one'] at this
  · intro s hs0 hs
    refine ⟨?_, capSqueeze_hasNoNet hs0 hs⟩
    rw [squeezed_capAxis, mul_zero]
    exact geom_squeezed_isCap hs0

/-- Flattening a cap: refuted even in its weakest form, by the cap below `ABD`. -/
theorem not_flatCapSqueezeArbitrarilyFlat' : ¬ FlatCapSqueezeArbitrarilyFlat := by
  intro h
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 32768 := by positivity
  obtain ⟨s, hs0, hs, φ, hφ⟩ :=
    h solid capAxis 0 solid_isTriangulatedPolytope geom_norm_capAxis solid_isCap _ hpos
  exact (capSqueeze_hasNoNet hs0 hs).2 φ hφ

/-- Flattening a cap: every sufficiently strong squeeze need not have a net. -/
theorem not_flatCapSqueeze' : ¬ FlatCapSqueeze := by
  intro h
  apply not_flatCapSqueezeArbitrarilyFlat'
  intro S n c hP hn hcap s₀ hs₀
  obtain ⟨s₁, hs₁, H⟩ := h S n c hP hn hcap
  exact ⟨min s₀ s₁, lt_min hs₀ hs₁, min_le_left _ _, H _ (lt_min hs₀ hs₁) (min_le_right _ _)⟩

/-- Threshold depending on the numbers of vertices and faces and on a lower bound on the face
angles: refuted by the squeezes of the cap below `ABD`. -/
theorem not_flatCapShape' : ¬ FlatCapShape := by
  rintro ⟨Φ, hΦ, H⟩
  obtain ⟨θ₀, hθ₀, hang⟩ := geom_cap_angles
  have hδ : 0 < Φ 71 137 θ₀ := hΦ 71 137 θ₀ hθ₀
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 32768 := by positivity
  set s := min (Φ 71 137 θ₀) ((1 / 2 : ℝ) ^ 32768) with hs_def
  have hs0 : 0 < s := lt_min hδ hpos
  have hs : s ≤ (1 / 2 : ℝ) ^ 32768 := min_le_right _ _
  have hs1 : s ≤ 1 := hs.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have htilt : TiltLT (squeezed solid e₃ s) capAxis 0
      (Φ ((squeezed solid e₃ s).filter fun p => (0 : ℝ) ≤ inner ℝ capAxis p).card
        (capFaces (squeezed solid e₃ s) capAxis 0).card θ₀) := by
    rw [geom_cap_vertices_card hs0, geom_capFaces_card hs0]
    exact geom_squeezed_tilt hs0 hs1 (min_le_left _ _)
  obtain ⟨φ, hφ⟩ := H (squeezed solid e₃ s) capAxis 0 θ₀ (geom_squeezed_isTriangulatedPolytope hs0)
    geom_norm_capAxis (geom_squeezed_isCap hs0) hθ₀ (hang s hs0 hs1) htilt
  rw [geom_capFaces_squeezed hs0] at hφ
  exact (Final.cell_hasNoNet' (by norm_num) hs0 hs).2 φ hφ

end Conjectures
end FlatDurer

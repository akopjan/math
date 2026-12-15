module

public import AntiDurer.RigidExtension
public import AntiDurer.GeometricBridge

public section

/-! # Equivalence of finite nets and rigid affine sheets -/

namespace AntiDurer

open FlatDurer

/-- A finite net can be represented by affine maps that are rigid on its whole polygons. -/
theorem affineSheet_of_isNet {F : Finset (Finset E3)}
    (hne : ∀ T ∈ F, T.Nonempty) {φ : Finset E3 → E3 → E2}
    (hnet : IsNet F φ) :
    ∃ layout : AffineSheet F, ∀ T ∈ F, ∀ p ∈ T, layout.motion T p = φ T p := by
  classical
  have hex : ∀ T : Finset E3, ∃ f : E3 →ᵃ[ℝ] E2,
      (T ∈ F → ∀ p ∈ T, f p = φ T p) ∧
      (T ∈ F → ∀ p ∈ convexHull ℝ (T : Set E3),
        ∀ q ∈ convexHull ℝ (T : Set E3), dist (f p) (f q) = dist p q) := by
    intro T
    by_cases hT : T ∈ F
    · obtain ⟨f, hf, hiso⟩ := finite_isometry_convexHull_extension T (hne T hT)
        (φ T) (hnet.1 T hT)
      exact ⟨f, fun _ => hf, fun _ => hiso⟩
    · exact ⟨0, fun h => (hT h).elim, fun h => (hT h).elim⟩
  choose motion hagree hiso using hex
  have himage : ∀ T ∈ F,
      motion T '' convexHull ℝ (T : Set E3) = tile φ T := by
    intro T hT
    rw [AffineMap.image_convexHull]
    apply congrArg (convexHull ℝ)
    apply Set.image_congr
    intro p hp
    exact hagree T hT p hp
  let layout : AffineSheet F :=
    { motion := motion
      isometry_on_face := hiso
      uncut := fun A B => Hinged φ A B
      connected := hnet.2.1
      shared_endpoints := by
        intro A hA B hB hhinge
        obtain ⟨p, q, hpq, hpA, hqA, hpB, hqB, hp, hq⟩ := hhinge
        refine ⟨p, q, hpq, hpA, hqA, hpB, hqB, ?_, ?_⟩
        · rw [hagree A hA p hpA, hagree B hB p hpB]
          exact hp
        · rw [hagree A hA q hqA, hagree B hB q hqB]
          exact hq
      no_overlap := by
        intro A hA B hB hAB hover
        apply hnet.2.2
        refine ⟨A, hA, B, hB, hAB, ?_⟩
        simpa only [himage A hA, himage B hB] using hover }
  exact ⟨layout, hagree⟩

theorem exists_net_iff_nonempty_affineSheet {F : Finset (Finset E3)}
    (hne : ∀ T ∈ F, T.Nonempty) :
    (∃ φ : Finset E3 → E3 → E2, IsNet F φ) ↔ Nonempty (AffineSheet F) := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨layout, _⟩ := affineSheet_of_isNet hne hφ
    exact ⟨layout⟩
  · rintro ⟨layout⟩
    exact ⟨fun T => layout.motion T, layout.isNet⟩

theorem exists_facet_net_iff_nonempty_affineSheet {S : Finset E3}
    {F : Finset (Finset E3)} (hF : F ⊆ facets S) :
    (∃ φ : Finset E3 → E3 → E2, IsNet F φ) ↔ Nonempty (AffineSheet F) :=
  exists_net_iff_nonempty_affineSheet (fun _T hT => (mem_facets.mp (hF hT)).1.1)

/-- Admissible sheet bounds are unchanged when every face map is required to be affine
and isometric on the whole polygon. -/
theorem hasAtMostSheets_iff_affineSheets {S : Finset E3} {n : ℕ} :
    HasAtMostSheets S n ↔
      ∃ k : ℕ, k ≤ n ∧ ∃ part : Fin k → Finset (Finset E3),
        (∀ i, (part i).Nonempty) ∧
        (∀ i, part i ⊆ facets S) ∧
        (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
        (∀ F ∈ facets S, ∃ i, F ∈ part i) ∧
        Nonempty (∀ i, AffineSheet (part i)) := by
  classical
  constructor
  · rintro ⟨k, hk, part, hne, hsub, hdisj, hcover, hnets⟩
    have hlayouts : ∀ i, Nonempty (AffineSheet (part i)) := fun i =>
      (exists_facet_net_iff_nonempty_affineSheet (hsub i)).mp (hnets i)
    exact ⟨k, hk, part, hne, hsub, hdisj, hcover,
      ⟨fun i => Classical.choice (hlayouts i)⟩⟩
  · rintro ⟨k, hk, part, hne, hsub, hdisj, hcover, ⟨layout⟩⟩
    exact (hasAtMostSheets_of_affineSheets S part hne hsub hdisj hcover layout).mono hk

end AntiDurer

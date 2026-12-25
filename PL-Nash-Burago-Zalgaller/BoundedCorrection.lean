module

public import Correction

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped RealInnerProductSpace
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Each one-point correction has two modes per old rigid piece.
This exponential bound is independent of all angles and distances. -/
theorem bounded_mark_correction_isometric_cover {ι : Type*} (I : Finset ι)
    (K : Set E) (hK : IsCompact K) (hconv : Convex ℝ K)
    (U : E → F) (hU : LipschitzOnWith 1 U K)
    (p : ι → E) (q : ι → F)
    (hp : ∀ i ∈ I, p i ∈ K)
    (hother : ∀ i ∈ I, ∃ x ∈ K, x ≠ p i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hboundary : ∀ x ∈ K, x ∉ interior K →
      ∀ i ∈ I, ‖U x-q i‖ ≤ ‖x-p i‖)
    (C : Finset (Set E)) (hsub : ∀ c ∈ C, c ⊆ K)
    (hcover : ∀ x ∈ K, ∃ c ∈ C, x ∈ c)
    (hiso : ∀ c ∈ C, ∀ x ∈ c, ∀ y ∈ c, ‖U x-U y‖ = ‖x-y‖) :
    ∃ V : E → F, LipschitzOnWith 1 V K ∧
      (∀ x ∈ K, x ∉ interior K → V x = U x) ∧
      (∀ i ∈ I, V (p i) = q i) ∧
      ∃ D : Finset (Set E), D.card ≤ C.card * 2^I.card ∧ (∀ d ∈ D, d ⊆ K) ∧
        (∀ x ∈ K, ∃ d ∈ D, x ∈ d) ∧
        ∀ d ∈ D, ∀ x ∈ d, ∀ y ∈ d, ‖V x-V y‖ = ‖x-y‖ := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨U,hU,fun _ _ _ => rfl,by simp,C,by simp,hsub,hcover,hiso⟩
  | @insert i J hi ih =>
    obtain ⟨W,hW,hWboundary,hWmarks,C',hC'card,hC'sub,hC'cover,hC'iso⟩ := ih
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hother j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hpair j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk))
      (fun x hx hxi j hj => hboundary x hx hxi j (Finset.mem_insert_of_mem hj))
    have hb : ∀ x ∈ K, x ∉ interior K → ‖W x-q i‖ ≤ ‖x-p i‖ := by
      intro x hx hxi
      rw [hWboundary x hx hxi]
      exact hboundary x hx hxi i (Finset.mem_insert_self _ _)
    obtain ⟨V,hV,hVi,hVkeep,hVgraph⟩ :=
      one_point_correction_convex K hK hconv W hW (p i) (q i)
        (hp i (Finset.mem_insert_self _ _))
        (hother i (Finset.mem_insert_self _ _)) hb
    have hcover' : K ⊆ ⋃ c : C', c.val := by
      intro x hx
      obtain ⟨c,hc,hxc⟩ := hC'cover x hx
      exact mem_iUnion.mpr ⟨⟨c,hc⟩,hxc⟩
    obtain ⟨D,hDsub,hDcover,hDiso⟩ := correction_finite_isometric_cover K hconv (p i)
      (hp i (Finset.mem_insert_self _ _)) (q i) W V hW hVgraph
      (fun c : C' => c.val) (fun c => hC'sub _ c.property) hcover'
      (fun c => hC'iso _ c.property)
    refine ⟨V,hV,?_,?_,Finset.univ.image D,?_,?_,?_,?_⟩
    · intro x hx hxi
      exact (hVkeep x hx (hb x hx hxi)).trans (hWboundary x hx hxi)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hVi
      · rw [hVkeep (p j) (hp j (Finset.mem_insert_of_mem hj)), hWmarks j hj]
        rw [hWmarks j hj]
        exact hpair j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
    · calc
        (Finset.univ.image D).card ≤ (Finset.univ : Finset (C' × Bool)).card := Finset.card_image_le
        _ = C'.card*2 := by simp
        _ ≤ (C.card*2^J.card)*2 := Nat.mul_le_mul_right 2 hC'card
        _ = C.card*2^(insert i J).card := by rw [Finset.card_insert_of_notMem hi,pow_succ,Nat.mul_assoc]
    · intro d hd
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
      exact hDsub a
    · intro x hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp (hDcover hx)
      exact ⟨D a,Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩,ha⟩
    · intro d hd
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
      exact hDiso a

end PL

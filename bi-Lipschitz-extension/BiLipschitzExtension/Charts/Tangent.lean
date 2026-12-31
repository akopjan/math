module

public import BiLipschitzExtension.Charts.Scaled

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

/-- The rank-two column update as a continuous linear map. -/
def columnUpdateL {n : ℕ} (j q : Fin n) (u : E n) (χ : ℝ) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ (E n) +
    χ • (EuclideanSpace.proj (𝕜:=ℝ) j).smulRight (u-basisVec j) +
    χ • (EuclideanSpace.proj (𝕜:=ℝ) q).smulRight
      (-(u q) • basisVec j + (u j) • basisVec q - basisVec q)

theorem columnUpdateL_apply {n : ℕ} (j q : Fin n) (u : E n) (χ : ℝ) (v : E n) :
    columnUpdateL j q u χ v = columnUpdate j q u χ v := by
  simp [columnUpdateL,columnUpdate,smul_smul]

theorem columnUpdate_new {n : ℕ} (j q : Fin n) (hjq : j ≠ q) (u : E n) :
    columnUpdateL j q u 1 (basisVec j) = u := by
  rw [columnUpdateL_apply]
  simp [columnUpdate,basisVec,hjq.symm]

theorem columnUpdate_old {n : ℕ} (j q i : Fin n) (hij : i ≠ j) (hiq : i ≠ q)
    (u : E n) (χ : ℝ) :
    columnUpdateL j q u χ (basisVec i) = basisVec i := by
  rw [columnUpdateL_apply]
  simp [columnUpdate,basisVec,hij.symm,hiq.symm]

/-- The oscillatory increment and its error give new fields with a uniform
lower singular value and retain the completed columns. The derivative
identity and error bound are explicit inputs. -/
theorem tangentUpdate {m : ℕ} (F : Fields m) (j q : Fin (m+1)) (hjq : j ≠ q)
    (χ : E (m+1) → ℝ) (V U W : E (m+1) → E (m+1))
    (E₀ : E (m+1) → Frame m)
    (hV : scaled V) (hE : scaled E₀)
    (hscaled : scaled (fun x => (F.A x).comp (columnUpdateL j q (U x) (χ x))))
    {e μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hA : ∀ x ∈ half m, ∀ v, μ*‖v‖ ≤ ‖F.A x v‖)
    (hL : ∀ x ∈ half m, ∀ v, ν*‖v‖ ≤ ‖columnUpdateL j q (U x) (χ x) v‖)
    (hEe : ∀ x ∈ half m, ‖E₀ x‖ ≤ μ*ν/2)
    (hVe : ∀ x ∈ half m, ‖V x‖ ≤ e)
    (hVreg : EqOn V (fun _ => 0) (regular F))
    (hEreg : EqOn E₀ (fun _ => 0) (regular F))
    (hUreg : EqOn U (fun _ => basisVec j) (regular F))
    (hW : ∀ x ∈ half m, F.A x (W x) = jac F x (basisVec j))
    (hderiv : ∀ x ∈ half m, ∀ i,
      (height x • fderiv ℝ (fun z => F.P z + V z) x) (basisVec i) =
        jac F x (basisVec i) + (if i = j then χ x • F.A x (U x-W x) else 0) +
          E₀ x (basisVec i)) :
    ∃ G : Fields m, preserve F G e ∧
      (∀ x ∈ half m, χ x = 1 → column G j x) ∧
      ∀ i, i ≠ j → i ≠ q → ∀ x ∈ half m, column F i x → column G i x := by
  let A₀ := fun x => (F.A x).comp (columnUpdateL j q (U x) (χ x))
  have hfield : ∀ x ∈ half m, ∀ v, μ*ν/2*‖v‖ ≤ ‖(A₀ x+E₀ x) v‖ := by
    intro x hx v
    have hprod : ∀ w, (μ*ν)*‖w‖ ≤ ‖A₀ x w‖ := by
      intro w
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hL x hx w) hμ.le).trans (hA x hx _)
    exact lower_perturbation (A₀ x) (E₀ x) hprod (hEe x hx) v
  let G : Fields m :=
    ⟨fun x => F.P x+V x,fun x => A₀ x+E₀ x,
      scaled_add F.pBound hV,scaled_add hscaled hE,⟨μ*ν/2,by positivity,hfield⟩⟩
  have hp : EqOn G.P F.P (regular F) := by
    intro x hx
    change F.P x + V x = F.P x
    rw [show V x = 0 from hVreg hx, add_zero]
  have hAr : EqOn G.A F.A (regular F) := by
    intro x hx
    have he : E₀ x = 0 := hEreg hx
    have hu : U x = basisVec j := hUreg hx
    apply ContinuousLinearMap.ext
    intro w
    change F.A x (columnUpdateL j q (U x) (χ x) w) + E₀ x w = F.A x w
    rw [he,hu,columnUpdateL_apply,columnUpdate_id j q hjq]
    simp
  refine ⟨G,⟨?_,hp,hAr,regular_preserved hp hAr⟩,?_,?_⟩
  · intro x hx
    change dist (F.P x + V x) (F.P x) ≤ e
    simpa [dist_eq_norm] using hVe x hx
  · intro x hx hc
    change (height x • fderiv ℝ (fun z => F.P z + V z) x) (basisVec j) =
      F.A x (columnUpdateL j q (U x) (χ x) (basisVec j)) + E₀ x (basisVec j)
    rw [hderiv x hx j, ite_eq_left rfl, hc,one_smul, columnUpdate_new j q hjq,
      map_sub,← hW x hx]
    abel
  · intro i hij hiq x hx hh
    change jac F x (basisVec i) = F.A x (basisVec i) at hh
    change (height x • fderiv ℝ (fun z => F.P z + V z) x) (basisVec i) =
      F.A x (columnUpdateL j q (U x) (χ x) (basisVec i)) + E₀ x (basisVec i)
    rw [hderiv x hx i,ite_eq_right hij,add_zero,columnUpdate_old j q i hij hiq,hh]

end BiLipschitzExtension
end

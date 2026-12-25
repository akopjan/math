module

public import FaceTube

@[expose] public section

/-! Restriction of the open domains of the exterior maps. -/

noncomputable section
open Set Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- The state with smaller domains. -/
def SkeletonState.shrink (st : SkeletonState X N) (D : X.K.faces → Set (PL.𝔼 n))
    (hD : ∀ σ : X.K.faces, σ.val ∉ st.S → IsOpen (D σ))
    (h1 : ∀ σ : X.K.faces, σ.val ∉ st.S → st.extAdm σ ⊆ D σ)
    (h2 : ∀ σ : X.K.faces, σ.val ∉ st.S → D σ ⊆ st.extDom σ) : SkeletonState X N :=
  { st with
    extDom := D
    extDom_open := hD
    extAdm_sub := h1
    extMap_smooth := fun σ hσ => (st.extMap_smooth σ hσ).mono (h2 σ hσ)
    extMap_strict_short := fun σ hσ => by
      obtain ⟨c,a1,a2,a3⟩ := st.extMap_strict_short σ hσ
      exact ⟨c,a1,a2,fun x hx y hy => a3 x (h2 σ hσ hx) y (h2 σ hσ hy)⟩
    extMap_imm := fun σ hσ x hx => st.extMap_imm σ hσ x (h2 σ hσ hx)
    extMap_compat := fun σ θ hσ hθ x hx hx' hd hd' =>
      st.extMap_compat σ θ hσ hθ x hx hx' (h2 σ hσ hd) (h2 θ hθ hd')
    extAdm_eq := fun σ hσ => by
      ext y
      constructor
      · intro hy
        have h3 := hy
        rw [st.extAdm_eq σ hσ] at h3
        exact ⟨h1 σ hσ hy,h3.2⟩
      · rintro ⟨hy,h3⟩
        rw [st.extAdm_eq σ hσ]
        exact ⟨h2 σ hσ hy,h3⟩
    barycenter_strict_adm := fun σ hσ =>
      ⟨h1 σ hσ (st.barycenter_admissible σ hσ).2,(st.barycenter_strict_adm σ hσ).2⟩
    diff_contact_cond := fun σ hσ y hy hr => st.diff_contact_cond σ hσ y hy (h2 σ hσ hr)
    diff_fan_injective := fun σ θ hσ hθ x hx hx' ha ha' hr hr' =>
      st.diff_fan_injective σ θ hσ hθ x hx hx' ha ha' (h2 σ hσ hr) (h2 θ hθ hr')
    diff_fan_bound := fun σ θ hσ hθ x hx hx' ha ha' hr hr' =>
      st.diff_fan_bound σ θ hσ hθ x hx hx' ha ha' (h2 σ hσ hr) (h2 θ hθ hr') }

end PL

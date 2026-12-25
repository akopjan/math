module

public import JoinSystem

@[expose] public section

/-! A system of joins with the differential conditions of a skeleton state is a skeleton
state. The set of processed faces and the list of marks are those of the system. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- A sum with support in a subtype. -/
theorem sum_sub_type {κ G : Type*} [Fintype κ] [AddCommMonoid G] (Q : κ → Prop) [Fintype {i // Q i}]
    (f : κ → G) (hf : ∀ i, ¬Q i → f i = 0) : ∑ i, f i = ∑ i : {i // Q i}, f i.val := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter Q) (by simp) f]
  exact (Finset.sum_filter_of_ne fun i _ h => by_contra fun hq => h (hf i hq)).symm

namespace JoinSystem
variable {M : ℕ}

/-- The marks of a system. -/
def mark (A : JoinSystem X N (Fin M)) (i : Fin M) : SkeletonMark X N :=
  ⟨A.p i,by
    obtain ⟨ω,hω,h⟩ := A.p_mem i
    exact X.K.convexHull_subset_space (A.S_sub ω hω) h,A.g (A.p i)⟩

open scoped Classical in
/-- What a system of joins needs in addition to be a skeleton state. -/
structure StateData (A : JoinSystem X N (Fin M)) (O : X.K.faces → Set (PL.𝔼 n)) (mx : ℕ) (η : ℝ)
    (H : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ)) : Prop where
  S_down : ∀ σ ∈ A.S, ∀ ω, ω ⊆ σ → ω ∈ X.K.faces → ω ∈ A.S
  isom : ∀ σ : X.K.faces, σ.val ∈ A.S → ∀ s : H → Bool,
      let C := {x ∈ simplex σ.val | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
      C.Nonempty → ∃ B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry B ∧ ∀ x ∈ C, A.g x = B (X.chart σ x)
  dom_open : ∀ σ : X.K.faces, σ.val ∉ A.S → IsOpen (O σ)
  E_sub : ∀ σ : X.K.faces, σ.val ∉ A.S → A.E σ ⊆ O σ
  E_of : ∀ σ : X.K.faces, σ.val ∉ A.S → ∀ y ∈ O σ, y ∈ X.chart σ '' simplex σ.val →
    (∀ i, A.p i ∈ simplex σ.val → ‖A.V σ y-A.g (A.p i)‖ ≤ ‖y-X.chart σ (A.p i)‖) → y ∈ A.E σ
  smooth : ∀ σ : X.K.faces, σ.val ∉ A.S → ContDiffOn ℝ 2 (A.V σ) (O σ)
  dom_short : ∀ σ : X.K.faces, σ.val ∉ A.S → ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ x ∈ O σ, ∀ y ∈ O σ, dist (A.V σ x) (A.V σ y) ≤ c*dist x y
  imm : ∀ σ : X.K.faces, σ.val ∉ A.S → ∀ x ∈ O σ, Function.Injective (fderiv ℝ (A.V σ) x)
  dom_compat : ∀ σ θ : X.K.faces, σ.val ∉ A.S → θ.val ∉ A.S → ∀ x, x ∈ simplex σ.val →
    x ∈ simplex θ.val → X.chart σ x ∈ O σ → X.chart θ x ∈ O θ →
      A.V σ (X.chart σ x) = A.V θ (X.chart θ x)
  card : ∀ σ : X.K.faces, σ.val ∉ A.S → ∀ y ∈ A.E σ,
    (Finset.univ.filter fun i : Fin M => (A.mark i).p ∈ simplex σ.val ∧
      contactDefect X σ (A.V σ) (A.mark i) y = 0).card ≤ mx
  trace' : ∀ σ ρ : X.K.faces, σ.val ∉ A.S → ρ.val ∉ A.S → ρ.val ⊆ σ.val → ∀ x ∈ simplex ρ.val,
    X.chart ρ x ∈ A.E ρ → X.chart σ x ∈ A.E σ
  min_face : ∀ σ ρ : X.K.faces, σ.val ∉ A.S → ρ.val ∉ A.S → ρ.val ⊆ σ.val → ∀ x ∈ simplex ρ.val,
    X.chart σ x ∈ A.E σ → ∀ i, A.p i ∈ simplex σ.val → A.p i ∉ simplex ρ.val →
      ‖A.V σ (X.chart σ x)-A.g (A.p i)‖ < ‖X.chart σ x-X.chart σ (A.p i)‖
  processed : ∀ σ : X.K.faces, σ.val ∉ A.S → ∀ y ∈ A.E σ,
    (∃ i, A.p i ∈ simplex σ.val ∧ ‖A.V σ y-A.g (A.p i)‖ = ‖y-X.chart σ (A.p i)‖) →
    ∃ ω ∈ A.S, ω ⊂ σ.val ∧
      (∀ i, A.p i ∈ simplex σ.val → ‖A.V σ y-A.g (A.p i)‖ = ‖y-X.chart σ (A.p i)‖ → A.p i ∈ simplex ω) ∧
      ∀ i j, A.p i ∈ simplex σ.val → ‖A.V σ y-A.g (A.p i)‖ = ‖y-X.chart σ (A.p i)‖ →
        A.p j ∈ simplex σ.val → ‖A.V σ y-A.g (A.p j)‖ = ‖y-X.chart σ (A.p j)‖ →
        ‖A.g (A.p i)-A.g (A.p j)‖ = ‖X.chart σ (A.p i)-X.chart σ (A.p j)‖
  bary_dom : ∀ σ : X.K.faces, σ.val ∉ A.S → X.chart σ (faceBarycenter σ.val) ∈ O σ
  bary : ∀ σ : X.K.faces, σ.val ∉ A.S → ∀ i, A.p i ∈ simplex σ.val →
    ‖A.V σ (X.chart σ (faceBarycenter σ.val))-A.g (A.p i)‖ <
      ‖X.chart σ (faceBarycenter σ.val)-X.chart σ (A.p i)‖
  η_pos : 0 < η
  contact : ∀ σ : X.K.faces, σ.val ∉ A.S → ∀ y ∈ A.E σ, ∀ I : Finset (Fin M), I.Nonempty →
    (∀ i ∈ I, (A.mark i).p ∈ simplex σ.val ∧ contactDefect X σ (A.V σ) (A.mark i) y = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
      LinearMap.range L.toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (A.mark i).p-y} →
      (∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (A.mark i).p-y → W u = (A.mark i).q-A.V σ y) →
      DiffContactCond η (fderiv ℝ (A.V σ) y) L W
  fan_inj : ∀ σ θ : X.K.faces, σ.val ∉ A.S → θ.val ∉ A.S →
    ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
    X.chart σ x ∈ A.E σ → X.chart θ x ∈ A.E θ →
    ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      fderiv ℝ (A.V σ) (X.chart σ x) ((X.chart σ).linear u) =
        fderiv ℝ (A.V θ) (X.chart θ x) ((X.chart θ).linear v) → u = v
  fan_bound : ∀ σ θ : X.K.faces, σ.val ∉ A.S → θ.val ∉ A.S →
    ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
    X.chart σ x ∈ A.E σ → X.chart θ x ∈ A.E θ →
    ∀ (I : Finset (Fin M)), I.Nonempty →
    (∀ i ∈ I, (A.mark i).p ∈ simplex σ.val ∧ (A.mark i).p ∈ simplex θ.val ∧
      contactDefect X σ (A.V σ) (A.mark i) (X.chart σ x) = 0 ∧
      contactDefect X θ (A.V θ) (A.mark i) (X.chart θ x) = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m),
      LinearMap.range L = Submodule.span ℝ {v | ∃ i ∈ I, v = (A.mark i).p - x} →
      (∀ z, ‖(X.chart σ).linear (L z)‖ = ‖z‖) →
      (∀ z, ‖(X.chart θ).linear (L z)‖ = ‖z‖) →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      (∀ z, inner ℝ ((X.chart σ).linear (L z)) ((X.chart σ).linear u) = 0) →
      (∀ z, inner ℝ ((X.chart θ).linear (L z)) ((X.chart θ).linear v) = 0) →
      let D := fun z : PL.𝔼 r => fderiv ℝ (A.V σ) (X.chart σ x) ((X.chart σ).linear (L z))
      let w := fderiv ℝ (A.V σ) (X.chart σ x) ((X.chart σ).linear u) -
        fderiv ℝ (A.V θ) (X.chart θ x) ((X.chart θ).linear v)
      ∀ z s, |inner ℝ (D z) w| ≤ Real.sqrt (‖z‖ ^ 2 - ‖D z‖ ^ 2) * (η * ‖w - D s‖)

variable {A : JoinSystem X N (Fin M)} {O : X.K.faces → Set (PL.𝔼 n)} {mx : ℕ} {η : ℝ}
  {H : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ)}

theorem defect_nonpos {σ : X.K.faces} {i : Fin M} {y : PL.𝔼 n} :
    contactDefect X σ (A.V σ) (A.mark i) y ≤ 0 ↔ ‖A.V σ y-A.g (A.p i)‖ ≤ ‖y-X.chart σ (A.p i)‖ :=
  contactDefect_nonpos_iff

theorem defect_zero {σ : X.K.faces} {i : Fin M} {y : PL.𝔼 n} :
    contactDefect X σ (A.V σ) (A.mark i) y = 0 ↔ ‖A.V σ y-A.g (A.p i)‖ = ‖y-X.chart σ (A.p i)‖ :=
  contactDefect_zero_iff

theorem defect_neg {σ : X.K.faces} {i : Fin M} {y : PL.𝔼 n} :
    contactDefect X σ (A.V σ) (A.mark i) y < 0 ↔ ‖A.V σ y-A.g (A.p i)‖ < ‖y-X.chart σ (A.p i)‖ :=
  contactDefect_neg_iff

/-- A point with admissible chart lies off the processed faces. -/
theorem off {σ : X.K.faces} (hσ : σ.val ∉ A.S) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (h : X.chart σ x ∈ A.E σ) : ∀ ω ∈ A.S, x ∉ simplex ω := by
  obtain ⟨x',hx',he,h'⟩ := A.image σ hσ _ h
  rw [← X.faithful σ hx' hx he]; exact h'

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- The new state. -/
theorem StateData.commit (D : A.StateData O mx η H) (P : C(X,PL.𝔼 N))
    (hPs : ∀ σ : X.K.faces, ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
      dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val))
    (hPS : ∀ x : X, (∃ ω ∈ A.S, x.val ∈ simplex ω) → P x = A.g x.val)
    (hPE : ∀ x : X, (∀ ω ∈ A.S, x.val ∉ simplex ω) → A.RepAt (P x) x)
    (hPJ : ∀ σ : X.K.faces, σ.val ∉ A.S → ∀ x : X, x.val ∈ simplex σ.val →
      (∀ ω ∈ A.S, x.val ∉ simplex ω) →
      ∃ J : A.Jn σ, J.point = X.chart σ x.val ∧ J.y ∈ A.E σ ∧ 0 < J.weight none ∧ J.image = P x)
    (hloc : IsLocallyInjective P) :
    ∃ st' : SkeletonState X N, st'.S = A.S ∧ st'.P = P ∧ st'.maxActiveMarks = mx ∧ st'.η₀ = η := by
  let E : X.K.faces → Set (PL.𝔼 n) := fun σ => if σ.val ∈ A.S then ∅ else A.E σ
  have hE (σ : X.K.faces) (h : σ.val ∉ A.S) : E σ = A.E σ := if_neg h
  have hE' (σ : X.K.faces) (h : σ.val ∈ A.S) : E σ = ∅ := if_pos h
  have hsumM (σ : X.K.faces) (w : Fin M → ℝ) (hw : ∀ i, A.p i ∉ simplex σ.val → w i = 0) (G : Type)
      [AddCommGroup G] [Module ℝ G] (g : Fin M → G) :
      ∑ i, w i • g i = ∑ i : A.Fm σ, w i.val • g i.val :=
    sum_sub_type (fun i => A.p i ∈ simplex σ.val) _ fun i hi => by rw [hw i hi,zero_smul]
  let st' : SkeletonState X N none :=
    { S := A.S
      S_sub := A.S_sub
      S_down := D.S_down
      P := P
      P_short := hPs
      S_hyperplanes := H
      S_isom := fun θ hθ s => by
        intro C hC
        obtain ⟨B,hB,hBeq⟩ := D.isom θ hθ s hC
        exact ⟨B,hB,fun x hx => (hPS x ⟨θ.val,hθ,hx.1⟩).trans (hBeq x.val hx)⟩
      numMarks := M
      marks := A.mark
      marks_in_S := A.p_mem
      marks_eq_P := fun i => (hPS ⟨A.p i,(A.mark i).mem_space⟩ (A.p_mem i)).symm
      maxActiveMarks := mx
      extDom := O
      extMap := A.V
      extAdm := E
      extDom_open := D.dom_open
      extAdm_compact := fun θ hθ => by rw [hE θ hθ]; exact A.compact θ hθ
      extAdm_sub := fun θ hθ => by rw [hE θ hθ]; exact D.E_sub θ hθ
      extMap_smooth := D.smooth
      extMap_strict_short := D.dom_short
      extMap_imm := D.imm
      extMap_compat := D.dom_compat
      P_eq_extMap := fun σ hσ x hx hy => by
        rw [hE σ hσ] at hy
        have hadm : ∀ i : A.Fm σ, ‖A.V σ (X.chart σ x.val)-A.g (A.p i.val)‖ ≤
            ‖X.chart σ x.val-X.chart σ (A.p i.val)‖ := fun i => A.adm σ hσ _ hy i.val i.property
        exact rep_unique (hPE x (off hσ hx hy))
          ⟨σ,hσ,hx,MarkedJoin.single _ _ (A.V σ) (X.chart σ x.val) hadm,hy,one_pos,
            MarkedJoin.single_point _ _,MarkedJoin.single_image _ _⟩
      extAdm_eq := fun σ hσ => by
        rw [hE σ hσ]
        ext y; constructor
        · intro hy
          obtain ⟨x,hx,he,_⟩ := A.image σ hσ y hy
          exact ⟨D.E_sub σ hσ hy,⟨x,hx,he⟩,fun i hi => defect_nonpos.mpr (A.adm σ hσ y hy i hi)⟩
        · intro hy
          exact D.E_of σ hσ y hy.1 hy.2.1 fun i hi => defect_nonpos.mp (hy.2.2 i hi)
      extAdm_disjoint_S := fun σ hσ x hx hy => by
        rw [hE σ hσ] at hy; exact off hσ hx hy
      activeMarks_card_le := fun σ hσ y hy => by
        rw [hE σ hσ] at hy; exact D.card σ hσ y hy
      adm_face_trace := fun σ ρ hσ hsub x hx => by
        rw [hE σ hσ]
        by_cases hρ : ρ.val ∈ A.S
        · rw [hE' ρ hρ]
          exact ⟨fun hy => (off hσ (simplex_mono hsub hx) hy _ hρ hx).elim,fun h => h.elim⟩
        · rw [hE ρ hρ]
          exact ⟨A.trace σ ρ hσ hρ hsub x hx,D.trace' σ ρ hσ hρ hsub x hx⟩
      active_in_min_face := fun σ ρ hσ hsub x hx hy i hi hni => by
        rw [hE σ hσ] at hy
        by_cases hρ : ρ.val ∈ A.S
        · exact (off hσ (simplex_mono hsub hx) hy _ hρ hx).elim
        · exact defect_neg.mpr (D.min_face σ ρ hσ hρ hsub x hx hy i hi hni)
      active_in_processed_face := fun σ hσ y hy => by
        rw [hE σ hσ] at hy
        intro act hne
        obtain ⟨i,hi⟩ := hne
        have hact (i) (hi : i ∈ act) : A.p i ∈ simplex σ.val ∧
            ‖A.V σ y-A.g (A.p i)‖ = ‖y-X.chart σ (A.p i)‖ := by
          have h := (Finset.mem_filter.mp hi).2
          exact ⟨h.1,defect_zero.mp h.2⟩
        obtain ⟨ω,h1,h2,h3,h4⟩ := D.processed σ hσ y hy ⟨i,hact i hi⟩
        refine ⟨ω,h1,h2,fun i hi => h3 i (hact i hi).1 (hact i hi).2,fun i hi j hj => ?_⟩
        rw [dist_eq_norm,dist_eq_norm]
        exact h4 i j (hact i hi).1 (hact i hi).2 (hact j hj).1 (hact j hj).2
      barycenter_strict_adm := fun σ hσ => by
        rw [hE σ hσ]
        refine ⟨D.bary_dom σ hσ,fun i hi => defect_neg.mpr (D.bary σ hσ i hi),?_⟩
        intro y hy ρ w hρ hw hwa ht hwp he
        have hwa' (i) (hi : 0 < w i) : A.p i ∈ simplex σ.val ∧
            ‖A.V σ y-A.g (A.p i)‖ = ‖y-X.chart σ (A.p i)‖ := ⟨(hwa i hi).1,defect_zero.mp (hwa i hi).2⟩
        obtain ⟨c,hc0,hc1,hcs⟩ := D.dom_short σ hσ
        have hwz (i) (hi : A.p i ∉ simplex σ.val) : w i = 0 := by
          by_contra hn
          exact hi (hwa' i (lt_of_le_of_ne (hw i) (Ne.symm hn))).1
        have hsum1 : ∑ i, w i = ∑ i : A.Fm σ,w i.val := by
          simpa using hsumM σ w hwz ℝ (fun _ => (1:ℝ))
        let J : A.Jn σ :=
          { y := y
            weight := fun i => i.elim ρ (fun i => w i.val)
            nonneg := fun i => by cases i with
              | none => exact hρ.le
              | some i => exact hw _
            total := by rw [Fintype.sum_option]; change ρ+∑ i : A.Fm σ,w i.val = 1; rw [← hsum1]; exact ht
            admissible := fun i => A.adm σ hσ y hy i.val i.property
            contact := fun i hi => (hwa' i.val hi).2
            rigid := fun i j hi hj => by
              obtain ⟨ω,_,_,_,h4⟩ := D.processed σ hσ y hy ⟨i.val,hwa' i.val hi⟩
              exact (h4 i.val j.val (hwa' _ hi).1 (hwa' _ hi).2 (hwa' _ hj).1 (hwa' _ hj).2).symm }
        let K : A.Jn σ := MarkedJoin.single _ _ _ (X.chart σ (faceBarycenter σ.val))
            fun i => (D.bary σ hσ i.val i.property).le
        have hJK : J.point = K.point := by
          have h2 : J.point = ρ • y+∑ i, w i • X.chart σ (A.p i) := by
            rw [hsumM σ w hwz]
            simp [J,MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]
          rw [h2,MarkedJoin.single_point]; exact he.symm
        have hyb : y = X.chart σ (faceBarycenter σ.val) :=
          J.exterior_unique K (marks_short' hσ) c hc0 hc1
          (by have h := hcs y (D.E_sub σ hσ hy) _ (D.bary_dom σ hσ)
              rw [dist_eq_norm,dist_eq_norm] at h; exact h) hρ one_pos hJK
        obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwp.ne'
        have h3 := hwa' i (lt_of_le_of_ne (hw i) (Ne.symm hi))
        have h4 := D.bary σ hσ i h3.1
        rw [← hyb,h3.2] at h4
        exact lt_irrefl _ h4
      P_join_repr := fun σ hσ x hx hn => by
        rw [hE σ hσ]
        obtain ⟨J,hJp,hJy,hJw,hJi⟩ := hPJ σ hσ x hx hn
        let w : Fin M → ℝ := fun i =>
          if h : A.p i ∈ simplex σ.val then J.weight (some ⟨i,h⟩) else 0
        have hwf (i : A.Fm σ) : w i.val = J.weight (some i) := dif_pos i.property
        have hwz (i) (hi : A.p i ∉ simplex σ.val) : w i = 0 := dif_neg hi
        have hsum (G : Type) [AddCommGroup G] [Module ℝ G] (g : Fin M → G) :
            ∑ i, w i • g i = ∑ i : A.Fm σ, J.weight (some i) • g i.val := by
          rw [hsumM σ w hwz]
          exact Finset.sum_congr rfl fun i _ => by rw [hwf]
        have hsum1 : ∑ i, w i = ∑ i : A.Fm σ,J.weight (some i) := by
          simpa using hsum ℝ (fun _ => (1:ℝ))
        refine ⟨J.y,J.weight none,w,hJy,hJw,fun i => ?_,fun i hi => ?_,?_,?_,?_⟩
        · by_cases hi : A.p i ∈ simplex σ.val
          · rw [show w i = _ from hwf ⟨i,hi⟩]; exact J.nonneg _
          · rw [hwz i hi]
        · have hm : A.p i ∈ simplex σ.val := by
            by_contra hh; rw [hwz i hh] at hi; exact lt_irrefl _ hi
          rw [show w i = _ from hwf ⟨i,hm⟩] at hi
          exact ⟨hm,defect_zero.mpr (J.contact ⟨i,hm⟩ hi)⟩
        · have := J.total
          rw [Fintype.sum_option] at this
          rw [hsum1]; exact this
        · rw [hsum,← hJp]
          simp only [MarkedJoin.point,barycenter,Fintype.sum_option]; rfl
        · rw [hsum,← hJi]
          simp only [MarkedJoin.image,barycenter,Fintype.sum_option]; rfl
      η₀ := η
      η₀_pos := D.η_pos
      diff_contact_cond := fun σ hσ y hy _ => by rw [hE σ hσ] at hy; exact D.contact σ hσ y hy
      diff_fan_injective := fun σ θ hσ hθ x hx hx' hy hy' _ _ => by
        rw [hE σ hσ] at hy; rw [hE θ hθ] at hy'
        exact D.fan_inj σ θ hσ hθ x hx hx' hy hy'
      diff_fan_bound := fun σ θ hσ hθ x hx hx' hy hy' _ _ => by
        rw [hE σ hσ] at hy; rw [hE θ hθ] at hy'
        exact D.fan_bound σ θ hσ hθ x hx hx' hy hy'
      P_locInj := hloc }
  exact ⟨st',rfl,rfl,rfl,rfl⟩

end JoinSystem
end PL

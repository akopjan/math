module

public import ConePole
public import VertexConical

@[expose] public section

/-! The profile of the conical form. The transverse linear map is moved first
to a small cone with a definite height over the pole, then to the cone
`λ r (e + τ' v)`, where `v` is the pole coordinate. The profile is cut off, so
that it is smooth with compact support, and it satisfies all the conditions
`ConeFam`. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### The two-stage path -/

/-- First stage. -/
def cutA (u : ℝ) : ℝ := Real.smoothTransition (2*u)

/-- Second stage. -/
def cutB (u : ℝ) : ℝ := Real.smoothTransition (2*u-1)

theorem cutA_mem (u : ℝ) : cutA u ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem cutB_mem (u : ℝ) : cutB u ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem cut_cases (u : ℝ) : cutB u = 0 ∨ cutA u = 1 := by
  rcases le_total u (1/2) with h | h
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact Or.inr (Real.smoothTransition.one_of_one_le (by linarith))

theorem cutA_zero : cutA 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)

theorem cutA_one : cutA 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem cutB_one : cutB 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem cutA_smooth : ContDiff ℝ ∞ₛ cutA :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem cutB_smooth : ContDiff ℝ ∞ₛ cutB :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

section Path
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The two-stage path; `p` is the angular coordinate. -/
def conePath (e : F) (ν τ lam u r : ℝ) (w p : F) : F :=
  (1-cutA u) • w+cutA u • ((1-cutB u) • midCone e ν τ w+(cutB u*(lam*r)) • (e+τ • p))

theorem conePath_zero (e : F) (ν τ lam u : ℝ) (p : F) : conePath e ν τ lam u 0 0 p = 0 := by
  unfold conePath; rw [midCone_zero]; simp

theorem conePath_one (e : F) (ν τ lam r : ℝ) (w p : F) :
    conePath e ν τ lam 1 r w p = (lam*r) • (e+τ • p) := by
  unfold conePath; rw [cutA_one,cutB_one]; module

theorem path_lower {e : F} (he : ‖e‖ = 1) {ν τ lam κ K : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hlam : 0 < lam) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hK : 0 < K) :
    ∃ c > 0, ∀ (r r' : ℝ) (w w' : F), κ*‖w‖ ≤ poleHeight e w → κ*‖w'‖ ≤ poleHeight e w' →
      ‖w‖ ≤ r → ‖w'‖ ≤ r' → (w = 0 → r = 0) → (w' = 0 → r' = 0) →
      (∀ a a' : ℝ, 0 < a → 0 < a' → |a*r-a'*r'| ≤ K*‖a • w-a' • w'‖) →
      ∀ u, c*‖w-w'‖ ≤ ‖conePath e ν τ lam u r w (poleCoord e w)-
        conePath e ν τ lam u r' w' (poleCoord e w')‖ := by
  obtain ⟨c₁,hc₁,h1⟩ := mid_path_lower he ν τ κ hν hν1 hτ hτ1 hκ hκ1
  obtain ⟨c₂,hc₂,h2⟩ := second_path_lower he ν τ lam κ K hν hτ hlam hκ hK
  have hm : 0 < min (ν*κ) lam := lt_min (mul_pos hν hκ) hlam
  refine ⟨min c₁ (min c₂ (min (ν*κ) lam)),lt_min hc₁ (lt_min hc₂ hm),
    fun r r' w w' p p' l l' z z' hr u => ?_⟩
  have hA := cutA_mem u
  have hB := cutB_mem u
  rcases cut_cases u with h | h
  · have e1 (r : ℝ) (w p : F) : conePath e ν τ lam u r w p =
        (1-cutA u) • w+(1-(1-cutA u)) • midCone e ν τ w := by
      unfold conePath; rw [h]; module
    rw [e1,e1]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (h1 w w' p p' _ ⟨by linarith [hA.2],by linarith [hA.1]⟩)
  · have e1 (r : ℝ) (w : F) : conePath e ν τ lam u r w (poleCoord e w) =
        (1-cutB u) • midCone e ν τ w+(1-(1-cutB u)) • endCone e lam τ r w := by
      unfold conePath endCone; rw [h]; module
    have hs : 1-cutB u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hB.2],by linarith [hB.1]⟩
    have hle : min c₁ (min c₂ (min (ν*κ) lam)) ≤ min (ν*κ) lam :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hz (r : ℝ) (w : F) (hw : w = 0) (hr : r = 0) (p : F) : conePath e ν τ lam u r w p = 0 := by
      rw [hw,hr]; exact conePath_zero e ν τ lam u p
    by_cases hw : w = 0
    · by_cases hw' : w' = 0
      · rw [hw,hw',sub_self,norm_zero,mul_zero]; exact norm_nonneg _
      · rw [hz r w hw (z hw),zero_sub,norm_neg,e1,hw,zero_sub,norm_neg]
        exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
          (second_path_lower_zero he ν τ lam κ hν hlam hκ r' w' p' l' _ hs)
    · by_cases hw' : w' = 0
      · rw [hz r' w' hw' (z' hw'),sub_zero,e1,hw',sub_zero]
        exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
          (second_path_lower_zero he ν τ lam κ hν hlam hκ r w p l _ hs)
      · rw [e1,e1]
        exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          (norm_nonneg _)).trans (h2 r r' w w' hw hw' p p' l l' hr _ hs)

theorem convex_norm_le {x y : F} {a M : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖(1-a) • x+a • y‖ ≤ M := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.1,Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
  have h1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha.2)
  have h2 := mul_le_mul_of_nonneg_left hy ha.1
  linarith

theorem path_short {e : F} (he : ‖e‖ = 1) {ν τ lam : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (h3 : ν*(2+τ) ≤ 1) {M r r' : ℝ} {w w' p p' : F} (hw : ‖w-w'‖ ≤ M)
    (hp : ‖(lam*r) • (e+τ • p)-(lam*r') • (e+τ • p')‖ ≤ M) (u : ℝ) :
    ‖conePath e ν τ lam u r w p-conePath e ν τ lam u r' w' p'‖ ≤ M := by
  have e1 : conePath e ν τ lam u r w p-conePath e ν τ lam u r' w' p' =
      (1-cutA u) • (w-w')+cutA u • ((1-cutB u) • (midCone e ν τ w-midCone e ν τ w')+
        cutB u • ((lam*r) • (e+τ • p)-(lam*r') • (e+τ • p'))) := by
    unfold conePath; module
  rw [e1]
  refine convex_norm_le (cutA_mem u) hw (convex_norm_le (cutB_mem u) ?_ hp)
  exact (midCone_lip he ν τ hν hτ w w').trans
    ((mul_le_of_le_one_left (norm_nonneg _) h3).trans hw)

/-- Pole coordinate cut off at small heights. -/
def cutPole (ρ : F → ℝ) (ψ : ℝ → ℝ) (e w : F) : F := ψ (ρ w+⟪e,w⟫) • perpPart e w

/-- The profile, as a function of the transverse value. -/
def coneG (ρ : F → ℝ) (ψ : ℝ → ℝ) (ν τ lam u : ℝ) (e : F) (R : F →L[ℝ] F) (w : F) : F :=
  cutA u • (((1-cutB u) • ν • ((ρ w+⟪e,w⟫) • e+τ • perpPart e w)+
    (cutB u*lam) • (e+τ • R (cutPole ρ ψ e w)))-w)

theorem coneG_path {ρ : F → ℝ} {ψ : ℝ → ℝ} {ν τ lam u : ℝ} {e : F} {R : F →L[ℝ] F} {v : F}
    (hρ : ρ v = ‖v‖) {r : ℝ} (hr : 0 ≤ r) :
    r • v+r • coneG ρ ψ ν τ lam u e R v =
      conePath e ν τ lam u r (r • v) (R (cutPole ρ ψ e v)) := by
  have h1 : poleHeight e (r • v) = r*(ρ v+⟪e,v⟫) := by
    unfold poleHeight
    rw [norm_smul,inner_smul_right,Real.norm_of_nonneg hr,hρ]; ring
  unfold coneG conePath midCone
  rw [h1,map_smul]
  module

theorem cutPole_eq {ρ : F → ℝ} {ψ : ℝ → ℝ} {e v : F} (hρ : ρ v = ‖v‖)
    (hψ : ψ (poleHeight e v) = (poleHeight e v)⁻¹) : cutPole ρ ψ e v = poleCoord e v := by
  unfold cutPole poleCoord
  rw [hρ,← hψ]; rfl

theorem cutPole_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ρ : F → ℝ} {ψ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ₛ ρ) (hψ : ContDiff ℝ ∞ₛ ψ) {U : Set P} {e w : P → F}
    (he : ContDiffOn ℝ ∞ₛ e U) (hw : ContDiffOn ℝ ∞ₛ w U) :
    ContDiffOn ℝ ∞ₛ (fun x => cutPole ρ ψ (e x) (w x)) U := by
  have i : ContDiffOn ℝ ∞ₛ (fun x => ⟪e x,w x⟫) U := he.inner ℝ hw
  have q : ContDiffOn ℝ ∞ₛ (fun x => perpPart (e x) (w x)) U := hw.sub (i.smul he)
  have h : ContDiffOn ℝ ∞ₛ (fun x => ρ (w x)+⟪e x,w x⟫) U := (hρ.comp_contDiffOn hw).add i
  exact (hψ.comp_contDiffOn h).smul q

theorem coneG_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ρ : F → ℝ} {ψ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ₛ ρ) (hψ : ContDiff ℝ ∞ₛ ψ) {ν τ lam : ℝ} {U : Set P} {u : P → ℝ} {e w : P → F}
    {R : P → F →L[ℝ] F} (hu : ContDiffOn ℝ ∞ₛ u U) (he : ContDiffOn ℝ ∞ₛ e U)
    (hR : ContDiffOn ℝ ∞ₛ R U) (hw : ContDiffOn ℝ ∞ₛ w U) :
    ContDiffOn ℝ ∞ₛ (fun x => coneG ρ ψ ν τ lam (u x) (e x) (R x) (w x)) U := by
  have i : ContDiffOn ℝ ∞ₛ (fun x => ⟪e x,w x⟫) U := he.inner ℝ hw
  have q : ContDiffOn ℝ ∞ₛ (fun x => perpPart (e x) (w x)) U := hw.sub (i.smul he)
  have h : ContDiffOn ℝ ∞ₛ (fun x => ρ (w x)+⟪e x,w x⟫) U := (hρ.comp_contDiffOn hw).add i
  have c := cutPole_smooth hρ hψ he hw
  have cA : ContDiffOn ℝ ∞ₛ (fun x => cutA (u x)) U := cutA_smooth.comp_contDiffOn hu
  have cB : ContDiffOn ℝ ∞ₛ (fun x => cutB (u x)) U := cutB_smooth.comp_contDiffOn hu
  have m1 : ContDiffOn ℝ ∞ₛ (fun x => (1-cutB (u x)) •
      ν • ((ρ (w x)+⟪e x,w x⟫) • e x+τ • perpPart (e x) (w x))) U :=
    (contDiffOn_const.sub cB).smul (((h.smul he).add (q.const_smul τ)).const_smul ν)
  have m2 : ContDiffOn ℝ ∞ₛ (fun x => (cutB (u x)*lam) •
      (e x+τ • R x (cutPole ρ ψ (e x) (w x)))) U :=
    (cB.mul contDiffOn_const).smul (he.add ((hR.clm_apply c).const_smul τ))
  exact cA.smul ((m1.add m2).sub hw)

end Path

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

namespace SkeletonState

/-- Rotations of the normal space, equal to the projection at radius zero. -/
structure ConeRot (st : SkeletonState X N) (τ : X.K.faces) (e : PL.𝔼 n → PL.𝔼 N)
    (O : Set (PL.𝔼 n)) (R₀ : ℝ) (Rf : PL.𝔼 n × ℝ → PL.𝔼 N →L[ℝ] PL.𝔼 N) : Prop where
  pos : 0 < R₀
  smooth : ContDiffOn ℝ ∞ₛ Rf (O ×ˢ Ioo (-R₀) R₀)
  norm : ∀ s ∈ O, ‖Rf (s,0)‖ ≤ 1
  fix : ∀ s ∈ O, ∀ p, (∀ w ∈ X.axSub τ τ, ⟪p,fderiv ℝ (st.extMap τ) s w⟫ = 0) →
    ⟪p,e s⟫ = 0 → Rf (s,0) p = p
  perp : ∀ s ∈ O, ∀ p, ∀ w ∈ X.axSub τ τ, ⟪Rf (s,0) p,fderiv ℝ (st.extMap τ) s w⟫ = 0

/-- The pole field with its bounds. -/
structure ConePole (st : SkeletonState X N) (τ : X.K.faces) (T : PL.𝔼 n → X.Fam N)
    (e : PL.𝔼 n → PL.𝔼 N) (O : Set (PL.𝔼 n)) (c κ : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ₛ e O
  unit : ∀ s ∈ O, ‖e s‖ = 1
  perp : ∀ s ∈ O, ∀ w ∈ X.axSub τ τ, ⟪e s,fderiv ℝ (st.extMap τ) s w⟫ = 0
  c_pos : 0 < c
  κ_pos : 0 < κ
  κ_le : κ ≤ 1
  low : ∀ s ∈ O, FanLow τ (T s) c
  pole : ∀ s ∈ O, ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ u ∈ X.sec τ σ,
    κ*‖T s σ (X.trv τ σ u)‖ ≤ poleHeight (e s) (T s σ (X.trv τ σ u))

variable {st : SkeletonState X N} {T : PL.𝔼 n → X.Fam N} {O : Set (PL.𝔼 n)} {e : PL.𝔼 n → PL.𝔼 N}
  {c κ R₀ : ℝ} {Rf : PL.𝔼 n × ℝ → PL.𝔼 N →L[ℝ] PL.𝔼 N}

/-- The profiles of the conical form. -/
def coneProf (T : PL.𝔼 n → X.Fam N) (e : PL.𝔼 n → PL.𝔼 N) (Rf : PL.𝔼 n × ℝ → PL.𝔼 N →L[ℝ] PL.𝔼 N)
    (ρ : PL.𝔼 N → ℝ) (ψ : ℝ → ℝ) (k' : ConePar n → ℝ) (k₃ : PL.𝔼 n → ℝ) (ν τ' lam : ℝ)
    (σ : X.K.faces) (x : ConePar n × PL.𝔼 n) : PL.𝔼 N :=
  (k' x.1*k₃ x.2) • coneG ρ ψ ν τ' lam x.1.1 (e x.1.2.1) (Rf x.1.2) (T x.1.2.1 σ x.2)

theorem perpLow_dir {T : X.Fam N} {cT : ℝ} (h : PerpLow τ T cT) (hσ : τ.val ⊆ σ.val) {z : PL.𝔼 n}
    (hz : X.perpLin τ σ z ≠ 0) : cT ≤ ‖T σ (dirOf (X.perpLin τ σ z))‖ := by
  have h1 := h σ hσ (‖X.perpLin τ σ z‖⁻¹ • z)
  rw [map_smul] at h1
  change cT*‖dirOf (X.perpLin τ σ z)‖ ≤ ‖T σ (dirOf (X.perpLin τ σ z))‖ at h1
  rwa [dirOf_norm hz,mul_one] at h1

theorem perpLow_zero {T : X.Fam N} {cT : ℝ} (hcT : 0 < cT) (h : PerpLow τ T cT) (hσ : τ.val ⊆ σ.val)
    {z : PL.𝔼 n} (hz : T σ (X.perpLin τ σ z) = 0) : ‖X.perpLin τ σ z‖ = 0 := by
  have h1 := h σ hσ z
  rw [hz,norm_zero] at h1
  exact le_antisymm (nonpos_of_mul_nonpos_right h1 hcT) (norm_nonneg _)

/-- The local lower bound from the comparison of two values of the path. -/
theorem near_aux {T : X.Fam N} {cT c₁ κ ν τ' lam : ℝ} {e : PL.𝔼 N} {F : PL.𝔼 n → PL.𝔼 N}
    (hcT : 0 < cT) (hL : PerpLow τ T cT) (hσ : τ.val ⊆ σ.val) (hc₁ : 0 < c₁)
    (hpath : ∀ (r r' : ℝ) (w w' : PL.𝔼 N), κ*‖w‖ ≤ poleHeight e w → κ*‖w'‖ ≤ poleHeight e w' →
      ‖w‖ ≤ r → ‖w'‖ ≤ r' → (w = 0 → r = 0) → (w' = 0 → r' = 0) →
      (∀ a a' : ℝ, 0 < a → 0 < a' → |a*r-a'*r'| ≤ 1/cT*‖a • w-a' • w'‖) →
      ∀ u, c₁*‖w-w'‖ ≤ ‖conePath e ν τ' lam u r w (poleCoord e w)-
        conePath e ν τ' lam u r' w' (poleCoord e w')‖)
    (hT : ∀ ζ, ‖T σ ζ‖ ≤ ‖ζ‖) {z y : PL.𝔼 n} {u : ℝ}
    (f1 : F (X.perpLin τ σ z) = conePath e ν τ' lam u ‖X.perpLin τ σ z‖ (T σ (X.perpLin τ σ z))
      (poleCoord e (T σ (X.perpLin τ σ z))))
    (f2 : F (X.perpLin τ σ y) = conePath e ν τ' lam u ‖X.perpLin τ σ y‖ (T σ (X.perpLin τ σ y))
      (poleCoord e (T σ (X.perpLin τ σ y))))
    (hz : κ*‖T σ (X.perpLin τ σ z)‖ ≤ poleHeight e (T σ (X.perpLin τ σ z)))
    (hy : κ*‖T σ (X.perpLin τ σ y)‖ ≤ poleHeight e (T σ (X.perpLin τ σ y))) :
    c₁*cT*‖X.perpLin τ σ z-X.perpLin τ σ y‖ ≤ ‖F (X.perpLin τ σ z)-F (X.perpLin τ σ y)‖ := by
  have h1 := hL σ hσ (z-y)
  rw [map_sub,map_sub] at h1
  have h2 := hpath ‖X.perpLin τ σ z‖ ‖X.perpLin τ σ y‖ (T σ (X.perpLin τ σ z)) (T σ (X.perpLin τ σ y))
    hz hy (hT _) (hT _) (perpLow_zero hcT hL hσ) (perpLow_zero hcT hL hσ) (fun b b' hb hb' => by
      have h1 := hL σ hσ (b • z-b' • y)
      rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul] at h1
      have h2 := abs_norm_sub_norm_le (b • X.perpLin τ σ z) (b' • X.perpLin τ σ y)
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hb.le,Real.norm_of_nonneg hb'.le] at h2
      refine h2.trans ?_
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ hcT,mul_comm]
      exact h1) u
  rw [f1,f2,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 hc₁.le).trans h2
set_option maxHeartbeats 3200000 in
/-- Existence of the conical profiles, with the explicit final form. -/
theorem ConeBase.exists_coneFam (B : st.ConeBase τ T O) (Q : st.ConePole τ T e O c κ)
    (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) (V : st.ConeRot τ e O R₀ Rf) {C : Set (PL.𝔼 n)}
    (hC : IsCompact C) (hCO : C ⊆ O) (hsmall : ∀ s σ, ‖T s σ‖ ≤ 1/2) {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam < 1) {a : ℝ} (ha : 0 < a) :
    ∃ τ' > 0, τ' ≤ a ∧ ∃ Ψ : X.K.faces → ConePar n × PL.𝔼 n → PL.𝔼 N, st.ConeFam τ T C Ψ ∧
      ∀ s ∈ C, s ∈ X.axPlane τ → ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ z,
        X.perpLin τ σ z ≠ 0 → ‖X.perpLin τ σ z‖ ≤ R₀/2 →
        κ/2*‖T s σ (X.perpLin τ σ z)‖ ≤ poleHeight (e s) (T s σ (X.perpLin τ σ z)) →
        T s σ (X.perpLin τ σ z)+coneVal (Ψ σ) (1,s,‖X.perpLin τ σ z‖) (X.perpLin τ σ z) =
          (lam*‖X.perpLin τ σ z‖) • (e s+τ' •
            Rf (s,‖X.perpLin τ σ z‖) (poleCoord (e s) (T s σ (X.perpLin τ σ z)))) := by
  classical
  have hκ := Q.κ_pos
  have hc := Q.c_pos
  have hR₀ := V.pos
  obtain ⟨cT,hcT,hlow⟩ := B.perp_low_compact R hτ hC hCO
  obtain ⟨ρ,hρ,hρ'⟩ := exists_smooth_norm (PL.𝔼 N) hcT
  obtain ⟨ψ,hψ,hψ'⟩ := exists_inv_cut (a := κ/2*cT) (by positivity)
  -- cutoffs
  have hU₁ : IsOpen ((univ : Set ℝ) ×ˢ (O ×ˢ Ioo (-R₀) R₀)) :=
    isOpen_univ.prod (B.open_.prod isOpen_Ioo)
  obtain ⟨k',a1,-,a3,a4,W,-,a6,a7⟩ := smooth_cutoff
    (isCompact_Icc.prod (hC.prod (isCompact_Icc (a := -(R₀/2)) (b := R₀/2)))) hU₁
    (prod_mono (subset_univ (Icc (0:ℝ) 1)) (prod_mono hCO fun r hr =>
      ⟨by linarith [hr.1],by linarith [hr.2]⟩))
  obtain ⟨k₃,b1,-,b3,-,W₃,-,b6,b7⟩ := smooth_cutoff (isCompact_closedBall (0 : PL.𝔼 n) 1)
    isOpen_univ (subset_univ _)
  obtain ⟨k₂,d1,-,d3,d4,W₂,-,d6,d7⟩ := smooth_cutoff hC B.open_ hCO
  have hk' (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (s) (hs : s ∈ C) (r : ℝ) (hr : |r| ≤ R₀/2) :
      k' (u,s,r) = 1 := a7 _ (a6 ⟨hu,hs,abs_le.mp hr⟩)
  have hk₃ (ω : PL.𝔼 n) (h : ‖ω‖ ≤ 1) : k₃ ω = 1 := b7 _ (b6 (mem_closedBall_zero_iff.mpr h))
  -- uniform bound for the angular part
  let Φ (σ : X.K.faces) (x : PL.𝔼 n × PL.𝔼 n) : PL.𝔼 N :=
    (k₂ x.1*k₃ x.2) • cutPole ρ ψ (e x.1) (T x.1 σ x.2)
  have hTs (σ : X.K.faces) : ContDiff ℝ ∞ₛ fun s => T s σ := contDiff_pi.mp B.smooth σ
  have hΦ (σ : X.K.faces) : ∃ M, Profile (Φ σ) M := by
    apply exists_profile
    · refine contDiff_cut (κ := fun x : PL.𝔼 n × PL.𝔼 n => k₂ x.1*k₃ x.2)
        (U := Prod.fst ⁻¹' O) ((d1.comp contDiff_fst).mul (b1.comp contDiff_snd))
        (B.open_.preimage continuous_fst) ?_ ?_
      · refine (closure_minimal ?_ ((isClosed_tsupport k₂).preimage continuous_fst)).trans
          (preimage_mono d4)
        intro x hx
        exact subset_tsupport _ (left_ne_zero_of_mul hx)
      · exact cutPole_smooth hρ hψ (Q.smooth.comp contDiff_fst.contDiffOn fun x hx => hx)
          (((hTs σ).comp contDiff_fst).clm_apply contDiff_snd).contDiffOn
    · refine HasCompactSupport.intro (d3.prod b3) fun x hx => ?_
      have h0 : k₂ x.1*k₃ x.2 = 0 := by
        by_contra h
        exact hx ⟨subset_tsupport _ (left_ne_zero_of_mul h),subset_tsupport _ (right_ne_zero_of_mul h)⟩
      simp only [Φ]; rw [h0,zero_smul]
  choose M' hM' using hΦ
  obtain ⟨M,hM0,hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ, Profile (Φ σ) M :=
    ⟨∑ σ,M' σ,Finset.sum_nonneg fun σ _ => (hM' σ).nonneg,fun σ => (hM' σ).mono
      (Finset.single_le_sum (f := M') (fun i _ => (hM' i).nonneg) (Finset.mem_univ σ))⟩
  have hΦ1 (s) (hs : s ∈ C) (σ) (ω : PL.𝔼 n) (h : ‖ω‖ ≤ 1) :
      Φ σ (s,ω) = cutPole ρ ψ (e s) (T s σ ω) := by
    simp only [Φ]; rw [d7 _ (d6 hs),hk₃ ω h,one_mul,one_smul]
  -- amplitudes
  let τ' := min (min 1 a) ((1-lam)/(6*(M+1)))
  have hl : 0 < 1-lam := by linarith
  have hτ' : 0 < τ' := lt_min (lt_min one_pos ha) (by positivity)
  have hτ1 : τ' ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hτa : τ' ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hτM : 3*(τ'*M) ≤ (1-lam)/2 := by
    have h1 : τ'*(6*(M+1)) ≤ 1-lam := by
      have := min_le_right (min 1 a) ((1-lam)/(6*(M+1)))
      rwa [← le_div_iff₀ (by positivity)]
    nlinarith
  have h3 : (1/3:ℝ)*(2+τ') ≤ 1 := by linarith
  let Ψ := coneProf T e Rf ρ ψ k' k₃ (1/3) τ' lam
  -- the explicit form
  have F1 (s) (hs : s ∈ C) (hp : s ∈ X.axPlane τ) (σ : X.K.faces) (hσ : τ.val ⊆ σ.val) (u)
      (hu : u ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : |r| ≤ R₀/2) (z) :
      T s σ (X.perpLin τ σ z)+coneVal (Ψ σ) (u,s,r) (X.perpLin τ σ z) =
        conePath (e s) (1/3) τ' lam u ‖X.perpLin τ σ z‖ (T s σ (X.perpLin τ σ z))
          (Rf (s,r) (cutPole ρ ψ (e s) (T s σ (dirOf (X.perpLin τ σ z))))) := by
    by_cases h0 : X.perpLin τ σ z = 0
    · rw [h0,coneVal_zero,map_zero,norm_zero,conePath_zero,add_zero]
    · have h1 := hρ' _ (perpLow_dir (hlow s hs hp) hσ h0)
      have h2 := coneG_path (ψ := ψ) (ν := 1/3) (τ := τ') (lam := lam) (u := u) (e := e s)
        (R := Rf (s,r)) h1 (norm_nonneg (X.perpLin τ σ z))
      rw [← map_smul,smul_dirOf] at h2
      rw [← h2]
      unfold coneVal
      have h4 : Ψ σ ((u,s,r),dirOf (X.perpLin τ σ z)) = coneG ρ ψ (1/3) τ' lam u (e s) (Rf (s,r))
          (T s σ (dirOf (X.perpLin τ σ z))) := by
        change (k' (u,s,r)*k₃ (dirOf (X.perpLin τ σ z))) • _ = _
        rw [hk' u hu s hs r hr,hk₃ _ (dirOf_norm_le _),one_mul,one_smul]
      rw [h4]
  have F2 (s) (hs : s ∈ C) (hp : s ∈ X.axPlane τ) (σ : X.K.faces) (hσ : τ.val ⊆ σ.val) (z)
      (h0 : X.perpLin τ σ z ≠ 0)
      (hh : κ/2*‖T s σ (X.perpLin τ σ z)‖ ≤ poleHeight (e s) (T s σ (X.perpLin τ σ z))) :
      cutPole ρ ψ (e s) (T s σ (dirOf (X.perpLin τ σ z))) =
        poleCoord (e s) (T s σ (X.perpLin τ σ z)) := by
    have h1 := perpLow_dir (hlow s hs hp) hσ h0
    have hζ : 0 < ‖X.perpLin τ σ z‖ := norm_pos_iff.mpr h0
    set v := T s σ (dirOf (X.perpLin τ σ z)) with hv
    have h2 : T s σ (X.perpLin τ σ z) = ‖X.perpLin τ σ z‖ • v := by rw [hv,← map_smul,smul_dirOf]
    rw [h2,poleCoord_smul _ _ _ hζ]
    refine cutPole_eq (hρ' _ h1) (hψ' _ ?_)
    rw [h2] at hh
    unfold poleHeight at hh ⊢
    rw [norm_smul,norm_norm,inner_smul_right] at hh
    have h5 : κ/2*‖v‖ ≤ ‖v‖+⟪e s,v⟫ := by
      refine le_of_mul_le_mul_left ?_ hζ
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h5
  have F3 (s) (hs : s ∈ C) (hp : s ∈ X.axPlane τ) (σ : X.K.faces) (ζ : PL.𝔼 n) :
      Rf (s,0) (poleCoord (e s) (T s σ ζ)) = poleCoord (e s) (T s σ ζ) := by
    apply V.fix s (hCO hs)
    · intro w hw
      unfold poleCoord
      rw [perpPart_apply,inner_smul_left,inner_sub_left,inner_smul_left,B.normal s (hCO hs) hp σ ζ w hw,
        Q.perp s (hCO hs) w hw]
      simp
    · rw [real_inner_comm]; exact inner_poleCoord (Q.unit s (hCO hs)) _
  have h00 : |(0:ℝ)| ≤ R₀/2 := by rw [abs_zero]; positivity
  have F4 (s) (hs : s ∈ C) (hp : s ∈ X.axPlane τ) (σ : X.K.faces) (hσ : τ.val ⊆ σ.val) (u)
      (hu : u ∈ Icc (0:ℝ) 1) (z)
      (hh : κ/2*‖T s σ (X.perpLin τ σ z)‖ ≤ poleHeight (e s) (T s σ (X.perpLin τ σ z))) :
      coneFull T Ψ s u σ (X.perpLin τ σ z) =
        conePath (e s) (1/3) τ' lam u ‖X.perpLin τ σ z‖ (T s σ (X.perpLin τ σ z))
          (poleCoord (e s) (T s σ (X.perpLin τ σ z))) := by
    have h1 := F1 s hs hp σ hσ u hu 0 h00 z
    by_cases h0 : X.perpLin τ σ z = 0
    · unfold coneFull
      rw [h0,coneVal_zero,map_zero,norm_zero,conePath_zero,add_zero]
    · rw [F2 s hs hp σ hσ z h0 hh,F3 s hs hp] at h1
      exact h1
  have hTn (s) (σ : X.K.faces) (ζ : PL.𝔼 n) : ‖T s σ ζ‖ ≤ 1/2*‖ζ‖ :=
    ((T s σ).le_opNorm ζ).trans (mul_le_mul_of_nonneg_right (hsmall s σ) (norm_nonneg _))
  have hTn1 (s) (σ : X.K.faces) (ζ : PL.𝔼 n) : ‖T s σ ζ‖ ≤ ‖ζ‖ :=
    (hTn s σ ζ).trans (by linarith [norm_nonneg ζ])
  refine ⟨τ',hτ',hτa,Ψ,⟨fun σ => ?_,fun σ => ?_,fun σ s r ω => ?_,?_,
    fun s hs hp σ hσ z => B.deriv s (hCO hs) hp σ hσ z,?_,?_,?_,?_⟩,?_⟩
  · -- smooth
    refine contDiff_cut (κ := fun x : ConePar n × PL.𝔼 n => k' x.1*k₃ x.2)
      (U := Prod.fst ⁻¹' ((univ : Set ℝ) ×ˢ (O ×ˢ Ioo (-R₀) R₀)))
      ((a1.comp contDiff_fst).mul (b1.comp contDiff_snd)) (hU₁.preimage continuous_fst) ?_ ?_
    · refine (closure_minimal ?_ ((isClosed_tsupport k').preimage continuous_fst)).trans
        (preimage_mono a4)
      intro x hx
      exact subset_tsupport _ (left_ne_zero_of_mul hx)
    · have p1 : ContDiff ℝ ∞ₛ fun x : ConePar n × PL.𝔼 n => x.1.2 := contDiff_snd.comp contDiff_fst
      have p2 : ContDiff ℝ ∞ₛ fun x : ConePar n × PL.𝔼 n => x.1.2.1 := contDiff_fst.comp p1
      exact coneG_smooth hρ hψ (contDiff_fst.comp contDiff_fst).contDiffOn
        (Q.smooth.comp p2.contDiffOn fun x hx => hx.2.1)
        (V.smooth.comp p1.contDiffOn fun x hx => hx.2)
        (((hTs σ).comp p2).clm_apply contDiff_snd).contDiffOn
  · -- support
    refine HasCompactSupport.intro (a3.prod b3) fun x hx => ?_
    have h0 : k' x.1*k₃ x.2 = 0 := by
      by_contra h
      exact hx ⟨subset_tsupport _ (left_ne_zero_of_mul h),subset_tsupport _ (right_ne_zero_of_mul h)⟩
    change (k' x.1*k₃ x.2) • _ = _
    rw [h0,zero_smul]
  · change _ • coneG ρ ψ (1/3) τ' lam 0 _ _ _ = _
    unfold coneG
    rw [cutA_zero,zero_smul,smul_zero]
  · -- coherence
    intro σ θ hσ hθ ζ ζ' hn h p
    have h1 : T p.2.1 σ (dirOf ζ) = T p.2.1 θ (dirOf ζ') := by
      unfold dirOf
      rw [map_smul,map_smul,h _ (B.coh _),hn]
    change (k' p*k₃ (dirOf ζ)) • coneG ρ ψ (1/3) τ' lam p.1 (e p.2.1) (Rf p.2) (T p.2.1 σ (dirOf ζ)) =
      (k' p*k₃ (dirOf ζ')) • coneG ρ ψ (1/3) τ' lam p.1 (e p.2.1) (Rf p.2) (T p.2.1 θ (dirOf ζ'))
    rw [h1,hk₃ _ (dirOf_norm_le _),hk₃ _ (dirOf_norm_le _)]
  · -- normal
    intro s hs hp σ hσ u hu z w hw
    have h1 := F1 s hs hp σ hσ u hu 0 h00 z
    change ⟪T s σ (X.perpLin τ σ z)+coneVal (Ψ σ) (u,s,0) (X.perpLin τ σ z),_⟫ = _
    rw [h1]
    unfold conePath midCone
    rw [perpPart_apply]
    have q1 := B.normal s (hCO hs) hp σ (X.perpLin τ σ z) w hw
    have q2 := Q.perp s (hCO hs) w hw
    have q3 := V.perp s (hCO hs) (cutPole ρ ψ (e s) (T s σ (dirOf (X.perpLin τ σ z)))) w hw
    simp only [inner_add_left,inner_sub_left,real_inner_smul_left,q1,q2,q3,mul_zero,add_zero,
      sub_zero]
  · -- short
    refine ⟨(1+lam)/2,by linarith,by linarith,fun s hs hp σ hσ u hu z z' => ?_⟩
    have h1 := F1 s hs hp σ hσ u hu 0 h00 z
    have h2 := F1 s hs hp σ hσ u hu 0 h00 z'
    change ‖(T s σ (X.perpLin τ σ z)+coneVal (Ψ σ) (u,s,0) (X.perpLin τ σ z))-
      (T s σ (X.perpLin τ σ z')+coneVal (Ψ σ) (u,s,0) (X.perpLin τ σ z'))‖ ≤ _
    rw [h1,h2]
    set ζ := X.perpLin τ σ z
    set ζ' := X.perpLin τ σ z'
    have hd := norm_nonneg (ζ-ζ')
    refine path_short (Q.unit s (hCO hs)) (by norm_num) hτ'.le h3 ?_ ?_ u
    · rw [← map_sub]
      exact (hTn s σ _).trans (mul_le_mul_of_nonneg_right (by linarith) hd)
    · let g : PL.𝔼 n → PL.𝔼 N := fun ω => cutPole ρ ψ (e s) (T s σ ω)
      have g1 : ‖g (dirOf ζ)‖ ≤ M := by
        have := (hM σ).bound (s,dirOf ζ)
        rwa [hΦ1 s hs σ _ (dirOf_norm_le _)] at this
      have g2 : ‖g (dirOf ζ)-g (dirOf ζ')‖ ≤ M*‖dirOf ζ-dirOf ζ'‖ := by
        have := (hM σ).lip (s,dirOf ζ) (s,dirOf ζ')
        rwa [hΦ1 s hs σ _ (dirOf_norm_le _),hΦ1 s hs σ _ (dirOf_norm_le _),Prod.mk_sub_mk,sub_self,
          Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] at this
      have g3 := cone_lip (g := g) g1 g2 hM0
      have e1 : (lam*‖ζ‖) • (e s+τ' • Rf (s,0) (g (dirOf ζ)))-
          (lam*‖ζ'‖) • (e s+τ' • Rf (s,0) (g (dirOf ζ'))) =
          lam • ((‖ζ‖-‖ζ'‖) • e s+τ' • Rf (s,0) (‖ζ‖ • g (dirOf ζ)-‖ζ'‖ • g (dirOf ζ'))) := by
        rw [map_sub,map_smul,map_smul]; module
      change ‖(lam*‖ζ‖) • (e s+τ' • Rf (s,0) (g (dirOf ζ)))-
          (lam*‖ζ'‖) • (e s+τ' • Rf (s,0) (g (dirOf ζ')))‖ ≤ _
      rw [e1,norm_smul,Real.norm_of_nonneg hlam.le]
      have g4 : ‖(‖ζ‖-‖ζ'‖) • e s‖ ≤ ‖ζ-ζ'‖ := by
        rw [norm_smul,Q.unit s (hCO hs),mul_one,Real.norm_eq_abs]
        exact abs_norm_sub_norm_le _ _
      have g5 : ‖τ' • Rf (s,0) (‖ζ‖ • g (dirOf ζ)-‖ζ'‖ • g (dirOf ζ'))‖ ≤ (1-lam)/2*‖ζ-ζ'‖ := by
        rw [norm_smul,Real.norm_of_nonneg hτ'.le]
        have h5 := ((Rf (s,0)).le_opNorm (‖ζ‖ • g (dirOf ζ)-‖ζ'‖ • g (dirOf ζ'))).trans
          (mul_le_of_le_one_left (norm_nonneg _) (V.norm s (hCO hs)))
        calc _ ≤ τ'*(3*M*‖ζ-ζ'‖) := mul_le_mul_of_nonneg_left (h5.trans g3) hτ'.le
          _ = 3*(τ'*M)*‖ζ-ζ'‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hτM hd
      have g6 := (norm_add_le ((‖ζ‖-‖ζ'‖) • e s)
        (τ' • Rf (s,0) (‖ζ‖ • g (dirOf ζ)-‖ζ'‖ • g (dirOf ζ')))).trans (add_le_add g4 g5)
      have g7 := mul_le_mul_of_nonneg_left g6 hlam.le
      refine g7.trans ?_
      have g8 : lam*(1+(1-lam)/2) ≤ (1+lam)/2 := by nlinarith [sq_nonneg (1-lam)]
      have g9 := mul_le_mul_of_nonneg_right g8 hd
      linarith
  · -- near
    intro s hs hp σ hσ'
    have hσ := hσ'.subset
    have hL := hlow s hs hp
    obtain ⟨c₁,hc₁,hpath⟩ := path_lower (Q.unit s (hCO hs)) (ν := 1/3) (τ := τ') (lam := lam)
      (κ := κ/2) (K := 1/cT) (by norm_num) (by norm_num) hτ' hτ1 hlam (by positivity)
      (by linarith [Q.κ_le]) (by positivity)
    refine ⟨c₁*cT,by positivity,?_⟩
    rintro u hu _ ⟨x,hx,rfl⟩ h0
    set y := X.chart σ x
    have hsec : x-X.ctr τ ∈ X.sec τ σ := sub_mem_sector (simplex_mono hσ (X.ctr_mem τ)) hx
    have hy : X.perp τ σ y = X.trv τ σ (x-X.ctr τ) := perp_chart x
    have hpy : κ*‖T s σ (X.perp τ σ y)‖ ≤ poleHeight (e s) (T s σ (X.perp τ σ y)) := by
      rw [hy]; exact Q.pole s (hCO hs) σ hσ _ hsec
    have hwy : 0 < ‖T s σ (X.perp τ σ y)‖ := by
      refine lt_of_lt_of_le (mul_pos hcT (norm_pos_iff.mpr h0)) ?_
      exact hL σ hσ (y-X.chart σ (X.ctr τ))
    have hcont : Continuous fun z => poleHeight (e s) (T s σ (X.perp τ σ z))-
        κ/2*‖T s σ (X.perp τ σ z)‖ := by
      have h1 : Continuous fun z => T s σ (X.perp τ σ z) :=
        (T s σ).continuous.comp (perp_contDiff (k := 1)).continuous
      unfold poleHeight
      exact (h1.norm.add (continuous_const.inner h1)).sub (continuous_const.mul h1.norm)
    have hpos : 0 < poleHeight (e s) (T s σ (X.perp τ σ y))-κ/2*‖T s σ (X.perp τ σ y)‖ := by
      have := mul_pos hκ hwy
      linarith
    filter_upwards [hcont.continuousAt.eventually_const_lt hpos] with z hz
    have hpz : κ/2*‖T s σ (X.perp τ σ z)‖ ≤ poleHeight (e s) (T s σ (X.perp τ σ z)) := by linarith
    have hpy' : κ/2*‖T s σ (X.perp τ σ y)‖ ≤ poleHeight (e s) (T s σ (X.perp τ σ y)) := by linarith
    exact near_aux (F := fun ζ => coneFull T Ψ s u σ ζ) hcT hL hσ hc₁ hpath (hTn1 s σ)
      (F4 s hs hp σ hσ u hu _ hpz) (F4 s hs hp σ hσ u hu _ hpy') hpz hpy'
  · -- lower
    intro s hs hp σ θ hσ hθ
    have hL := hlow s hs hp
    have hF := Q.low s (hCO hs)
    obtain ⟨K₁,hK₁,hfan⟩ := fan_const (N := N) (st := st) hτ
    obtain ⟨c₁,hc₁,hpath⟩ := path_lower (Q.unit s (hCO hs)) (ν := 1/3) (τ := τ') (lam := lam)
      (κ := κ/2) (K := K₁/c) (by norm_num) (by norm_num) hτ' hτ1 hlam (by positivity)
      (by linarith [Q.κ_le]) (by positivity)
    refine ⟨c₁*c,by positivity,fun u hu y hy z hz => ?_⟩
    have s1 : y-X.ctr τ ∈ X.sec τ σ := sub_mem_sector (simplex_mono hσ (X.ctr_mem τ)) hy
    have s2 : z-X.ctr τ ∈ X.sec τ θ := sub_mem_sector (simplex_mono hθ (X.ctr_mem τ)) hz
    rw [perp_chart,perp_chart]
    change c₁*c*‖X.tr τ σ (y-X.ctr τ)-X.tr τ θ (z-X.ctr τ)‖ ≤ _
    set a₁ := y-X.ctr τ
    set a₂ := z-X.ctr τ
    have weak (σ : X.K.faces) (hσ : τ.val ⊆ σ.val) (a) (ha : a ∈ X.sec τ σ) :
        κ/2*‖T s σ (X.trv τ σ a)‖ ≤ poleHeight (e s) (T s σ (X.trv τ σ a)) := by
      have h1 := Q.pole s (hCO hs) σ hσ a ha
      have h2 := mul_nonneg hκ.le (norm_nonneg (T s σ (X.trv τ σ a)))
      linarith
    have f1 := F4 s hs hp σ hσ u hu (X.lin σ a₁) (weak σ hσ a₁ s1)
    have f2 := F4 s hs hp θ hθ u hu (X.lin θ a₂) (weak θ hθ a₂ s2)
    change _ ≤ ‖coneFull T Ψ s u σ (X.perpLin τ σ (X.lin σ a₁))-
      coneFull T Ψ s u θ (X.perpLin τ θ (X.lin θ a₂))‖
    rw [f1,f2]
    refine le_trans ?_ (hpath ‖X.perpLin τ σ (X.lin σ a₁)‖ ‖X.perpLin τ θ (X.lin θ a₂)‖
      (T s σ (X.perpLin τ σ (X.lin σ a₁))) (T s θ (X.perpLin τ θ (X.lin θ a₂)))
      (weak σ hσ a₁ s1) (weak θ hθ a₂ s2) (hTn1 s σ _) (hTn1 s θ _)
      (perpLow_zero hcT hL hσ) (perpLow_zero hcT hL hθ) ?_ u)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hF σ θ hσ hθ a₁ s1 a₂ s2) hc₁.le
    · intro b b' hb hb'
      have t1 : b • a₁ ∈ X.sec τ σ := sector_scale hσ (ctr_interior τ) s1 hb.le
      have t2 : b' • a₂ ∈ X.sec τ θ := sector_scale hθ (ctr_interior τ) s2 hb'.le
      have h1 := (hfan σ θ hσ hθ _ t1 _ t2).2
      have h2 := hF σ θ hσ hθ _ t1 _ t2
      rw [trv_smul,trv_smul,norm_smul,norm_smul,Real.norm_of_nonneg hb.le,
        Real.norm_of_nonneg hb'.le] at h1
      rw [trv_smul,trv_smul,map_smul,map_smul] at h2
      refine h1.trans ?_
      have h4 : ‖X.tr τ σ (b • a₁)-X.tr τ θ (b' • a₂)‖ ≤
          ‖b • T s σ (X.trv τ σ a₁)-b' • T s θ (X.trv τ θ a₂)‖/c := by
        rw [le_div_iff₀ hc,mul_comm]; exact h2
      calc _ ≤ K₁*(‖b • T s σ (X.trv τ σ a₁)-b' • T s θ (X.trv τ θ a₂)‖/c) :=
            mul_le_mul_of_nonneg_left h4 hK₁.le
        _ = _ := by unfold Polyhedron.trv; ring
  · -- the final form
    intro s hs hp σ hσ z h0 hr hh
    have h1 := F1 s hs hp σ hσ 1 ⟨zero_le_one,le_rfl⟩ ‖X.perpLin τ σ z‖
      (by rwa [abs_of_nonneg (norm_nonneg _)]) z
    rw [conePath_one,F2 s hs hp σ hσ z h0 hh] at h1
    exact h1

end SkeletonState
end PL

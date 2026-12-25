module

public import FaceSequence
public import ContactPersistence
public import TubeCoherence
public import FanProjection
public import TangentGeometry

@[expose] public section

/-! Two simplices of a polyhedron with a common point: transition of the
charts, comparison of points through the common face, carriers, and contact
frames in the common realization. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Linear part of a chart. -/
def Polyhedron.lin (X : Polyhedron n) (σ : X.K.faces) : PL.𝔼 X.m →L[ℝ] PL.𝔼 n :=
  (X.chart σ).linear.toContinuousLinearMap

theorem Polyhedron.lin_apply (X : Polyhedron n) (σ : X.K.faces) (u : PL.𝔼 X.m) :
    X.lin σ u = (X.chart σ).linear u := rfl

theorem Polyhedron.lin_sub (X : Polyhedron n) (σ : X.K.faces) (x y : PL.𝔼 X.m) :
    X.lin σ (x-y) = X.chart σ x-X.chart σ y := by
  rw [X.lin_apply,← vsub_eq_sub x y,AffineMap.linearMap_vsub,vsub_eq_sub]

theorem Polyhedron.chart_add (X : Polyhedron n) (σ : X.K.faces) (x u : PL.𝔼 X.m) :
    X.chart σ (x+u) = X.chart σ x+X.lin σ u := by
  have h := X.lin_sub σ (x+u) x
  rw [add_sub_cancel_left] at h
  rw [h]; abel

/-- The charts of two faces differ by a linear isometry on the common face. -/
theorem Polyhedron.exists_lin_transition (X : Polyhedron n) (σ θ : X.K.faces) :
    ∃ Φ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 n, ∀ x y, x ∈ simplex σ.val → x ∈ simplex θ.val →
      y ∈ simplex σ.val → y ∈ simplex θ.val → Φ (X.lin σ (x-y)) = X.lin θ (x-y) := by
  obtain ⟨L,hL,h⟩ := X.chart_transition_isometry σ θ
  refine ⟨⟨L.linear,fun v => ?_⟩,fun x y h1 h2 h3 h4 => ?_⟩
  · have h1 := hL.dist_eq (v+ᵥ (0 : PL.𝔼 n)) 0
    rw [dist_eq_norm,dist_eq_norm,← vsub_eq_sub,← AffineMap.linearMap_vsub,vadd_vsub] at h1
    simpa using h1
  · change L.linear _ = _
    rw [X.lin_sub,X.lin_sub,← vsub_eq_sub (X.chart σ x),AffineMap.linearMap_vsub,h x ⟨h1,h2⟩,
      h y ⟨h3,h4⟩,vsub_eq_sub]

section Coefficients
open Classical in
/-- A linear relation between the vertices of two faces with a common face
does not involve the other vertices, if its signs separate the faces. -/
theorem pair_coeff_zero (X : Polyhedron n) (σ θ : X.K.faces) (hne : (σ.val ∩ θ.val).Nonempty)
    (d : PL.𝔼 X.m → ℝ) (h1 : ∀ v ∈ σ.val, v ∉ θ.val → 0 ≤ d v)
    (h2 : ∀ v ∈ θ.val, v ∉ σ.val → d v ≤ 0) (hs : ∑ v ∈ σ.val ∪ θ.val,d v = 0)
    (hz : ∑ v ∈ σ.val ∪ θ.val,d v • v = 0) : ∀ v ∈ σ.val, v ∉ θ.val → d v = 0 := by
  intro v₀ hv₀ hv₀'
  by_contra hd0
  have hd : 0 < d v₀ := lt_of_le_of_ne (h1 v₀ hv₀ hv₀') (Ne.symm hd0)
  let ρ := σ.val ∩ θ.val
  let k : ℝ := ρ.card
  have hk : 0 < k := Nat.cast_pos.mpr hne.card_pos
  let R := ∑ v ∈ ρ,|d v|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε := (2*k*(1+R))⁻¹
  have hε : 0 < ε := by positivity
  have hdisj : σ.val ∪ θ.val = σ.val ∪ (θ.val \ σ.val) := (Finset.union_sdiff_self_eq_union).symm
  have hdj : Disjoint σ.val (θ.val \ σ.val) := Finset.disjoint_sdiff
  rw [hdisj,Finset.sum_union hdj] at hs hz
  let B := -∑ v ∈ θ.val \ σ.val,d v
  have hB : 0 ≤ B := by
    have : ∑ v ∈ θ.val \ σ.val,d v ≤ 0 := Finset.sum_nonpos fun v hv =>
      h2 v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2
    simp only [B]; linarith
  let T := 1+ε*B
  have hT : 0 < T := by positivity
  let a : PL.𝔼 X.m → ℝ := fun v => (if v ∈ θ.val then k⁻¹ else 0)+ε*d v
  let b : PL.𝔼 X.m → ℝ := fun v => if v ∈ σ.val then k⁻¹ else -(ε*d v)
  have hρσ (g : PL.𝔼 X.m → ℝ) : ∑ v ∈ σ.val,(if v ∈ θ.val then g v else 0) = ∑ v ∈ ρ,g v := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
  have hρσ' (g : PL.𝔼 X.m → PL.𝔼 X.m) :
      ∑ v ∈ σ.val,(if v ∈ θ.val then g v else 0) = ∑ v ∈ ρ,g v := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
  have hkk : ∑ _v ∈ ρ,k⁻¹ = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]; exact mul_inv_cancel₀ hk.ne'
  have ha (v) (hv : v ∈ σ.val) : 0 ≤ a v := by
    by_cases hvθ : v ∈ θ.val
    · have h3 : |d v| ≤ R := Finset.single_le_sum (f := fun v => |d v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_inter.mpr ⟨hv,hvθ⟩)
      have h4 : ε*|d v| ≤ k⁻¹ := by
        have h5 : ε*(2*(1+R)) = k⁻¹ := by simp only [ε]; field_simp
        nlinarith
      have h5 := neg_abs_le (d v)
      simp only [a,if_pos hvθ]
      nlinarith
    · simp only [a,if_neg hvθ,zero_add]
      exact mul_nonneg hε.le (h1 v hv hvθ)
  have hb (v) (hv : v ∈ θ.val) : 0 ≤ b v := by
    by_cases hvσ : v ∈ σ.val
    · simp only [b,if_pos hvσ]; positivity
    · simp only [b,if_neg hvσ]
      have := mul_nonpos_of_nonneg_of_nonpos hε.le (h2 v hv hvσ)
      linarith
  have hsa : ∑ v ∈ σ.val,a v = T := by
    simp only [a]
    rw [Finset.sum_add_distrib,hρσ (fun _ => k⁻¹),hkk,← Finset.mul_sum]
    simp only [T,B]
    linear_combination ε*hs
  have hθs : θ.val = ρ ∪ (θ.val \ σ.val) := by
    simp only [ρ]
    rw [Finset.inter_comm σ.val,Finset.union_comm]; exact (Finset.sdiff_union_inter θ.val σ.val).symm
  have hθd : Disjoint ρ (θ.val \ σ.val) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left hdj
  have hbρ (v) (hv : v ∈ ρ) : b v = k⁻¹ := if_pos (Finset.mem_inter.mp hv).1
  have hbθ (v) (hv : v ∈ θ.val \ σ.val) : b v = -(ε*d v) := if_neg (Finset.mem_sdiff.mp hv).2
  have hsb : ∑ v ∈ θ.val,b v = T := by
    rw [hθs,Finset.sum_union hθd,Finset.sum_congr rfl hbρ,hkk,Finset.sum_congr rfl hbθ,
      Finset.sum_neg_distrib,← Finset.mul_sum]
    simp only [T,B]; ring
  have hpt : ∑ v ∈ σ.val,a v • v = ∑ v ∈ θ.val,b v • v := by
    have e1 : ∑ v ∈ σ.val,a v • v = ∑ v ∈ ρ,k⁻¹ • v+ε • ∑ v ∈ σ.val,d v • v := by
      rw [← hρσ' (fun v => k⁻¹ • v),Finset.smul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [a,add_smul,ite_smul,zero_smul,mul_smul]
    have e2 : ∑ v ∈ θ.val,b v • v = ∑ v ∈ ρ,k⁻¹ • v-ε • ∑ v ∈ θ.val \ σ.val,d v • v := by
      conv_lhs => rw [hθs]
      rw [Finset.sum_union hθd,
        Finset.sum_congr rfl fun v hv => by rw [hbρ v hv],
        Finset.smul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hbθ v hv,neg_smul,mul_smul]
    rw [e1,e2,eq_neg_of_add_eq_zero_left hz,smul_neg]
    abel
  let Q := T⁻¹ • ∑ v ∈ σ.val,a v • v
  have hQσ : Q = ∑ i : σ.val,(T⁻¹*a i.val) • i.val := by
    simp only [Q]
    rw [Finset.smul_sum,← Finset.sum_coe_sort σ.val]
    exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
  have hσ1 : ∑ i : σ.val,T⁻¹*a i.val = 1 := by
    rw [Finset.sum_coe_sort σ.val (fun v => T⁻¹*a v),← Finset.mul_sum,hsa,inv_mul_cancel₀ hT.ne']
  have hmσ : Q ∈ simplex σ.val := by
    rw [hQσ]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (inv_pos.mpr hT).le (ha _ i.property))
      hσ1 (fun i _ => subset_convexHull ℝ _ i.property)
  have hmθ : Q ∈ simplex θ.val := by
    simp only [Q]
    rw [hpt,Finset.smul_sum]
    simp only [smul_smul]
    exact (convex_convexHull ℝ _).sum_mem (fun i hi => mul_nonneg (inv_pos.mpr hT).le (hb _ hi))
      (by rw [← Finset.mul_sum,hsb,inv_mul_cancel₀ hT.ne'])
      (fun i hi => subset_convexHull ℝ _ hi)
  have hmρ : Q ∈ simplex ρ := by
    unfold simplex ρ
    rw [Finset.coe_inter]
    exact X.K.inter_subset_convexHull σ.property θ.property ⟨hmσ,hmθ⟩
  have h3 := positive_weight_mem_face σ.val ρ (X.K.indep σ.property) Finset.inter_subset_left
    (fun i : σ.val => i.val) (fun i => T⁻¹*a i.val)
    (fun i => mul_nonneg (inv_pos.mpr hT).le (ha _ i.property)) hσ1
    (fun i => subset_convexHull ℝ _ i.property) (by rw [← hQσ]; exact hmρ) ⟨v₀,hv₀⟩ (by
      simp only [a,if_neg hv₀',zero_add]
      positivity)
  have h4 := (X.K.indep σ.property).convexHull_inter (t₁ := {v₀}) (t₂ := ρ)
    (Finset.singleton_subset_iff.mpr hv₀) Finset.inter_subset_left
  have h5 : v₀ ∈ convexHull ℝ ((({v₀} : Finset (PL.𝔼 X.m)) : Set (PL.𝔼 X.m)) ∩ (ρ : Set (PL.𝔼 X.m))) := by
    rw [h4]
    exact ⟨subset_convexHull ℝ _ (by simp),h3⟩
  have h6 : (({v₀} : Finset (PL.𝔼 X.m)) : Set (PL.𝔼 X.m)) ∩ (ρ : Set (PL.𝔼 X.m)) = ∅ := by
    ext w
    simp only [Finset.coe_singleton,mem_inter_iff,mem_singleton_iff,mem_empty_iff_false,iff_false]
    rintro ⟨rfl,hw⟩
    exact hv₀' (Finset.mem_inter.mp (Finset.mem_coe.mp hw)).2
  rw [h6,convexHull_empty] at h5
  exact h5

/-- Coefficients with sign conditions and zero sum, with the combination. -/
def signedCone {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → PL.𝔼 m) (P Q : ι → Prop) :
    Set (EuclideanSpace ℝ ι × PL.𝔼 m) :=
  {p | (∀ v, P v → 0 ≤ p.1 v) ∧ (∀ v, Q v → p.1 v ≤ 0) ∧ ∑ v,p.1 v = 0 ∧ p.2 = ∑ v,p.1 v • q v}

theorem signedCone_closed {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → PL.𝔼 m) (P Q : ι → Prop) :
    IsClosed (signedCone q P Q) := by
  have hc (v : ι) : Continuous fun p : EuclideanSpace ℝ ι × PL.𝔼 m => p.1 v := by fun_prop
  have h1 : IsClosed {p : EuclideanSpace ℝ ι × PL.𝔼 m | ∀ v, P v → 0 ≤ p.1 v} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le continuous_const (hc v)
  have h2 : IsClosed {p : EuclideanSpace ℝ ι × PL.𝔼 m | ∀ v, Q v → p.1 v ≤ 0} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le (hc v) continuous_const
  have h3 : IsClosed {p : EuclideanSpace ℝ ι × PL.𝔼 m | ∑ v,p.1 v = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h4 : IsClosed {p : EuclideanSpace ℝ ι × PL.𝔼 m | p.2 = ∑ v,p.1 v • q v} :=
    isClosed_eq continuous_snd (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

theorem signedCone_lower {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → PL.𝔼 m) (P Q : ι → Prop)
    (ker : ∀ d : ι → ℝ, (∀ v, P v → 0 ≤ d v) → (∀ v, Q v → d v ≤ 0) →
      ∑ v,d v = 0 → ∑ v,d v • q v = 0 → ∀ v, d v = 0) :
    ∃ c > 0, ∀ p ∈ signedCone q P Q, c*‖p.1‖ ≤ ‖p.2‖ := by
  apply closed_secant_lower _ (signedCone_closed q P Q)
  · intro p hp a ha
    refine ⟨fun v hv => mul_nonneg ha.le (hp.1 v hv),
      fun v hv => mul_nonpos_of_nonneg_of_nonpos ha.le (hp.2.1 v hv),?_,?_⟩
    · change ∑ v,a*p.1 v = 0
      rw [← Finset.mul_sum,hp.2.2.1,mul_zero]
    · change a • p.2 = ∑ v,(a*p.1 v) • q v
      rw [hp.2.2.2,Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => smul_smul _ _ _
  · intro p hp h5
    have h6 := ker (fun v => p.1 v) hp.1 hp.2.1 hp.2.2.1 (by rw [← hp.2.2.2]; exact h5)
    ext v
    exact h6 v

/-- Linear combinations with sign conditions and trivial kernel are bounded
below by their coefficients. -/
theorem signed_combination_lower {m : ℕ} (U : Finset (PL.𝔼 m)) (P Q : PL.𝔼 m → Prop)
    (ker : ∀ d : PL.𝔼 m → ℝ, (∀ v ∈ U, P v → 0 ≤ d v) → (∀ v ∈ U, Q v → d v ≤ 0) →
      ∑ v ∈ U,d v = 0 → ∑ v ∈ U,d v • v = 0 → ∀ v ∈ U, d v = 0) :
    ∃ c > 0, ∀ d : PL.𝔼 m → ℝ, (∀ v ∈ U, P v → 0 ≤ d v) → (∀ v ∈ U, Q v → d v ≤ 0) →
      ∑ v ∈ U,d v = 0 → ∀ v ∈ U, c*|d v| ≤ ‖∑ v ∈ U,d v • v‖ := by
  classical
  obtain ⟨c,hc0,hlow⟩ := signedCone_lower (fun v : U => v.val) (fun v => P v.val) (fun v => Q v.val)
    (by
      intro d h1 h2 h3 h4 v
      let d' : PL.𝔼 m → ℝ := fun v => if h : v ∈ U then d ⟨v,h⟩ else 0
      have hd' (v : U) : d' v.val = d v := dif_pos v.property
      have h6 := ker d' (fun v hv hP => by rw [hd' ⟨v,hv⟩]; exact h1 ⟨v,hv⟩ hP)
        (fun v hv hQ => by rw [hd' ⟨v,hv⟩]; exact h2 ⟨v,hv⟩ hQ)
        (by rw [← Finset.sum_coe_sort U]
            exact (Finset.sum_congr rfl fun v _ => hd' v).trans h3)
        (by rw [← Finset.sum_coe_sort U]
            exact (Finset.sum_congr rfl fun v _ => by rw [hd' v]).trans h4)
      rw [← hd']
      exact h6 v.val v.property)
  refine ⟨c,hc0,fun d h1 h2 h3 v hv => ?_⟩
  have h4 := hlow (WithLp.toLp 2 fun v : U => d v.val,∑ v ∈ U,d v • v)
    ⟨fun v hP => h1 _ v.property hP,fun v hQ => h2 _ v.property hQ,
      (Finset.sum_coe_sort U d).trans h3,(Finset.sum_coe_sort U (fun v => d v • v)).symm⟩
  have h5 := PiLp.norm_apply_le (WithLp.toLp 2 fun v : U => d v.val : EuclideanSpace ℝ U) ⟨v,hv⟩
  exact (mul_le_mul_of_nonneg_left h5 hc0.le).trans h4
end Coefficients

set_option maxHeartbeats 1000000 in
/-- Two points of two faces are joined through the common face by a path of
comparable length. -/
theorem Polyhedron.exists_pair_point (X : Polyhedron n) (σ θ : X.K.faces)
    (hne : ∃ x, x ∈ simplex σ.val ∧ x ∈ simplex θ.val) :
    ∃ C > 0, ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val,
      ∃ p, p ∈ simplex σ.val ∧ p ∈ simplex θ.val ∧ ‖y-p‖+‖p-z‖ ≤ C*‖y-z‖ := by
  classical
  have hρ : (σ.val ∩ θ.val).Nonempty := by
    obtain ⟨x,h1,h2⟩ := hne
    have h := X.K.inter_subset_convexHull σ.property θ.property ⟨h1,h2⟩
    rw [← Finset.coe_inter] at h
    exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,h⟩)
  let U := σ.val ∪ θ.val
  obtain ⟨c,hc0,hlow⟩ := signed_combination_lower U (fun v => v ∉ θ.val) (fun v => v ∉ σ.val)
    (by
      intro d h1 h2 hs hz
      have hp1 (v) (hv : v ∈ σ.val) (hv' : v ∉ θ.val) : 0 ≤ d v :=
        h1 v (Finset.mem_union_left _ hv) hv'
      have hp2 (v) (hv : v ∈ θ.val) (hv' : v ∉ σ.val) : d v ≤ 0 :=
        h2 v (Finset.mem_union_right _ hv) hv'
      have e2 := pair_coeff_zero X θ σ (by rwa [Finset.inter_comm]) (fun v => -d v)
        (fun v hv hv' => by have := hp2 v hv hv'; linarith)
        (fun v hv hv' => by have := hp1 v hv hv'; linarith)
        (by rw [Finset.union_comm,Finset.sum_neg_distrib]; exact neg_eq_zero.mpr hs)
        (by simp only [neg_smul]
            rw [Finset.union_comm,Finset.sum_neg_distrib]; exact neg_eq_zero.mpr hz)
      have e3 (v) (hv : v ∈ U) (hv' : v ∉ σ.val) : d v = 0 := by
        have := e2 v ((Finset.mem_union.mp hv).resolve_left hv') hv'
        linarith
      have hs' : ∑ v ∈ σ.val,d v = 0 := by
        rw [Finset.sum_subset Finset.subset_union_left e3]; exact hs
      have hz' : ∑ v ∈ σ.val,d v • v = 0 := by
        rw [Finset.sum_subset Finset.subset_union_left
          (fun v hv hv' => by rw [e3 v hv hv',zero_smul])]
        exact hz
      have e4 := (affineIndependent_iff.mp (X.K.indep σ.property)) Finset.univ
        (fun v : σ.val => d v.val) (by rw [Finset.sum_coe_sort σ.val d]; exact hs')
        (by rw [Finset.sum_coe_sort σ.val (fun v => d v • v)]; exact hz')
      intro v hv
      by_cases hv' : v ∈ σ.val
      · exact e4 ⟨v,hv'⟩ (Finset.mem_univ _)
      · exact e3 _ hv hv')
  obtain ⟨b,hb⟩ := hρ
  have hbσ := (Finset.mem_inter.mp hb).1
  have hbθ := (Finset.mem_inter.mp hb).2
  let D := ∑ v ∈ σ.val,‖v-b‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨2*(D/c)+1,by positivity,fun y hy z hz => ?_⟩
  obtain ⟨wy,hy0,hy1,hyp⟩ := Finset.mem_convexHull'.mp hy
  obtain ⟨wz,hz0,hz1,hzp⟩ := Finset.mem_convexHull'.mp hz
  let d : PL.𝔼 X.m → ℝ := fun v =>
    (if v ∈ σ.val then wy v else 0)-(if v ∈ θ.val then wz v else 0)
  have hsy : ∑ v ∈ U,(if v ∈ σ.val then wy v else 0) = 1 := by
    rw [← hy1,← Finset.sum_subset (Finset.subset_union_left (s₂ := θ.val)) (fun v _ hv => if_neg hv)]
    exact Finset.sum_congr rfl fun v hv => if_pos hv
  have hsz : ∑ v ∈ U,(if v ∈ θ.val then wz v else 0) = 1 := by
    rw [← hz1,← Finset.sum_subset (Finset.subset_union_right (s₁ := σ.val)) (fun v _ hv => if_neg hv)]
    exact Finset.sum_congr rfl fun v hv => if_pos hv
  have hpy : ∑ v ∈ U,(if v ∈ σ.val then wy v else 0) • v = y := by
    rw [← hyp,← Finset.sum_subset (Finset.subset_union_left (s₂ := θ.val))
      (fun v _ hv => by rw [if_neg hv,zero_smul])]
    exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
  have hpz : ∑ v ∈ U,(if v ∈ θ.val then wz v else 0) • v = z := by
    rw [← hzp,← Finset.sum_subset (Finset.subset_union_right (s₁ := σ.val))
      (fun v _ hv => by rw [if_neg hv,zero_smul])]
    exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
  have hd (v) : d v = (if v ∈ σ.val then wy v else 0)-(if v ∈ θ.val then wz v else 0) := rfl
  have hΛd : ∑ v ∈ U,d v • v = y-z := by
    simp only [hd,sub_smul]
    rw [Finset.sum_sub_distrib,hpy,hpz]
  have hlow' := hlow d (fun v _ hv => by
      rw [hd,if_neg hv,sub_zero]
      split_ifs with h
      · exact hy0 _ h
      · exact le_rfl) (fun v _ hv => by
      rw [hd,if_neg hv,zero_sub]
      split_ifs with h
      · have := hz0 _ h; linarith
      · simp) (by
      simp only [hd]
      rw [Finset.sum_sub_distrib,hsy,hsz,sub_self])
  rw [hΛd] at hlow'  -- move the free mass to `b`
  let g : PL.𝔼 X.m → PL.𝔼 X.m := fun v => if v ∈ θ.val then v else b
  let p := ∑ v ∈ σ.val,wy v • g v
  have hpσ : p ∈ simplex σ.val := (convex_convexHull ℝ _).sum_mem hy0 hy1 fun v hv => by
    dsimp only [g]
    split_ifs
    · exact subset_convexHull ℝ _ hv
    · exact subset_convexHull ℝ _ hbσ
  have hpθ : p ∈ simplex θ.val := (convex_convexHull ℝ _).sum_mem hy0 hy1 fun v hv => by
    dsimp only [g]
    split_ifs with h
    · exact subset_convexHull ℝ _ h
    · exact subset_convexHull ℝ _ hbθ
  have h5 : ‖y-p‖ ≤ D/c*‖y-z‖ := by
    have h7 : D/c*‖y-z‖ = ∑ v ∈ σ.val,‖y-z‖/c*‖v-b‖ := by
      rw [← Finset.mul_sum]; ring
    rw [h7,← hyp]
    simp only [p]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
    by_cases h : v ∈ θ.val
    · simp only [g,if_pos h,sub_self,norm_zero]
      positivity
    · simp only [g,if_neg h]
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hy0 v hv)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h3 := hlow' v (Finset.mem_union_left _ hv)
      rw [hd,if_pos hv,if_neg h,sub_zero,abs_of_nonneg (hy0 v hv)] at h3
      rw [hyp,le_div_iff₀ hc0]
      linarith
  refine ⟨p,hpσ,hpθ,?_⟩
  have h6 : ‖p-z‖ ≤ ‖y-p‖+‖y-z‖ := by
    have : p-z = (y-z)-(y-p) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  linarith

/-- The relatively interior face of a point: it lies in every face containing
the point. -/
theorem Polyhedron.exists_carrier (X : Polyhedron n) (σ : X.K.faces) (x : PL.𝔼 X.m)
    (hx : x ∈ simplex σ.val) :
    ∃ ρ : X.K.faces, x ∈ intrinsicInterior ℝ (simplex ρ.val) ∧
      ∀ θ : X.K.faces, x ∈ simplex θ.val → ρ.val ⊆ θ.val := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  obtain ⟨ρ,hρ,hmin⟩ := Set.exists_min_image {θ : X.K.faces | x ∈ simplex θ.val}
    (fun θ => θ.val.card) (Set.toFinite _) ⟨σ,hx⟩
  have hsub (θ : X.K.faces) (hθ : x ∈ simplex θ.val) : ρ.val ⊆ θ.val := by
    obtain ⟨ω,h1,h2,h3⟩ := X.exists_inter_face ρ θ x hρ hθ
    have h4 := hmin ω (h3 x hρ hθ)
    rw [← Finset.eq_of_subset_of_card_le h1 h4]
    exact h2
  refine ⟨ρ,mem_intrinsicInterior_of_not_face ρ.val x hρ fun ω hω hne hxω => ?_,hsub⟩
  have := hsub ⟨ω,X.K.down_closed ρ.property hω.subset hne⟩ hxω
  exact hω.2 this

/-- Directions of the plane of a face. -/
def faceSpan {m : ℕ} (σ : Finset (PL.𝔼 m)) : Submodule ℝ (PL.𝔼 m) :=
  (affineSpan ℝ (simplex σ)).direction

theorem sub_mem_faceSpan {m : ℕ} {σ : Finset (PL.𝔼 m)} {x y : PL.𝔼 m} (hx : x ∈ simplex σ)
    (hy : y ∈ simplex σ) : x-y ∈ faceSpan σ :=
  AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hy)

theorem faceSpan_mono {m : ℕ} {ρ σ : Finset (PL.𝔼 m)} (h : ρ ⊆ σ) : faceSpan ρ ≤ faceSpan σ :=
  AffineSubspace.direction_le (affineSpan_mono ℝ (simplex_mono h))

theorem sub_mem_sector {m : ℕ} {σ : Finset (PL.𝔼 m)} {x y : PL.𝔼 m} (hx : x ∈ simplex σ)
    (hy : y ∈ simplex σ) : y-x ∈ tangentSector σ x := by
  refine ⟨1,one_pos,fun t ht => ?_⟩
  have h := (convex_convexHull ℝ (σ : Set (PL.𝔼 m))) hx hy (sub_nonneg.mpr ht.2.le) ht.1.le
    (sub_add_cancel 1 t)
  have he : x+t • (y-x) = (1-t) • x+t • y := by module
  rw [he]; exact h

theorem sector_sub_faceSpan {m : ℕ} {σ : Finset (PL.𝔼 m)} {x u : PL.𝔼 m} (hx : x ∈ simplex σ)
    (hu : u ∈ tangentSector σ x) : u ∈ faceSpan σ := by
  obtain ⟨ε,hε,h⟩ := hu
  have h1 := sub_mem_faceSpan (h (ε/2) ⟨half_pos hε,half_lt_self hε⟩) hx
  rw [add_sub_cancel_left] at h1
  have h2 := (faceSpan σ).smul_mem (ε/2)⁻¹ h1
  rwa [smul_smul,inv_mul_cancel₀ (half_pos hε).ne',one_smul] at h2

/-- The chart of a face is injective on the directions of the face, with a
uniform lower bound. -/
theorem Polyhedron.lin_lower (X : Polyhedron n) (σ : X.K.faces) :
    ∃ c > 0, ∀ u ∈ faceSpan σ.val, c*‖u‖ ≤ ‖X.lin σ u‖ := by
  classical
  have hne : σ.val.Nonempty := X.K.nonempty_of_mem_faces σ.property
  have hk : (0:ℝ) < σ.val.card := by exact_mod_cast hne.card_pos
  have hint := positive_weights_intrinsicInterior σ.val hne (fun _ => (σ.val.card:ℝ)⁻¹)
    (fun _ _ => inv_pos.mpr hk) (by
      rw [Finset.sum_const,nsmul_eq_mul]; exact mul_inv_cancel₀ hk.ne')
  set x := ∑ v ∈ σ.val,(σ.val.card:ℝ)⁻¹ • v with hx
  let Q := faceSpan σ.val
  let f : Q →ₗ[ℝ] PL.𝔼 n := (X.lin σ).toLinearMap.domRestrict Q
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have h1 := longitudinal_mem_tangentSector σ.val x hint u.val u.property
    have h2 := longitudinal_mem_tangentSector σ.val x hint 0 Q.zero_mem
    exact Subtype.ext (tangentSector_chart_injective σ x u.val 0 h1 h2 (by
      rw [map_zero]; exact hu))
  obtain ⟨K,hK,hl⟩ := f.exists_antilipschitzWith hf
  have hK' : (0:ℝ) < K := hK
  refine ⟨(K:ℝ)⁻¹,inv_pos.mpr hK',fun u hu => ?_⟩
  have h := hl.le_mul_dist ⟨u,hu⟩ 0
  rw [map_zero,dist_zero_right,dist_zero_right] at h
  rw [inv_mul_le_iff₀ hK']
  exact h

theorem Polyhedron.tendsto_of_chart (X : Polyhedron n) (σ : X.K.faces) (y : ℕ → PL.𝔼 X.m)
    (x : PL.𝔼 X.m) (hy : ∀ j, y j ∈ simplex σ.val) (hx : x ∈ simplex σ.val)
    (h : Tendsto (fun j => X.chart σ (y j)) atTop (𝓝 (X.chart σ x))) : Tendsto y atTop (𝓝 x) := by
  obtain ⟨c,hc,hl⟩ := X.lin_lower σ
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have h1 := h.const_mul c⁻¹
  rw [mul_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
  have h2 := hl _ (sub_mem_faceSpan (hy j) hx)
  rw [X.lin_sub] at h2
  rw [le_inv_mul_iff₀ hc]
  exact h2

theorem Polyhedron.chart_continuous (X : Polyhedron n) (σ : X.K.faces) : Continuous (X.chart σ) :=
  (X.chart σ).continuous_of_finiteDimensional

/-- A contact frame in a chart comes from a frame in the common realization. -/
theorem Polyhedron.exists_ambient_frame (X : Polyhedron n) (σ : X.K.faces) (x : PL.𝔼 X.m)
    (hx : x ∈ simplex σ.val) {κ : Type*} (I : Set κ) (p : κ → PL.𝔼 X.m)
    (hp : ∀ i ∈ I, p i ∈ simplex σ.val) (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n)
    (hL : LinearMap.range L.toLinearMap = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (p i)-X.chart σ x}) :
    ∃ L' : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m, (∀ z, X.lin σ (L' z) = L z) ∧
      LinearMap.range L' = Submodule.span ℝ {v : PL.𝔼 X.m | ∃ i ∈ I, v = p i-x} := by
  obtain ⟨c₀,hc₀,hlow⟩ := X.lin_lower σ
  let c := (X.lin σ).toLinearMap
  have hcinj (u) (hu : u ∈ faceSpan σ.val) (h0 : c u = 0) : u = 0 := by
    have h := hlow u hu
    change c₀*‖u‖ ≤ ‖c u‖ at h
    rw [h0,norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hc₀)
  let T := Submodule.span ℝ {v : PL.𝔼 X.m | ∃ i ∈ I, v = p i-x}
  have hTQ : T ≤ faceSpan σ.val := by
    rw [Submodule.span_le]
    rintro v ⟨i,hi,rfl⟩
    exact sub_mem_faceSpan (hp i hi) hx
  have hTmap : T.map c = LinearMap.range L.toLinearMap := by
    rw [hL,Submodule.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,X.lin_sub σ _ _⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,X.lin_sub σ _ _⟩
  let cT : T →ₗ[ℝ] PL.𝔼 n := c.domRestrict T
  have hcT : Function.Injective cT := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact Subtype.ext (hcinj u.val (hTQ u.property) hu)
  let e := LinearEquiv.ofInjective cT hcT
  have hLr (z) : L z ∈ LinearMap.range cT := by
    have h1 : L z ∈ T.map c := by rw [hTmap]; exact ⟨z,rfl⟩
    obtain ⟨u,hu,he⟩ := h1
    exact ⟨⟨u,hu⟩,he⟩
  let L' : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m :=
    T.subtype ∘ₗ e.symm.toLinearMap ∘ₗ L.toLinearMap.codRestrict (LinearMap.range cT) hLr
  have hcL (z) : c (L' z) = L z := congrArg Subtype.val (e.apply_symm_apply ⟨L z,hLr z⟩)
  refine ⟨L',hcL,le_antisymm ?_ fun u hu => ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (e.symm ⟨L z,hLr z⟩).property
  · have h1 : c u ∈ LinearMap.range L.toLinearMap := by rw [← hTmap]; exact ⟨u,hu,rfl⟩
    obtain ⟨z,hz⟩ := h1
    refine ⟨z,?_⟩
    have h2 : c (L' z-u) = 0 := by rw [map_sub,hcL,sub_eq_zero]; exact hz
    exact sub_eq_zero.mp (hcinj _ ((faceSpan σ.val).sub_mem
      (hTQ (e.symm ⟨L z,hLr z⟩).property) (hTQ hu)) h2)

/-- Limits of contact frames are contact frames. -/
theorem frame_range_limit {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (p : ι → E) (y : ℕ → E) (y₀ : E)
    (hy : Tendsto y atTop (𝓝 y₀)) (ell : E →ₗ[ℝ] ℝ) (hell : ∀ i, ell (p i-y₀) = 1)
    {r : ℕ} (L : ℕ → PL.𝔼 r →ₗᵢ[ℝ] E) (L₀ : PL.𝔼 r →ₗᵢ[ℝ] E)
    (hLim : Tendsto (fun j => (L j).toContinuousLinearMap) atTop (𝓝 L₀.toContinuousLinearMap))
    (hL : ∀ j, LinearMap.range (L j).toLinearMap = Submodule.span ℝ (range fun i => p i-y j)) :
    LinearMap.range L₀.toLinearMap = Submodule.span ℝ (range fun i => p i-y₀) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro v ⟨i,rfl⟩
    have hmem (j) : ∃ z, L j z = p i-y j := by
      have : p i-y j ∈ LinearMap.range (L j).toLinearMap := by
        rw [hL]; exact Submodule.subset_span ⟨i,rfl⟩
      exact this
    choose z hz using hmem
    have hyl : Tendsto (fun j => p i-y j) atTop (𝓝 (p i-y₀)) := tendsto_const_nhds.sub hy
    obtain ⟨R,hR⟩ := hyl.norm.bddAbove_range
    obtain ⟨z₀,_,ψ,hψ,hz₀⟩ := (isCompact_closedBall (0 : PL.𝔼 r) R).tendsto_subseq (x := z)
      (fun j => by
        rw [mem_closedBall_zero_iff,← (L j).norm_map,hz]
        exact hR ⟨j,rfl⟩)
    refine ⟨z₀,?_⟩
    have h1 := SkeletonState.ExteriorSequence.tendsto_apply (hLim.comp hψ.tendsto_atTop) hz₀
    exact tendsto_nhds_unique h1 ((hyl.comp hψ.tendsto_atTop).congr fun j => (hz (ψ j)).symm)
  · have h1 := span_finrank_limit p (y 0) y₀ ell hell
    have h2 (M : PL.𝔼 r →ₗᵢ[ℝ] E) : Module.finrank ℝ (LinearMap.range M.toLinearMap) = r := by
      rw [LinearMap.finrank_range_of_inj M.injective]; simp
    rw [h2,← h2 (L 0),hL 0]
    exact h1

end PL

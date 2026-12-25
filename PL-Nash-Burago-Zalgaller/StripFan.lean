module

public import StripSoft
public import JoinSlope
public import SkeletonState

@[expose] public section

/-! Consequences of the contact conditions of a strip point for the differential
conditions (27) and (28) of a skeleton state. -/

noncomputable section
open Set Metric Topology
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {E F H κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype κ] {p : κ → E} {q : κ → F} {W : E} {Y : F} {D : E →L[ℝ] F} {b : H →L[ℝ] F} {T lam : ℝ}
  {J : E →ₗᵢ[ℝ] F}

/-- `z` and `v` are the same combination of the active contact vectors. -/
def ContactVec (p : κ → E) (q : κ → F) (W : E) (Y : F) (z : E) (v : F) : Prop :=
  ∃ c : κ → ℝ, (∀ s, c s ≠ 0 → ‖Y-q s‖ = ‖W-p s‖) ∧ z = ∑ s, c s • (p s-W) ∧ v = ∑ s, c s • (q s-Y)

theorem ContactVec.zero : ContactVec p q W Y 0 0 :=
  ⟨0,fun s h => absurd rfl h,by simp,by simp⟩

theorem ContactVec.add {z z' : E} {v v' : F} (h : ContactVec p q W Y z v) (h' : ContactVec p q W Y z' v') :
    ContactVec p q W Y (z+z') (v+v') := by
  obtain ⟨c,h1,h2,h3⟩ := h
  obtain ⟨c',h1',h2',h3'⟩ := h'
  refine ⟨fun s => c s+c' s,fun s hs => ?_,?_,?_⟩
  · by_cases h : c s = 0
    · exact h1' s (fun h' => hs (by simp only [h,h',add_zero]))
    · exact h1 s h
  · rw [h2,h2',← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => (add_smul _ _ _).symm
  · rw [h3,h3',← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => (add_smul _ _ _).symm

theorem ContactVec.smul {z : E} {v : F} (h : ContactVec p q W Y z v) (a : ℝ) :
    ContactVec p q W Y (a • z) (a • v) := by
  obtain ⟨c,h1,h2,h3⟩ := h
  refine ⟨fun s => a*c s,fun s hs => h1 s fun h => hs (by simp only [h,mul_zero]),?_,?_⟩
  · rw [h2,Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => smul_smul _ _ _
  · rw [h3,Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => smul_smul _ _ _

theorem ContactVec.of_active (s : κ) (hs : ‖Y-q s‖ = ‖W-p s‖) : ContactVec p q W Y (p s-W) (q s-Y) := by
  classical
  refine ⟨Pi.single s 1,fun t ht => ?_,?_,?_⟩
  · by_cases h : t = s
    · rw [h]; exact hs
    · exact absurd (Pi.single_eq_of_ne (M := fun _ : κ => ℝ) h 1) ht
  · rw [Finset.sum_eq_single s]
    · rw [Pi.single_eq_same,one_smul]
    · intro t _ h; rw [Pi.single_eq_of_ne h,zero_smul]
    · intro h; exact absurd (Finset.mem_univ s) h
  · rw [Finset.sum_eq_single s]
    · rw [Pi.single_eq_same,one_smul]
    · intro t _ h; rw [Pi.single_eq_of_ne h,zero_smul]
    · intro h; exact absurd (Finset.mem_univ s) h

theorem StripPoint.slope' (P : StripPoint p q W Y D b T lam J) {z : E} {v : F}
    (h : ContactVec p q W Y z v) : ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2) := by
  obtain ⟨c,h1,h2,h3⟩ := h
  exact P.slope c h1 z v h2 h3

theorem StripPoint.cross' (P : StripPoint p q W Y D b T lam J) {z : E} {v : F}
    (h : ContactVec p q W Y z v) (g : H) : |⟪D z,b g⟫| ≤ T*(Real.sqrt (‖z‖^2-‖D z‖^2)*‖g‖) := by
  obtain ⟨c,h1,h2,_⟩ := h
  exact P.cross c h1 z h2 g

theorem StripPoint.le (P : StripPoint p q W Y D b T lam J) (z : E) : ‖D z‖ ≤ ‖z‖ := by
  by_cases h : z = 0
  · rw [h,map_zero,norm_zero,norm_zero]
  · exact (P.short z h).le

private theorem defect_real {a z T : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) (hT : 0 ≤ T)
    (h : (z-a)^2 ≤ T*(z^2-a^2)) : z^2-a^2 ≤ 4*T*z^2 := by
  rcases haz.eq_or_lt with h1 | h1
  · rw [h1,sub_self]; positivity
  · have h2 : 0 < z-a := sub_pos.mpr h1
    have h3 : z-a ≤ T*(z+a) := by
      refine le_of_mul_le_mul_right ?_ h2
      nlinarith
    have h4 : T*(z+a) ≤ T*(2*z) := mul_le_mul_of_nonneg_left (by linarith) hT
    have h5 : (z-a)*(z+a) ≤ T*(2*z)*(2*z) :=
      mul_le_mul (h3.trans h4) (by linarith) (by linarith) (by have := ha.trans haz; positivity)
    nlinarith

/-- **Condition (27)** at a strip point. -/
theorem StripPoint.diffContact {n N r : ℕ} {q : κ → PL.𝔼 N} {Y : PL.𝔼 N} {D : E →L[ℝ] PL.𝔼 N}
    {b : H →L[ℝ] PL.𝔼 N} {J : E →ₗᵢ[ℝ] PL.𝔼 N} (P : StripPoint p q W Y D b T lam J) (hT : 0 ≤ T)
    {Lf : E →L[ℝ] PL.𝔼 n} (hLf : ∀ z, ‖Lf z‖ = ‖z‖) {A : PL.𝔼 n →L[ℝ] PL.𝔼 N} (hA : ∀ z, A (Lf z) = D z)
    {K : Type*} (I : Finset K) (g : K → PL.𝔼 n) (h : K → PL.𝔼 N)
    (hI : ∀ i ∈ I, ∃ s, ‖Y-q s‖ = ‖W-p s‖ ∧ g i = Lf (p s-W) ∧ h i = q s-Y)
    (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (V : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N)
    (hL : LinearMap.range L.toLinearMap = Submodule.span ℝ {v | ∃ i ∈ I, v = g i})
    (hV : ∀ i ∈ I, ∀ u, L u = g i → V u = h i) {η : ℝ} (hη : 2*Real.sqrt T ≤ η) :
    DiffContactCond η A L V := by
  have key : ∀ x ∈ Submodule.span ℝ {v | ∃ i ∈ I, v = g i}, ∃ u z, L u = x ∧ x = Lf z ∧
      ContactVec p q W Y z (V u) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      have h1 : g i ∈ LinearMap.range L.toLinearMap := by
        rw [hL]; exact Submodule.subset_span ⟨i,hi,rfl⟩
      obtain ⟨u,hu⟩ := h1
      have hu : L u = g i := hu
      obtain ⟨s,h2,h3,h4⟩ := hI i hi
      refine ⟨u,p s-W,hu,h3,?_⟩
      rw [hV i hi u hu,h4]
      exact ContactVec.of_active s h2
    | zero => exact ⟨0,0,map_zero _,(map_zero _).symm,by rw [map_zero]; exact ContactVec.zero⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,z,h1,h2,h3⟩ := hx
      obtain ⟨u',z',h1',h2',h3'⟩ := hy
      exact ⟨u+u',z+z',by rw [map_add,h1,h1'],by rw [map_add,← h2,← h2'],by rw [map_add]; exact h3.add h3'⟩
    | smul a x _ hx =>
      obtain ⟨u,z,h1,h2,h3⟩ := hx
      exact ⟨a • u,a • z,by rw [map_smul,h1],by rw [map_smul,← h2],by rw [map_smul]; exact h3.smul a⟩
  have key' (u : PL.𝔼 r) : ∃ z, L u = Lf z ∧ ‖u‖ = ‖z‖ ∧ ContactVec p q W Y z (V u) := by
    have h1 : L u ∈ Submodule.span ℝ {v | ∃ i ∈ I, v = g i} := by
      rw [← hL]; exact ⟨u,rfl⟩
    obtain ⟨u',z,h2,h3,h4⟩ := key _ h1
    have h5 : u' = u := L.injective h2
    rw [h5] at h4
    exact ⟨z,h3,by rw [← L.norm_map u,h3,hLf],h4⟩
  have hη2 : 4*T ≤ η^2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hη 2
    rw [mul_pow,Real.sq_sqrt hT] at h1
    linarith
  refine ⟨fun u => ?_,fun u hu => ?_,fun u => ?_⟩
  · obtain ⟨z,h1,h2,h3⟩ := key' u
    rw [h1,hA,h2]
    have h4 := P.slope' h3
    have h5 := abs_norm_sub_norm_le (V u) (D z)
    rw [V.norm_map,h2] at h5
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs] at h6
    exact (defect_real (norm_nonneg _) (P.le z) hT (h6.trans h4)).trans
      (mul_le_mul_of_nonneg_right hη2 (sq_nonneg _))
  · obtain ⟨z,h1,h2,_⟩ := key' u
    rw [h1,hA,h2]
    refine P.short z fun h => hu ?_
    rw [h,norm_zero] at h2
    exact norm_eq_zero.mp h2
  · obtain ⟨z,h1,h2,h3⟩ := key' u
    rw [h1,hA,h2]
    refine (P.slope' h3).trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ?_))
    exact pow_le_pow_left₀ (norm_nonneg _) (P.le z) 2

private theorem fan_low {l y h M a c x : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1/16) (hy : 0 ≤ y) (hh : 0 ≤ h)
    (hM : 0 ≤ M) (ha : (1-l)*y ≤ a) (hc : h/2 ≤ c) (hx : |x| ≤ l*(y*h)) (he : M^2 = a^2+2*x+c^2) :
    y ≤ 2*M ∧ h ≤ 3*M := by
  have h1 : (15/16*y)^2 ≤ a^2 := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right
    (by linarith) hy).trans ha) 2
  have h2 : (h/2)^2 ≤ c^2 := pow_le_pow_left₀ (by positivity) hc 2
  have h3 := (abs_le.mp hx).1
  have h4 : l*(y*h) ≤ 1/16*(y*h) := mul_le_mul_of_nonneg_right hl (by positivity)
  have h5 := sq_nonneg (y-h)
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg h,sq_nonneg y]
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg h,sq_nonneg y]

/-- **Condition (28)** at a strip point. -/
theorem StripPoint.fan_bound (P : StripPoint p q W Y D b T lam J) (hT : 0 ≤ T) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 1/16) {z s ξ : E} {v : F} {g : H} (hz : ContactVec p q W Y z v) (h1 : ⟪z,ξ⟫ = 0)
    (h2 : ⟪s,ξ⟫ = 0) {η : ℝ} (hη : 2*Real.sqrt (2*lam)+3*T ≤ η) :
    |⟪D z,D ξ+b g⟫| ≤ Real.sqrt (‖z‖^2-‖D z‖^2)*(η*‖D ξ+b g-D s‖) := by
  set M := ‖D ξ+b g-D s‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have e1 : D ξ+b g-D s = D (ξ-s)+b g := by rw [map_sub]; abel
  have hlow (y : E) : (1-lam)*‖y‖ ≤ ‖D y‖ := by
    have q1 := P.near y
    have q2 := norm_sub_norm_le (J y) (D y)
    rw [J.norm_map,norm_sub_rev] at q2
    linarith
  have h3 := fan_low hlam0 hlam (norm_nonneg (ξ-s)) (norm_nonneg g) hM0 (hlow (ξ-s)) (P.frame_low g)
    (P.frame_near (ξ-s) g) (by rw [hM,e1,norm_add_sq_real])
  have h4 : ‖ξ‖ ≤ ‖ξ-s‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [norm_sub_sq_real,real_inner_comm,h2]
    have := sq_nonneg ‖s‖
    linarith
  have h5 : Real.sqrt (‖ξ‖^2-‖D ξ‖^2) ≤ Real.sqrt (2*lam)*‖ξ‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have q1 := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg ξ)) (hlow ξ) 2
    have q2 : 0 ≤ lam^2*‖ξ‖^2 := by positivity
    nlinarith
  set S := Real.sqrt (‖z‖^2-‖D z‖^2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have h6 : |⟪D z,D ξ⟫| ≤ S*Real.sqrt (‖ξ‖^2-‖D ξ‖^2) := by
    have q1 := defect_cauchy D P.le z ξ
    have q2 := defect_cauchy D P.le z (-ξ)
    rw [map_neg,inner_neg_right,inner_neg_right,norm_neg,norm_neg,h1] at q2
    rw [h1] at q1
    rw [abs_le]; constructor <;> linarith
  have h7 := P.cross' hz g
  have h8 : S*Real.sqrt (‖ξ‖^2-‖D ξ‖^2) ≤ S*(Real.sqrt (2*lam)*(2*M)) :=
    mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left (h4.trans h3.1) (Real.sqrt_nonneg _))) hS0
  have h9 : T*(S*‖g‖) ≤ T*(S*(3*M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3.2 hS0) hT
  rw [inner_add_right]
  have h10 := abs_add_le ⟪D z,D ξ⟫ ⟪D z,b g⟫
  have h11 : S*((2*Real.sqrt (2*lam)+3*T)*M) ≤ S*(η*M) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη hM0) hS0
  linarith

end PL

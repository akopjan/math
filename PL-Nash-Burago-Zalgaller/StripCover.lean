module

public import StripLocal

@[expose] public section

/-! Coverage of a fixed ball around an admissible point by joins of every
short map close to the background, and the position of the joined value (§9,
(41)–(42)). -/

noncomputable section
open Set Metric Topology MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
namespace PL
namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι] {Z : ContactCenter n N ι}

set_option maxHeartbeats 1000000 in
/-- Every point of a fixed ball is a join with exterior point near `t₀`. -/
theorem cover (hn : 0 < n) (hle : n ≤ N) (G : PL.𝔼 n → PL.𝔼 N) (hG0 : G Z.t₀ = Z.z₀)
    (A : PL.𝔼 n →L[ℝ] PL.𝔼 N) (hA : ‖A‖ < 1) (hG : HasFDerivAt G A Z.t₀) {c ρ : ℝ} (hc0 : 0 ≤ c)
    (hc : c < 1) (hρ : 0 < ρ)
    (hGc : ∀ y ∈ ball Z.t₀ ρ, ‖G y-Z.z₀‖ ≤ c*‖y-Z.t₀‖) :
    ∃ ρ₁ > 0, ∃ e₁ > 0, ρ₁ ≤ ρ ∧ ∀ f : PL.𝔼 n → PL.𝔼 N,
      (∀ y ∈ ball Z.t₀ ρ, ∀ y' ∈ ball Z.t₀ ρ, ‖f y-f y'‖ ≤ ‖y-y'‖) →
      (∀ y ∈ ball Z.t₀ ρ, ‖f y-G y‖ ≤ e₁) →
      ∀ x ∈ ball Z.t₀ ρ₁, ∃ J : MarkedJoin Z.p Z.q f, J.y ∈ ball Z.t₀ ρ ∧ J.point = x := by
  classical
  obtain ⟨ρR,eR,hR0⟩ := Z.exists_radius
  let r := min ρ ρR
  have hr : 0 < r := lt_min hρ hR0.pos
  have hrρ : r ≤ ρ := min_le_left _ _
  let ρ' := r/4
  have hρ' : 0 < ρ' := by positivity
  let e := min eR ((1-c)*ρ'/2)
  have he : 0 < e := lt_min hR0.epos (by have : 0 < 1-c := by linarith
                                         positivity)
  have hR : Z.Radius r e := hR0.mono hr (min_le_right _ _) he (min_le_left _ _)
  let ρ₁ := ρ'*(1-c)/2
  have hc1 : 0 < 1-c := by linarith
  have hρ₁ : 0 < ρ₁ := by positivity
  have hρ₁' : ρ₁ ≤ ρ' := by
    change ρ'*(1-c)/2 ≤ ρ'; nlinarith
  have hr4 : ρ' = r/4 := rfl
  obtain ⟨b,hb,hbs⟩ := exists_base (Z := Z) G hG0 A hA hG hρ₁
  obtain ⟨β,hβ,hβs⟩ : ∃ β > 0, ∀ i, ‖G b-Z.q i‖+β ≤ ‖b-Z.p i‖ := by
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨i₀,_,h⟩ := Finset.exists_min_image Finset.univ
        (fun i => ‖b-Z.p i‖-‖G b-Z.q i‖) hne
      exact ⟨_,sub_pos.mpr (hbs i₀),fun i => by have := h i (Finset.mem_univ i); linarith⟩
    · exact ⟨1,one_pos,fun i => (hne ⟨i,Finset.mem_univ i⟩).elim⟩
  let e₁ := min (e/2) (β/2)
  have he₁ : 0 < e₁ := lt_min (half_pos he) (half_pos hβ)
  refine ⟨ρ₁,hρ₁,e₁,he₁,by linarith,?_⟩
  intro f hf hfG x hx
  let K := closedBall Z.t₀ (r/2)
  have hKr : K ⊆ ball Z.t₀ r := closedBall_subset_ball (by linarith)
  have hKρ : K ⊆ ball Z.t₀ ρ := hKr.trans (ball_subset_ball hrρ)
  have hfL : LipschitzOnWith 1 f K := LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
    rw [dist_eq_norm,dist_eq_norm]; simpa using hf y (hKρ hy) y' (hKρ hy')
  obtain ⟨U,hU,hUf⟩ := extend_short_on_subset hn hle K f hfL
  let O := ball Z.t₀ (r/2)
  let S := ball Z.t₀ ρ₁
  have hbK : b ∈ K := by
    have h := mem_ball.mp hb
    exact mem_closedBall.mpr (by linarith)
  have hsum (V' : PL.𝔼 n → PL.𝔼 N) (hV : ∀ y ∈ K, ‖V' y-U y‖ < e/2) (y) (hy : y ∈ K) :
      ‖V' y-Z.z₀‖ ≤ c*‖y-Z.t₀‖+e := by
    have h1 := (hV y hy).le
    rw [hUf hy] at h1
    have h2 := (hfG y (hKρ hy)).trans (min_le_left _ _)
    have h3 := hGc y (hKρ hy)
    have h4 : V' y-Z.z₀ = (V' y-f y)+(f y-G y)+(G y-Z.z₀) := by abel
    rw [h4]
    exact (norm_add₃_le).trans (by linarith)
  let ok (I : Finset ι) : Prop := ∀ i ∈ I, Z.Act i
  have hcov := join_coverage_of_regular (Measure.addHaar : Measure (PL.𝔼 n)) Z.p Z.q U hU K
    (isCompact_closedBall _ _) S (convex_ball _ _).isPreconnected O isOpen_ball
    (fun V' J hy _ _ => ball_subset_closedBall hy) ok Z.short
    (fun I hI i hi j hj => Z.rigid (hI i hi) (hI j hj))
    (by
      intro I hI w hw hs hz hmem
      have h1 : Z.ell (∑ i, w i • Z.p i-Z.t₀) = 1 := by
        have h2 : ∑ i, w i • Z.p i-Z.t₀ = ∑ i, w i • (Z.p i-Z.t₀) := by
          simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]
        rw [h2,map_sum,← hs]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul,smul_eq_mul]
        by_cases hi : i ∈ I
        · rw [Z.ell_eq i (hI i hi),mul_one]
        · rw [hz i hi,zero_mul]
      have h3 := hR.ell_small _ (ball_subset_ball (show ρ₁ ≤ r by linarith) hmem)
      rw [h1] at h3
      norm_num at h3)
    (e/2) (half_pos he)
    (by
      intro V' hV J hJ hJS
      have hv := hsum V' hV J.y hJ
      have hJx : ‖J.point-Z.t₀‖ ≤ ρ'*(1-c)/2 := by
        have h := mem_ball.mp hJS
        rw [dist_eq_norm] at h; exact h.le
      have h1 := localize hR hc0 hc J (hKr hJ) hv hρ' (by linarith) (min_le_right _ _) hJx
      refine ⟨mem_ball.mpr (by rw [dist_eq_norm]; linarith),
        Finset.univ.filter (fun i => Z.Act i),fun i hi => (Finset.mem_filter.mp hi).2,?_,Z.ell,
        1+Z.ell Z.t₀,?_,?_⟩
      · intro i hi
        refine hR.inactive i (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) _ (hKr hJ) _
          (value_le hc.le hv)
      · intro i hi
        have h := Z.ell_eq i (Finset.mem_filter.mp hi).2
        rw [map_sub] at h
        linarith
      · intro h
        have h2 := hR.ell_small _ (hKr hJ)
        change Z.ell J.y = _ at h
        rw [map_sub,h] at h2
        norm_num at h2)
    b hbK hb (β/2) (half_pos hβ)
    (by
      intro B hB i
      rw [hUf hbK] at hB
      have h1 := (hfG b (hKρ hbK)).trans (min_le_right _ _)
      have h2 : B-Z.q i = (B-f b)+(f b-G b)+(G b-Z.q i) := by abel
      rw [h2]
      exact (norm_add₃_le).trans (by linarith [hβs i]))
  obtain ⟨J,hJ,hJx⟩ := hcov x (subset_closure hx)
  exact ⟨J.congrMap (hUf hJ),hKρ hJ,(J.congrMap_point _).trans hJx⟩

end ContactCenter

/-- The barycenter of the marks of a join and its image. -/
def MarkedJoin.avgP {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] {p : ι → E} {q : ι → F} {f : E → F}
    (J : MarkedJoin p q f) : E := ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • p i

def MarkedJoin.avgQ {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] {p : ι → E} {q : ι → F} {f : E → F}
    (J : MarkedJoin p q f) : F := ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • q i

section Avg
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] {p : ι → E} {q : ι → F} {f : E → F}
  (J : MarkedJoin p q f) (h : 0 < 1-J.weight none)
include h

theorem MarkedJoin.avg_sum : ∑ i, (1-J.weight none)⁻¹*J.weight (some i) = 1 := by
  rw [← Finset.mul_sum,J.sum_some,inv_mul_cancel₀ h.ne']

theorem MarkedJoin.avg_nonneg (i : ι) : 0 ≤ (1-J.weight none)⁻¹*J.weight (some i) :=
  mul_nonneg (inv_nonneg.mpr h.le) (J.nonneg _)

theorem MarkedJoin.avg_pos {i : ι} (hi : 0 < (1-J.weight none)⁻¹*J.weight (some i)) :
    0 < J.weight (some i) := pos_of_mul_pos_right hi (inv_nonneg.mpr h.le)

theorem MarkedJoin.point_avg (a : E) :
    J.point-a = J.weight none • (J.y-a)+(1-J.weight none) • (J.avgP-a) := by
  rw [J.point_sub a,MarkedJoin.avgP]
  congr 1
  have h1 : ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • p i-a =
      ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • (p i-a) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,J.avg_sum h,one_smul]
  rw [h1,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul,mul_inv_cancel_left₀ h.ne']

theorem MarkedJoin.image_avg (a : F) :
    J.image-a = J.weight none • (f J.y-a)+(1-J.weight none) • (J.avgQ-a) := by
  rw [J.image_sub a,MarkedJoin.avgQ]
  congr 1
  have h1 : ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • q i-a =
      ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • (q i-a) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,J.avg_sum h,one_smul]
  rw [h1,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul,mul_inv_cancel_left₀ h.ne']

/-- The averaged mark is in exact contact at the exterior point. -/
theorem MarkedJoin.avg_contact : ‖f J.y-J.avgQ‖ = ‖J.y-J.avgP‖ := by
  have h1 := supported_join_identity (fun i => (1-J.weight none)⁻¹*J.weight (some i))
    (fun _ : Unit => (1:ℝ)) p (fun _ => J.y) q (fun _ => f J.y) (J.avg_sum h) (by simp)
    (J.avg_nonneg h) (by simp) (fun i j hi hj => J.rigid i j (J.avg_pos h hi) (J.avg_pos h hj))
    (by simp)
  have h2 : ∑ i, ∑ _j : Unit, (1-J.weight none)⁻¹*J.weight (some i)*1*
      (‖p i-J.y‖^2-‖q i-f J.y‖^2) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rcases (J.nonneg (some i)).eq_or_lt with h0 | h0
    · rw [← h0]; ring
    · have := J.contact i h0
      rw [norm_sub_rev (p i),norm_sub_rev (q i),this]; ring
  rw [h2] at h1
  have h3 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => J.y) = J.y := by simp [barycenter]
  have h4 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => f J.y) = f J.y := by simp [barycenter]
  rw [h3,h4] at h1
  change ‖J.avgP-J.y‖^2-‖J.avgQ-f J.y‖^2 = 0 at h1
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_rev,norm_sub_rev J.y]
  linarith

end Avg
end PL

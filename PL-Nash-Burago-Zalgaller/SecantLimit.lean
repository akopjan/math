module

public import SecantAlgebra

@[expose] public section

/-! Extraction of limiting secants for two sequences of joined points. -/

noncomputable section
open Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace
namespace PL

section Extraction
variable {E F T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {ι : Type*} [Fintype ι]

set_option maxHeartbeats 1000000 in
/-- Joined points whose exterior arguments tend to one common point do not
collide, provided every limiting secant of the exterior maps satisfies the
infinitesimal form of (32). The contact list, its frame `L, V` and the
functional `ell` belong to the limit point. -/
theorem no_limit_collision {p : ι → E} {q : ι → F} (U : ℕ → E → F)
    (J K : ∀ j, MarkedJoin p q (U j)) (y₀ : E) (Y₀ : F)
    (hJy : Tendsto (fun j => (J j).y) atTop (𝓝 y₀))
    (hKy : Tendsto (fun j => (K j).y) atTop (𝓝 y₀))
    (hJU : Tendsto (fun j => U j (J j).y) atTop (𝓝 Y₀))
    (hKU : Tendsto (fun j => U j (K j).y) atTop (𝓝 Y₀))
    (hlip : ∀ j, ‖U j (J j).y-U j (K j).y‖ ≤ ‖(J j).y-(K j).y‖)
    (hpos : ∀ j, 0 < (J j).weight none)
    (heq : ∀ j, (J j).image = (K j).image) (hne : ∀ j, (J j).point ≠ (K j).point)
    (L : T →ₗᵢ[ℝ] E) (V : T →ₗᵢ[ℝ] F) (α : ι → T) (ell : T →ₗ[ℝ] ℝ)
    (hL : ∀ i, ‖Y₀-q i‖ = ‖y₀-p i‖ → L (α i) = p i-y₀)
    (hV : ∀ i, ‖Y₀-q i‖ = ‖y₀-p i‖ → V (α i) = q i-Y₀)
    (hell : ∀ i, ‖Y₀-q i‖ = ‖y₀-p i‖ → ell (α i) = 1)
    (hsec : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (h : E) (u : F), ‖h‖ = 1 →
      Tendsto (fun j => ‖(J (φ j)).y-(K (φ j)).y‖⁻¹ • ((J (φ j)).y-(K (φ j)).y)) atTop (𝓝 h) →
      Tendsto (fun j => ‖(J (φ j)).y-(K (φ j)).y‖⁻¹ •
        (U (φ j) (J (φ j)).y-U (φ j) (K (φ j)).y)) atTop (𝓝 u) →
      (∀ j, (J (φ j)).y ≠ (K (φ j)).y) →
      ∃ (D : T →ₗ[ℝ] F) (a : T) (u' : F), (∀ z, ⟪L z,h⟫ = ⟪z,a⟫) ∧ u = D a+u' ∧ u ≠ 0 ∧
        (∀ z, ‖z‖^2-‖D z‖^2 ≤ (1/4)^2*‖z‖^2) ∧ (∀ z, z ≠ 0 → ‖D z‖ < ‖z‖) ∧
        (∀ z, ‖V z-D z‖^2 ≤ (1/4)^2*(‖z‖^2-‖D z‖^2)) ∧
        ∀ z s, |⟪D z,u'⟫| ≤ Real.sqrt (‖z‖^2-‖D z‖^2)*((1/4)*‖u'-D s‖)) : False := by
  classical
  -- only limiting contacts carry weight
  have hact : ∀ᶠ j in atTop, ∀ i, ‖Y₀-q i‖ ≠ ‖y₀-p i‖ →
      (J j).weight (some i) = 0 ∧ (K j).weight (some i) = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : ‖Y₀-q i‖ = ‖y₀-p i‖
    · exact Eventually.of_forall fun j h => (h hi).elim
    have h1 : Tendsto (fun j => ‖U j (J j).y-q i‖-‖(J j).y-p i‖) atTop
        (𝓝 (‖Y₀-q i‖-‖y₀-p i‖)) := (hJU.sub_const _).norm.sub (hJy.sub_const _).norm
    have h2 : Tendsto (fun j => ‖U j (K j).y-q i‖-‖(K j).y-p i‖) atTop
        (𝓝 (‖Y₀-q i‖-‖y₀-p i‖)) := (hKU.sub_const _).norm.sub (hKy.sub_const _).norm
    filter_upwards [h1.eventually_ne (sub_ne_zero.mpr hi),h2.eventually_ne (sub_ne_zero.mpr hi)]
      with j a b _
    constructor
    · by_contra hw
      exact a (sub_eq_zero.mpr ((J j).contact i (lt_of_le_of_ne ((J j).nonneg _) (Ne.symm hw))))
    · by_contra hw
      exact b (sub_eq_zero.mpr ((K j).contact i (lt_of_le_of_ne ((K j).nonneg _) (Ne.symm hw))))
  let μ (j : ℕ) (i : ι) : ℝ :=
    ((J j).weight none)⁻¹*((K j).weight (some i)-(J j).weight (some i))
  let b (j : ℕ) : T := ∑ i,μ j i • α i
  let ν (j : ℕ) : ℝ := ell (b j)
  let ΔU (j : ℕ) : F := U j (J j).y-U j (K j).y
  let δ (j : ℕ) : E := (J j).y-(K j).y
  have hμ0 : ∀ᶠ j in atTop, ∀ i, ‖Y₀-q i‖ ≠ ‖y₀-p i‖ → μ j i = 0 := by
    filter_upwards [hact] with j h i hi
    simp [μ,(h i hi).1,(h i hi).2]
  have hsumJ (j) : (J j).weight none+∑ i,(J j).weight (some i) = 1 := by
    rw [← (J j).total,Fintype.sum_option]
  have hsumK (j) : (K j).weight none+∑ i,(K j).weight (some i) = 1 := by
    rw [← (K j).total,Fintype.sum_option]
  have hν : ∀ᶠ j in atTop, ν j = 1-(K j).weight none/(J j).weight none := by
    filter_upwards [hμ0] with j h
    have h1 : ν j = ∑ i,μ j i := by
      simp only [ν,b,map_sum,map_smul,smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ‖Y₀-q i‖ = ‖y₀-p i‖
      · rw [hell i hi,mul_one]
      · rw [h i hi,zero_mul]
    rw [h1]
    simp only [μ]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    have := hsumJ j; have := hsumK j
    have hr := (hpos j).ne'
    field_simp
    linarith
  -- the image equation (30)
  have h30 : ∀ᶠ j in atTop, ΔU j = V (b j)-ν j • (U j (K j).y-Y₀) := by
    filter_upwards [hμ0,hν] with j h hn
    have hVb : V (b j) = ∑ i,μ j i • (q i-Y₀) := by
      simp only [b,map_sum,map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ‖Y₀-q i‖ = ‖y₀-p i‖
      · rw [hV i hi]
      · rw [h i hi,zero_smul,zero_smul]
    have hi := heq j
    simp only [MarkedJoin.image,barycenter,Fintype.sum_option,MarkedJoin.target] at hi
    have hr := (hpos j).ne'
    have hs : (J j).weight none • V (b j) = (J j).weight none • U j (J j).y-
        (K j).weight none • U j (K j).y+((K j).weight none-(J j).weight none) • Y₀ := by
      rw [hVb,Finset.smul_sum]
      have h1 : ∀ i, (J j).weight none • μ j i • (q i-Y₀) =
          ((K j).weight (some i) • q i-(J j).weight (some i) • q i)-
            ((K j).weight (some i)-(J j).weight (some i)) • Y₀ := by
        intro i
        rw [smul_smul]
        simp only [μ]
        rw [mul_inv_cancel_left₀ hr,smul_sub,sub_smul]
      rw [Finset.sum_congr rfl fun i _ => h1 i,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_smul,Finset.sum_sub_distrib]
      have h2 : ∑ i,(K j).weight (some i)-∑ i,(J j).weight (some i) =
          (J j).weight none-(K j).weight none := by linarith [hsumJ j,hsumK j]
      rw [h2]
      have h3 : ∑ i,(K j).weight (some i) • q i-∑ i,(J j).weight (some i) • q i =
          (J j).weight none • U j (J j).y-(K j).weight none • U j (K j).y := by
        rw [sub_eq_sub_iff_add_eq_add,add_comm,add_comm ((J j).weight none • _)]
        rw [add_comm] at hi
        rw [add_comm ((K j).weight none • _)] at hi
        rw [add_comm (∑ i,(J j).weight (some i) • q i)] at hi ⊢
        rw [hi]; abel
      rw [h3,sub_smul,sub_smul]; abel
    have hinv := congrArg (fun v => ((J j).weight none)⁻¹ • v) hs
    simp only [smul_add,smul_sub,smul_smul,inv_mul_cancel₀ hr,one_smul] at hinv
    rw [hinv,hn]
    simp only [ΔU]
    have e1 : ((J j).weight none)⁻¹*(K j).weight none = (K j).weight none/(J j).weight none := by
      rw [div_eq_inv_mul]
    have e2 : ((J j).weight none)⁻¹*((K j).weight none-(J j).weight none) =
        (K j).weight none/(J j).weight none-1 := by field_simp
    rw [e1,e2]
    module
  -- the mark displacement is controlled by the exterior secant
  obtain ⟨Cl,hCl,hCl'⟩ : ∃ C > 0, ∀ z, |ell z| ≤ C*‖z‖ := by
    refine ⟨‖ell.toContinuousLinearMap‖+1,by positivity,fun z => ?_⟩
    have := ell.toContinuousLinearMap.le_opNorm z
    simp only [LinearMap.coe_toContinuousLinearMap',Real.norm_eq_abs] at this
    nlinarith [norm_nonneg z]
  have hsm : ∀ᶠ j in atTop, ‖U j (K j).y-Y₀‖ < 1/(2*Cl) := by
    have := (hKU.sub_const Y₀).norm
    rw [sub_self,norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  have hbU : ∀ᶠ j in atTop, ‖b j‖ ≤ 2*‖ΔU j‖ := by
    filter_upwards [h30,hsm] with j h hs
    have h1 : V (b j) = ΔU j+ν j • (U j (K j).y-Y₀) := by rw [h]; abel
    have h2 : ‖b j‖ ≤ ‖ΔU j‖+|ν j| * ‖U j (K j).y-Y₀‖ := by
      rw [← V.norm_map,h1]
      exact (norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs])
    have h3 : |ν j| * ‖U j (K j).y-Y₀‖ ≤ Cl*‖b j‖*(1/(2*Cl)) :=
      mul_le_mul (hCl' _) hs.le (norm_nonneg _) (by positivity)
    have h4 : Cl*‖b j‖*(1/(2*Cl)) = ‖b j‖/2 := by field_simp
    linarith
  -- distinct arguments
  have hδ : ∀ᶠ j in atTop, (J j).y ≠ (K j).y := by
    filter_upwards [hbU,hν,hμ0] with j h1 h2 h3 he
    have hU0 : ΔU j = 0 := by simp only [ΔU,he,sub_self]
    have hb0 : b j = 0 := by
      rw [hU0,norm_zero,mul_zero] at h1
      exact norm_le_zero_iff.mp h1
    have hr := (hpos j).ne'
    have hr' : (K j).weight none = (J j).weight none := by
      have : ν j = 0 := by simp only [ν,hb0,map_zero]
      rw [this] at h2
      field_simp at h2
      linarith
    apply hne j
    have hLb : ∑ i,μ j i • (p i-y₀) = 0 := by
      have := congrArg L hb0
      rw [map_zero] at this
      rw [← this]
      simp only [b,map_sum,map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ‖Y₀-q i‖ = ‖y₀-p i‖
      · rw [hL i hi]
      · rw [h3 i hi,zero_smul,zero_smul]
    have hLb' := congrArg (fun v => (J j).weight none • v) hLb
    simp only [smul_zero,Finset.smul_sum] at hLb'
    have h4 : ∀ i, (J j).weight none • μ j i • (p i-y₀) =
        ((K j).weight (some i) • p i-(J j).weight (some i) • p i)-
          ((K j).weight (some i)-(J j).weight (some i)) • y₀ := by
      intro i
      rw [smul_smul]
      simp only [μ]
      rw [mul_inv_cancel_left₀ hr,smul_sub,sub_smul]
    rw [Finset.sum_congr rfl fun i _ => h4 i,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_smul,Finset.sum_sub_distrib] at hLb'
    have h5 : ∑ i,(K j).weight (some i)-∑ i,(J j).weight (some i) = 0 := by
      linarith [hsumJ j,hsumK j]
    rw [h5,zero_smul,sub_zero,sub_eq_zero] at hLb'
    simp only [MarkedJoin.point,barycenter,Fintype.sum_option,MarkedJoin.source]
    rw [he,hr',hLb']
  -- complementarity (31)
  let e (j : ℕ) : ℝ := ⟪(1/2:ℝ) • (U j (J j).y+U j (K j).y)-Y₀,ΔU j⟫-
    ⟪(1/2:ℝ) • ((J j).y+(K j).y)-y₀,δ j⟫
  have h31 : ∀ᶠ j in atTop, ν j*e j-⟪V (b j),ΔU j⟫+⟪L (b j),δ j⟫ ≤ 0 := by
    filter_upwards [hμ0] with j h
    let c (i : ι) (y : E) := ‖U j y-q i‖^2-‖y-p i‖^2
    have hterm (i) : μ j i*(c i (J j).y-c i (K j).y) ≤ 0 := by
      have hr := inv_pos.mpr (hpos j)
      have hcJ : c i (J j).y ≤ 0 := by
        have := pow_le_pow_left₀ (norm_nonneg _) ((J j).admissible i) 2
        simp only [c]; linarith
      have hcK : c i (K j).y ≤ 0 := by
        have := pow_le_pow_left₀ (norm_nonneg _) ((K j).admissible i) 2
        simp only [c]; linarith
      have hJ0 : (J j).weight (some i)*c i (J j).y = 0 := by
        rcases ((J j).nonneg (some i)).eq_or_lt with h0 | hp
        · rw [← h0,zero_mul]
        · simp only [c]; rw [(J j).contact i hp,sub_self,mul_zero]
      have hK0 : (K j).weight (some i)*c i (K j).y = 0 := by
        rcases ((K j).nonneg (some i)).eq_or_lt with h0 | hp
        · rw [← h0,zero_mul]
        · simp only [c]; rw [(K j).contact i hp,sub_self,mul_zero]
      have h1 := mul_nonpos_of_nonneg_of_nonpos ((K j).nonneg (some i)) hcJ
      have h2 := mul_nonpos_of_nonneg_of_nonpos ((J j).nonneg (some i)) hcK
      have h3 : μ j i*(c i (J j).y-c i (K j).y) = ((J j).weight none)⁻¹*
          ((K j).weight (some i)*c i (J j).y+(J j).weight (some i)*c i (K j).y) := by
        simp only [μ]
        linear_combination (-((J j).weight none)⁻¹)*hJ0-((J j).weight none)⁻¹*hK0
      rw [h3]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
    have hval (i) : μ j i*(c i (J j).y-c i (K j).y) =
        2*(μ j i*(ell (α i)*e j-⟪V (α i),ΔU j⟫+⟪L (α i),δ j⟫)) := by
      by_cases hi : ‖Y₀-q i‖ = ‖y₀-p i‖
      · rw [hell i hi,hL i hi,hV i hi]
        have hc : c i (J j).y-c i (K j).y = 2*(1*e j-⟪q i-Y₀,ΔU j⟫+⟪p i-y₀,δ j⟫) := by
          simp only [c,e,ΔU,δ,norm_sub_sq_real,inner_sub_left,inner_sub_right,inner_smul_left,
            inner_add_left,conj_trivial,real_inner_self_eq_norm_sq]
          rw [real_inner_comm (U j (J j).y) (q i),real_inner_comm (U j (K j).y) (q i),
            real_inner_comm (J j).y (p i),real_inner_comm (K j).y (p i),
            real_inner_comm (U j (J j).y) (U j (K j).y),real_inner_comm (J j).y (K j).y]
          ring
        rw [hc]; ring
      · rw [h i hi]; ring
    have hs := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_congr rfl fun i _ => hval i,← Finset.mul_sum] at hs
    have he : ν j*e j-⟪V (b j),ΔU j⟫+⟪L (b j),δ j⟫ =
        ∑ i,μ j i*(ell (α i)*e j-⟪V (α i),ΔU j⟫+⟪L (α i),δ j⟫) := by
      simp only [ν,b,map_sum,map_smul,sum_inner,inner_smul_left,conj_trivial,smul_eq_mul,
        Finset.sum_mul]
      rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he]; linarith
  -- normalized limits
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ((h30.and hbU).and (hδ.and h31))
  let d (j : ℕ) : ℝ := ‖δ j‖
  have hd (j) (hj : N₀ ≤ j) : 0 < d j := norm_pos_iff.mpr (sub_ne_zero.mpr (hN₀ j hj).2.1)
  let z (j : ℕ) : E × F × T :=
    ((d (j+N₀))⁻¹ • δ (j+N₀),(d (j+N₀))⁻¹ • ΔU (j+N₀),(d (j+N₀))⁻¹ • b (j+N₀))
  have hz (j) : z j ∈ closedBall (0:E) 1 ×ˢ closedBall (0:F) 1 ×ˢ closedBall (0:T) 2 := by
    have hp := hd (j+N₀) (Nat.le_add_left _ _)
    have hb := (hN₀ (j+N₀) (Nat.le_add_left _ _)).1.2
    have hl : ‖ΔU (j+N₀)‖ ≤ d (j+N₀) := hlip _
    refine ⟨?_,?_,?_⟩ <;> simp only [z,mem_closedBall_zero_iff,norm_smul,norm_inv,
      Real.norm_of_nonneg hp.le]
    · exact (inv_mul_cancel₀ hp.ne').le
    · rw [inv_mul_le_iff₀ hp]; linarith
    · rw [inv_mul_le_iff₀ hp]; linarith
  obtain ⟨⟨h,u,β⟩,_,ψ,hψ,hlim⟩ := ((isCompact_closedBall (0:E) 1).prod
    ((isCompact_closedBall (0:F) 1).prod (isCompact_closedBall (0:T) 2))).tendsto_subseq hz
  let φ (j : ℕ) := ψ j+N₀
  have hφ : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hψ hab) _
  have hφ' := hφ.tendsto_atTop
  have hN (j) : N₀ ≤ φ j := Nat.le_add_left _ _
  have hh : Tendsto (fun j => (d (φ j))⁻¹ • δ (φ j)) atTop (𝓝 h) :=
    (continuous_fst.tendsto (h,u,β)).comp hlim
  have hu : Tendsto (fun j => (d (φ j))⁻¹ • ΔU (φ j)) atTop (𝓝 u) :=
    ((continuous_fst.comp continuous_snd).tendsto (h,u,β)).comp hlim
  have hβ : Tendsto (fun j => (d (φ j))⁻¹ • b (φ j)) atTop (𝓝 β) :=
    ((continuous_snd.comp continuous_snd).tendsto (h,u,β)).comp hlim
  have hh1 : ‖h‖ = 1 := by
    refine tendsto_nhds_unique hh.norm (tendsto_const_nhds.congr fun j => ?_)
    have hp := hd _ (hN j)
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le]
    exact (inv_mul_cancel₀ hp.ne').symm
  have hellc : Continuous ell := ell.continuous_of_finiteDimensional
  have hνlim : Tendsto (fun j => (d (φ j))⁻¹*ν (φ j)) atTop (𝓝 (ell β)) := by
    refine ((hellc.tendsto β).comp hβ).congr fun j => ?_
    simp only [Function.comp_apply,map_smul,smul_eq_mul,ν]
  have huV : u = V β := by
    have h1 : Tendsto (fun j => V ((d (φ j))⁻¹ • b (φ j))-
        ((d (φ j))⁻¹*ν (φ j)) • (U (φ j) (K (φ j)).y-Y₀)) atTop (𝓝 (V β-ell β • (Y₀-Y₀))) :=
      ((V.continuous.tendsto β).comp hβ).sub (hνlim.smul ((hKU.comp hφ').sub_const Y₀))
    rw [sub_self,smul_zero,sub_zero] at h1
    refine tendsto_nhds_unique hu (h1.congr fun j => ?_)
    rw [(hN₀ _ (hN j)).1.1,map_smul]
    module
  have helim : Tendsto (fun j => (d (φ j))⁻¹*e (φ j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (1/2:ℝ) • (U (φ j) (J (φ j)).y+U (φ j) (K (φ j)).y)-Y₀)
        atTop (𝓝 0) := by
      have h0 : (0:F) = (1/2:ℝ) • (Y₀+Y₀)-Y₀ := by module
      rw [h0]
      exact (((hJU.comp hφ').add (hKU.comp hφ')).const_smul (1/2:ℝ)).sub_const Y₀
    have h2 : Tendsto (fun j => (1/2:ℝ) • ((J (φ j)).y+(K (φ j)).y)-y₀) atTop (𝓝 0) := by
      have h0 : (0:E) = (1/2:ℝ) • (y₀+y₀)-y₀ := by module
      rw [h0]
      exact (((hJy.comp hφ').add (hKy.comp hφ')).const_smul (1/2:ℝ)).sub_const y₀
    have h3 := (Filter.Tendsto.inner (𝕜 := ℝ) h1 hu).sub (Filter.Tendsto.inner (𝕜 := ℝ) h2 hh)
    rw [inner_zero_left,inner_zero_left,sub_zero] at h3
    refine h3.congr fun j => ?_
    simp only [e,inner_smul_right]
    ring
  have hcomp : ⟪L β,h⟫ ≤ ‖β‖^2 := by
    have h1 := ((hνlim.mul helim).sub (Filter.Tendsto.inner (𝕜 := ℝ) ((V.continuous.tendsto β).comp hβ) hu)).add
      (Filter.Tendsto.inner (𝕜 := ℝ) ((L.continuous.tendsto β).comp hβ) hh)
    have h2 := le_of_tendsto h1 (Eventually.of_forall fun j => by
      have hp := inv_pos.mpr (hd _ (hN j))
      have h3 := (hN₀ _ (hN j)).2.2
      have h4 : (d (φ j))⁻¹*ν (φ j)*((d (φ j))⁻¹*e (φ j))-
          ⟪(V ∘ fun j => (d (φ j))⁻¹ • b (φ j)) j,(d (φ j))⁻¹ • ΔU (φ j)⟫+
          ⟪(L ∘ fun j => (d (φ j))⁻¹ • b (φ j)) j,(d (φ j))⁻¹ • δ (φ j)⟫ =
          (d (φ j))⁻¹*(d (φ j))⁻¹*
            (ν (φ j)*e (φ j)-⟪V (b (φ j)),ΔU (φ j)⟫+⟪L (b (φ j)),δ (φ j)⟫) := by
        simp only [Function.comp_apply,map_smul,inner_smul_left,inner_smul_right,conj_trivial]
        ring
      rw [h4]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h3)
    rw [mul_zero,huV,real_inner_self_eq_norm_sq,V.norm_map] at h2
    linarith
  obtain ⟨D,a,u',ha,hua,hu0,hdef,hlt,hslope,hcross⟩ := hsec φ hφ h u hh1 hh hu
    (fun j => (hN₀ _ (hN j)).2.1)
  have hβ0 := limit_secant_algebra V D a β u' hdef hlt (hslope β) hcross
    (huV.symm.trans hua) (by rw [← ha]; exact hcomp)
  exact hu0 (by rw [huV,hβ0,map_zero])

end Extraction
end PL

module

public import BiLipschitzExtension.Topology.AffineBlowup
public import Mathlib.Topology.Piecewise

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace BiLipschitzExtension

private abbrev Sph (n : ℕ) := Metric.sphere (0 : E n) 1
private abbrev ClB (n : ℕ) := Metric.closedBall (0 : E n) 1

private def normalize {n : ℕ} (u : E n) : E n := ‖u‖⁻¹ • u

private theorem norm_normalize {n : ℕ} {u : E n} (hu : u ≠ 0) : ‖normalize u‖ = 1 := by
  rw [normalize, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private theorem normalize_mem_sphere {n : ℕ} {u : E n} (hu : u ≠ 0) :
    normalize u ∈ Sph n := by
  simpa [Sph, dist_eq_norm] using norm_normalize hu

private theorem continuousOn_normalize {n : ℕ} : ContinuousOn (@normalize n) {0}ᶜ := by
  have hc : ContinuousOn (fun u : E n => ‖u‖⁻¹) ({0}ᶜ : Set (E n)) :=
    continuousOn_inv₀.comp continuous_norm.continuousOn
      (fun u hu => norm_ne_zero_iff.mpr hu)
  exact hc.smul continuous_id.continuousOn

private def Fills {n : ℕ} (b : E n → E n) : Prop :=
  ∃ r : E n → E n, ContinuousOn r (ClB n) ∧ MapsTo r (ClB n) (Sph n) ∧ EqOn r b (Sph n)

private theorem fills_congr {n : ℕ} {b c : E n → E n} (hbc : EqOn b c (Sph n))
    (hf : Fills b) : Fills c := by
  obtain ⟨r, hr, hm, he⟩ := hf
  exact ⟨r, hr, hm, he.trans hbc⟩

private theorem fills_along {n : ℕ} {b c : E n → E n}
    (H : ℝ × E n → E n) (hc : ContinuousOn H (Icc (0:ℝ) 1 ×ˢ Sph n))
    (hm : MapsTo H (Icc (0:ℝ) 1 ×ˢ Sph n) (Sph n))
    (hb : ∀ u ∈ Sph n, H (0,u) = b u) (he : ∀ u ∈ Sph n, H (1,u) = c u)
    (hf : Fills b) : Fills c := by
  classical
  obtain ⟨r, hr, hrm, hre⟩ := hf
  let C : Set (E n) := {u | ‖u‖ ≤ 1/2}
  let u₁ : E n → E n := fun u => (2:ℝ) • u
  let u₂ : E n → ℝ × E n := fun u => (2 * ‖u‖ - 1, normalize u)
  have hCl : IsClosed C := isClosed_le continuous_norm continuous_const
  have hOuter : closure Cᶜ ⊆ {u : E n | 1/2 ≤ ‖u‖} :=
    closure_minimal (fun u hu => show (1/2:ℝ) ≤ ‖u‖ from le_of_lt (lt_of_not_ge hu))
      (isClosed_le continuous_const continuous_norm)
  have hInner (u : E n) (hu : u ∈ C) : u₁ u ∈ ClB n := by
    have h : ‖u‖ ≤ 1/2 := hu
    simp only [ClB, Metric.mem_closedBall, dist_zero_right, u₁, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hU2 (u : E n) (hu : 1/2 ≤ ‖u‖) (hu' : u ∈ ClB n) :
      u₂ u ∈ Icc (0:ℝ) 1 ×ˢ Sph n := by
    have hU : ‖u‖ ≤ 1 := by simpa [ClB, dist_eq_norm] using hu'
    have hN : u ≠ 0 := by
      rintro rfl
      norm_num at hu
    exact ⟨⟨by change 0 ≤ 2 * ‖u‖ - 1; linarith,
      by change 2 * ‖u‖ - 1 ≤ 1; linarith⟩, normalize_mem_sphere hN⟩
  let r' := C.piecewise (r ∘ u₁) (H ∘ u₂)
  refine ⟨r', ?_, ?_, ?_⟩
  · apply ContinuousOn.piecewise
    · intro u hu
      have hFront : u ∈ closure C ∩ closure Cᶜ := by
        simpa only [← frontier_eq_closure_inter_closure] using hu.2
      have hIn : u ∈ C := hCl.closure_eq ▸ hFront.1
      have hSeam : ‖u‖ = 1/2 := le_antisymm hIn (hOuter hFront.2)
      have hu₁ : u₁ u ∈ Sph n := by
        simp [u₁, Sph, norm_smul, hSeam]
      have hu₂ : u₂ u = (0,u₁ u) := by
        change (2 * ‖u‖ - 1, ‖u‖⁻¹ • u) = (0,(2:ℝ) • u)
        rw [hSeam]
        norm_num
      simp only [Function.comp_apply, hu₂, hb _ hu₁, hre hu₁]
    · have hu₁ : Continuous u₁ := by dsimp [u₁]; fun_prop
      refine hr.comp hu₁.continuousOn ?_
      intro u hu
      exact hInner _ (hCl.closure_eq ▸ hu.2)
    · have hNormC : ContinuousOn normalize (ClB n ∩ closure Cᶜ) := by
        apply continuousOn_normalize.mono
        intro u hu
        have hp : 1/2 ≤ ‖u‖ := hOuter hu.2
        change u ≠ 0
        rintro rfl
        norm_num at hp
      have hu₂ : ContinuousOn u₂ (ClB n ∩ closure Cᶜ) :=
        ((continuous_const.mul continuous_norm).sub continuous_const).continuousOn.prodMk hNormC
      exact hc.comp hu₂ (fun u hu => hU2 u (hOuter hu.2) hu.1)
  · intro u hu
    by_cases h : u ∈ C
    · rw [show r' u = r (u₁ u) from piecewise_eq_of_mem _ _ _ h]
      exact hrm (hInner _ h)
    · rw [show r' u = H (u₂ u) from piecewise_eq_of_notMem _ _ _ h]
      exact hm (hU2 u (le_of_lt (lt_of_not_ge h)) hu)
  · intro u hu
    have hn : ‖u‖ = 1 := by simpa [Sph, dist_eq_norm] using hu
    have h : u ∉ C := by change ¬ ‖u‖ ≤ 1/2; rw [hn]; norm_num
    have hU : u₂ u = (1,u) := by norm_num [u₂, normalize, hn]
    rw [show r' u = H (u₂ u) from piecewise_eq_of_notMem _ _ _ h, hU, he _ hu]

private theorem fills_normalized_homotopy {n : ℕ} {p q : E n → E n}
    (H : ℝ × E n → E n) (hc : ContinuousOn H (Icc (0:ℝ) 1 ×ˢ Sph n))
    (hn : ∀ v ∈ Icc (0:ℝ) 1 ×ˢ Sph n, H v ≠ 0)
    (h0 : ∀ u ∈ Sph n, H (0,u) = p u) (h1 : ∀ u ∈ Sph n, H (1,u) = q u)
    (hf : Fills (normalize ∘ p)) : Fills (normalize ∘ q) :=
  fills_along (normalize ∘ H)
    (continuousOn_normalize.comp hc (fun v hv => hn v hv))
    (fun v hv => normalize_mem_sphere (hn v hv))
    (fun u hu => congrArg normalize (h0 u hu))
    (fun u hu => congrArg normalize (h1 u hu))
    hf

private theorem not_fills_linear {n : ℕ}
    (nr : ¬ ∃ r : E n → E n, ContinuousOn r (ClB n) ∧
      MapsTo r (ClB n) (Sph n) ∧ EqOn r id (Sph n))
    (A : E n ≃L[ℝ] E n) : ¬ Fills (normalize ∘ A) := by
  rintro ⟨r, hr, hm, he⟩
  have hsNonzero (u : E n) (hu : u ∈ Sph n) : u ≠ 0 := by
    have hn : ‖u‖ = 1 := by simpa [Sph, dist_eq_norm] using hu
    rintro rfl
    simp at hn
  have hsA (u : E n) (hu : u ∈ Sph n) : A.symm u ≠ 0 := by
    simpa using hsNonzero u hu
  apply nr
  refine ⟨normalize ∘ A.symm ∘ r, ?_, ?_, ?_⟩
  · apply continuousOn_normalize.comp (A.symm.continuous.comp_continuousOn hr)
    exact fun u hu => hsA _ (hm hu)
  · exact fun u hu => normalize_mem_sphere (hsA _ (hm hu))
  · intro u hu
    change normalize (A.symm (r u)) = u
    rw [he hu]
    simp only [Function.comp_apply, normalize, map_smul, A.symm_apply_apply]
    have hNu : ‖u‖ = 1 := by simpa [Sph, dist_eq_norm] using hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr
      (show A u ≠ 0 by simpa using hsNonzero u hu))), hNu, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr
        (show A u ≠ 0 by simpa using hsNonzero u hu)), one_smul]


private theorem norm_of_mem_sph {n : ℕ} {u : E n} (hu : u ∈ Sph n) : ‖u‖ = 1 := by
  simpa [Sph, dist_eq_norm] using hu

private theorem normalize_smul_pos {n : ℕ} {a : ℝ} (ha : 0 < a) (u : E n) :
    normalize (a • u) = normalize u := by
  rw [normalize, normalize, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, mul_inv_rev]
  congr 1
  field_simp

/-- The open ball image estimate from the no-retraction principle.
The homotopy moves the target value, then shrinks and moves the source
sphere, then deforms its normalized image to the affine approximation. -/
theorem ballImage_of_noRetraction (n : ℕ)
    (nr : ¬ ∃ r : E n → E n, ContinuousOn r (Metric.closedBall 0 1) ∧
      MapsTo r (Metric.closedBall 0 1) (Metric.sphere 0 1) ∧
      EqOn r id (Metric.sphere 0 1)) :
    BallImage n := by
  intro U g L _ hL hg x s hs hU y hy
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let B := Metric.closedBall x s
  have hBL : BL L B g := fun u hu v hv => hg u (hU hu) v (hU hv)
  have hc : ContinuousOn g B := by
    have hLip : LipschitzOnWith ⟨L,hL₀.le⟩ g B := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
      intro u hu v hv
      exact (hBL u hu v hv).2
    exact hLip.continuousOn
  by_contra hY
  have hx : x ∈ B := Metric.mem_closedBall_self hs.le
  have hY' : ∀ v ∈ B, g v ≠ y := by
    intro v hv hEq
    have hDist : dist v x ≤ L * dist y (g x) := by
      rw [← hEq]
      exact (hBL v hv x hx).1
    have hh : L * dist y (g x) < s := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL₀).mp hy
    exact hY ⟨v, hDist.trans_lt hh, hEq⟩
  let q : E n → E n := fun u => g (x + s • u) - y
  have hBmap : MapsTo (fun u : E n => x + s • u) (ClB n) B := by
    intro u hu
    have hNu : ‖u‖ ≤ 1 := by simpa [ClB, dist_eq_norm] using hu
    simp only [B, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    simpa using mul_le_mul_of_nonneg_left hNu hs.le
  have hCq : ContinuousOn q (ClB n) := by
    exact (hc.comp (by fun_prop) hBmap).sub continuousOn_const
  have hF : Fills (normalize ∘ q) := by
    refine ⟨normalize ∘ q, continuousOn_normalize.comp hCq ?_, ?_, fun _ _ => rfl⟩
    · intro u hu
      exact sub_ne_zero.mpr (hY' _ (hBmap hu))
    · intro u hu
      exact normalize_mem_sphere (sub_ne_zero.mpr (hY' _ (hBmap hu)))
  let H₁ : ℝ × E n → E n := fun v =>
    g (x + s • v.2) - (g x + (1-v.1) • (y-g x))
  have hF₁ : Fills (normalize ∘ (fun u => g (x+s • u) - g x)) := by
    apply fills_normalized_homotopy H₁ ?_ ?_ ?_ ?_ hF
    · have h : MapsTo (fun v : ℝ × E n => x+s • v.2) (Icc (0:ℝ) 1 ×ˢ Sph n) B :=
        fun v hv => hBmap (by simp [ClB, dist_eq_norm, norm_of_mem_sph hv.2])
      exact (hc.comp (by fun_prop) h).sub (by fun_prop)
    · intro ⟨t,u⟩ ht he
      have hNu := norm_of_mem_sph ht.2
      have hB : x+s • u ∈ B := hBmap (by simp [ClB, dist_eq_norm, hNu])
      have hD : dist (x+s • u) x = s := by
        simp [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hNu]
      have hI := (hBL _ hB x hx).1
      rw [hD] at hI
      change g (x+s • u) - (g x + (1-t) • (y-g x)) = 0 at he
      rw [sub_eq_zero.mp he, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1.2)] at hI
      have hbound : (1-t) * ‖y-g x‖ ≤ ‖y-g x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1.1])
      have hdy : L * ‖y-g x‖ < s := by
        have hyy : dist y (g x) < s/L := hy
        rw [dist_eq_norm] at hyy
        rw [mul_comm]
        exact (lt_div_iff₀ hL₀).mp hyy
      exact (not_lt_of_ge hI) ((mul_le_mul_of_nonneg_left hbound hL₀.le).trans_lt hdy)
    · intro u _
      dsimp [H₁,q]
      simp
    · intro u _
      simp [H₁]
  obtain ⟨z,a,A,ha,hza,hA⟩ := affineBall x s L hs hL g hBL
  let c := fun t : ℝ => x + t • (z-x)
  let R := fun t : ℝ => (1-t)*s + t*a
  let H₂ : ℝ × E n → E n := fun v => g (c v.1 + R v.1 • v.2) - g (c v.1)
  have hR (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < R t := by
    obtain ⟨ht₀,ht₁⟩ := ht
    rcases eq_or_lt_of_le ht₀ with rfl | hp
    · simpa [R] using hs
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) hs.le) (mul_pos hp ha)
  have hcmap (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : c t ∈ B := by
    have ht' : 0 ≤ t := ht.1
    simp only [B, Metric.mem_closedBall, c, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht']
    have hh : ‖z-x‖ ≤ s := by rw [← dist_eq_norm]; linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh
  have hRmap (v : ℝ × E n) (hv : v ∈ Icc (0:ℝ) 1 ×ˢ Sph n) :
      c v.1 + R v.1 • v.2 ∈ B := by
    have hNu := norm_of_mem_sph hv.2
    have hrr := hR _ hv.1
    have ht' : 0 ≤ v.1 := hv.1.1
    have hdt : dist (c v.1) x = v.1 * dist z x := by
      simp [c, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht']
    have hr' : dist (c v.1 + R v.1 • v.2) (c v.1) = R v.1 := by
      simp [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hrr, hNu]
    change dist (c v.1 + R v.1 • v.2) x ≤ s
    calc
      _ ≤ _ := dist_triangle _ (c v.1) _
      _ = R v.1 + v.1 * dist z x := by rw [hr', hdt]
      _ ≤ s := by
        have hrr' := mul_le_mul_of_nonneg_left hza.le ht'
        dsimp [R]
        nlinarith only [hrr']
  have hF₂ : Fills (normalize ∘ (fun u => g (z+a • u) - g z)) := by
    apply fills_normalized_homotopy H₂ ?_ ?_ ?_ ?_ hF₁
    · have hleft : Continuous (fun v : ℝ × E n => c v.1 + R v.1 • v.2) := by dsimp [c,R]; fun_prop
      have hright : Continuous (fun v : ℝ × E n => c v.1) := by dsimp [c]; fun_prop
      exact (hc.comp hleft.continuousOn hRmap).sub
        (hc.comp hright.continuousOn (fun v hv => hcmap _ hv.1))
    · intro v hv he
      have hI := (hBL _ (hRmap v hv) _ (hcmap _ hv.1)).1
      change g (c v.1+R v.1 • v.2) - g (c v.1) = 0 at he
      rw [sub_eq_zero.mp he, dist_self, mul_zero, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (hR _ hv.1), norm_of_mem_sph hv.2, mul_one] at hI
      exact (not_lt_of_ge hI) (hR _ hv.1)
    · intro u _
      simp [H₂,c,R]
    · intro u _
      simp [H₂,c,R]
  let p := fun u : E n => a⁻¹ • (g (z+a • u) - g z)
  have hF₂' : Fills (normalize ∘ p) := fills_congr
    (fun u _ => (normalize_smul_pos (inv_pos.mpr ha) (g (z+a • u)-g z)).symm) hF₂
  let H₃ : ℝ × E n → E n := fun v => A v.2 + (1-v.1) • (p v.2 - A v.2)
  apply not_fills_linear nr A
  apply fills_normalized_homotopy H₃ ?_ ?_ ?_ ?_ hF₂'
  · have hpc : ContinuousOn p (Sph n) := by
      have hmap : MapsTo (fun u : E n => z+a • u) (Sph n) B := by
        intro u hu
        simpa [c, R] using hRmap (1,u) ⟨⟨zero_le_one,le_rfl⟩,hu⟩
      have hpc₀ : ContinuousOn (fun u : E n => g (z+a • u) - g z) (Sph n) :=
        (hc.comp (by fun_prop) hmap).sub continuousOn_const
      exact hpc₀.const_smul a⁻¹
    have hpc' : ContinuousOn (fun v : ℝ × E n => p v.2) (Icc (0:ℝ) 1 ×ˢ Sph n) :=
      hpc.comp continuous_snd.continuousOn (fun _ hv => hv.2)
    apply (A.continuous.comp continuous_snd).continuousOn.add
    exact ((continuous_const.sub continuous_fst).continuousOn).smul
      (hpc'.sub (A.continuous.comp continuous_snd).continuousOn)
  · intro v hv he
    have hd := hA v.2 hv.2
    change dist (p v.2) (A v.2) < ‖A v.2‖ / 2 at hd
    rw [dist_eq_norm] at hd
    have hle : ‖(1-v.1) • (p v.2 - A v.2)‖ ≤ ‖p v.2 - A v.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv.1.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hv.1.1])
    change A v.2 + (1-v.1) • (p v.2 - A v.2) = 0 at he
    have hnorm : ‖A v.2‖ = ‖(1-v.1) • (p v.2 - A v.2)‖ := by
      simpa only [norm_neg] using congrArg norm (eq_neg_of_add_eq_zero_left he)
    linarith [norm_nonneg (p v.2 - A v.2)]
  · intro u _
    simp [H₃]
  · intro u _
    simp [H₃]


/-- A bi-Lipschitz image of an open set is open when the ball image estimate holds. -/
theorem isOpen_image_of_ballImage {n : ℕ} (hBall : BallImage n)
    {U : Set (E n)} {g : E n → E n} {L : ℝ} (hU : IsOpen U)
    (hL : 1 ≤ L) (hg : BL L U g) : IsOpen (g '' U) := by
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hU x hx
  have hCr : Metric.closedBall x (r/2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hB
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  refine ⟨(r/2)/L, div_pos (half_pos hr) hL₀, ?_⟩
  exact (hBall U g L hU hL hg x (r/2) (half_pos hr) hCr).trans
    (image_mono (Metric.ball_subset_closedBall.trans hCr))

/-- The same estimate on all balls gives surjectivity without a separate
closed-image argument. -/
theorem surjective_of_ballImage {n : ℕ} (hBall : BallImage n)
    {g : E n → E n} {L : ℝ} (hL : 1 ≤ L) (hg : BL L univ g) :
    Function.Surjective g := by
  intro y
  let r := L * dist y (g 0) + 1
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := add_pos_of_nonneg_of_pos (mul_nonneg hL₀.le dist_nonneg) zero_lt_one
  have hy : y ∈ Metric.ball (g 0) (r/L) := by
    apply (lt_div_iff₀ hL₀).mpr
    rw [mul_comm]
    exact lt_add_of_pos_right _ zero_lt_one
  obtain ⟨x, _, hx⟩ := hBall univ g L isOpen_univ hL hg 0 r hr (subset_univ _) hy
  exact ⟨x, hx⟩

end BiLipschitzExtension
end

module

public import MaximalControlled
public import StripLocal

@[expose] public section

/-! Coordinates of the strip (§8): the plane of a face together with a height, and
the compactness lemma which turns strict shortness on a compact set into a
Lipschitz constant less than one on a neighbourhood. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace
namespace PL

section Soft
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A linear map which shortens every nonzero vector has norm less than one. -/
theorem opNorm_lt_one_of_strict (L : E →L[ℝ] F) (h : ∀ z, z ≠ 0 → ‖L z‖ < ‖z‖) : ‖L‖ < 1 := by
  rcases (sphere (0:E) 1).eq_empty_or_nonempty with h0 | hne
  · have h1 : ‖L‖ ≤ 0 := by
      refine L.opNorm_le_bound le_rfl fun z => ?_
      by_cases hz : z = 0
      · simp [hz]
      · exfalso
        have : ‖z‖⁻¹ • z ∈ sphere (0:E) 1 := by
          rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
        rw [h0] at this; exact this
    linarith
  · obtain ⟨z₀,hz₀,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hne L.continuous.norm.continuousOn
    have hn : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀
    have h1 : ‖L z₀‖ < 1 := by
      rw [← hn]; exact h z₀ (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
    refine lt_of_le_of_lt (L.opNorm_le_bound (norm_nonneg (L z₀)) fun z => ?_) h1
    by_cases hz : z = 0
    · simp [hz]
    · have hz' := norm_pos_iff.mpr hz
      have h2 : ‖z‖⁻¹ • z ∈ sphere (0:E) 1 := by
        rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hz'.ne']
      have h3 : ‖L (‖z‖⁻¹ • z)‖ ≤ ‖L z₀‖ := hmax h2
      rw [map_smul,norm_smul,norm_inv,norm_norm,inv_mul_le_iff₀ hz'] at h3
      linarith

/-- Strict shortness on a compact set spreads to a neighbourhood. -/
theorem short_near_compact {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) {f : E → F}
    (hf : ContDiffOn ℝ 1 f O) (h1 : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ‖f x-f y‖ < ‖x-y‖)
    (h2 : ∀ x ∈ K, ∀ z, z ≠ 0 → ‖fderiv ℝ f x z‖ < ‖z‖) :
    ∃ O' : Set E, IsOpen O' ∧ K ⊆ O' ∧ O' ⊆ O ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x ∈ O', ∀ y ∈ O', ‖f x-f y‖ ≤ c*‖x-y‖ := by
  by_contra hcon
  have hsub (j : ℕ) : ∃ x y, x ∈ thickening (1/((j:ℝ)+1)) K ∧ y ∈ thickening (1/((j:ℝ)+1)) K ∧
      x ∈ O ∧ y ∈ O ∧ (1-1/((j:ℝ)+1))*‖x-y‖ < ‖f x-f y‖ := by
    by_contra h
    apply hcon
    have hj : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
    have hj1 : 1/((j:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨thickening (1/((j:ℝ)+1)) K ∩ O,isOpen_thickening.inter hO,
      fun x hx => ⟨self_subset_thickening hj K hx,hKO hx⟩,inter_subset_right,1-1/((j:ℝ)+1),
      by linarith,by linarith,fun x hx y hy => ?_⟩
    by_contra hh
    exact h ⟨x,y,hx.1,hy.1,hx.2,hy.2,not_le.mp hh⟩
  choose x y hx hy hxO hyO hlt using hsub
  have h0 : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim (u : ℕ → E) (hu : ∀ j : ℕ, u j ∈ thickening (1/((j:ℝ)+1)) K) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ a ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => u (ψ (φ j))) atTop (𝓝 a) := by
    have hc : ∀ j, ∃ a ∈ K, dist (u j) a < 1/((j:ℝ)+1) := fun j => mem_thickening_iff.mp (hu j)
    choose a ha hd using hc
    obtain ⟨a₀,ha₀,φ,hφ,hl⟩ := hK.tendsto_subseq (fun j => ha (ψ j))
    refine ⟨a₀,ha₀,φ,hφ,?_⟩
    refine tendsto_of_tendsto_of_dist hl ?_
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_)
      (h0.comp (hψ.tendsto_atTop.comp hφ.tendsto_atTop))
    rw [dist_comm]; exact (hd _).le
  obtain ⟨a,ha,φ,hφ,hxa⟩ := hlim x hx id strictMono_id
  obtain ⟨b,hb,ψ,hψ,hyb⟩ := hlim y hy φ hφ
  have hxa' : Tendsto (fun j => x (φ (ψ j))) atTop (𝓝 a) := hxa.comp hψ.tendsto_atTop
  have hidx : Tendsto (fun j => φ (ψ j)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hfc (c : E) (hc : c ∈ K) : ContinuousAt f c := hf.continuousOn.continuousAt (hO.mem_nhds (hKO hc))
  have hc1 : Tendsto (fun j => 1-1/((φ (ψ j):ℝ)+1)) atTop (𝓝 1) := by
    have := (h0.comp hidx).const_sub 1
    rwa [sub_zero] at this
  by_cases hab : a = b
  · subst hab
    have hd := hf.contDiffAt (hO.mem_nhds (hKO ha))
    have hs := hd.hasStrictFDerivAt_fderiv (by norm_num)
    have hL := opNorm_lt_one_of_strict _ (h2 a ha)
    set L := fderiv ℝ f a
    have hev : ∀ᶠ p : E × E in 𝓝 (a,a), ‖f p.1-f p.2-L (p.1-p.2)‖ ≤ (1-‖L‖)/2*‖p.1-p.2‖ :=
      hs.isLittleO.def (by linarith)
    have h3 := (hxa'.prodMk_nhds hyb).eventually hev
    have h4 : ∀ᶠ j in atTop, (1+‖L‖)/2 < 1-1/((φ (ψ j):ℝ)+1) := hc1.eventually_const_lt (by linarith)
    obtain ⟨j,h5,h6⟩ := (h3.and h4).exists
    have h7 := hlt (φ (ψ j))
    set u := x (φ (ψ j)); set w := y (φ (ψ j))
    have h8 : ‖f u-f w‖ ≤ (1+‖L‖)/2*‖u-w‖ := by
      have e : f u-f w = (f u-f w-L (u-w))+L (u-w) := by abel
      rw [e]
      have := L.le_opNorm (u-w)
      refine (norm_add_le _ _).trans ?_
      have h5' : ‖f u-f w-L (u-w)‖ ≤ (1-‖L‖)/2*‖u-w‖ := h5
      linarith
    have h9 := mul_le_mul_of_nonneg_right h6.le (norm_nonneg (u-w))
    linarith
  · have h3 : Tendsto (fun j => (1-1/((φ (ψ j):ℝ)+1))*‖x (φ (ψ j))-y (φ (ψ j))‖) atTop (𝓝 (1*‖a-b‖)) :=
      hc1.mul (hxa'.sub hyb).norm
    have h4 : Tendsto (fun j => ‖f (x (φ (ψ j)))-f (y (φ (ψ j)))‖) atTop (𝓝 ‖f a-f b‖) :=
      (((hfc a ha).tendsto.comp hxa').sub ((hfc b hb).tendsto.comp hyb)).norm
    have h5 := le_of_tendsto_of_tendsto' h3 h4 fun j => (hlt _).le
    rw [one_mul] at h5
    exact absurd (h1 a ha b hb hab) (not_lt.mpr h5)

end Soft

/-- Coordinates of the strip over a subspace: the subspace and a height. -/
structure StripCoord {n : ℕ} (d : ℕ) (W : Submodule ℝ (PL.𝔼 n)) where
  ν : PL.𝔼 d
  unit : ‖ν‖ = 1
  E : PL.𝔼 d →L[ℝ] PL.𝔼 n
  R : PL.𝔼 n →L[ℝ] PL.𝔼 d
  E_ν : E ν = 0
  E_mem : ∀ w, E w ∈ W
  E_norm : ∀ w, ⟪ν,w⟫ = 0 → ‖E w‖ = ‖w‖
  R_perp : ∀ z, ⟪ν,R z⟫ = 0
  E_R : ∀ z ∈ W, E (R z) = z

theorem exists_stripCoord {n d : ℕ} (W : Submodule ℝ (PL.𝔼 n)) (h : Module.finrank ℝ W+1 = d) :
    Nonempty (StripCoord d W) := by
  subst h
  have hex := exists_subspace_coordinates W
  obtain ⟨k,hk⟩ : ∃ k, k = Module.finrank ℝ W := ⟨_,rfl⟩
  rw [← hk] at hex ⊢
  obtain ⟨E₀,R₀,hE,_,hER,_⟩ := hex
  let tail : PL.𝔼 (k+1) →ₗ[ℝ] PL.𝔼 k :=
    { toFun := fun w => WithLp.toLp 2 fun i => w i.succ
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  let con : PL.𝔼 k →ₗ[ℝ] PL.𝔼 (k+1) :=
    { toFun := fun w => WithLp.toLp 2 (Fin.cons 0 w.ofLp)
      map_add' := fun x y => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  let ν : PL.𝔼 (k+1) := EuclideanSpace.single 0 1
  have hν (w : PL.𝔼 (k+1)) : ⟪ν,w⟫ = w 0 := by
    dsimp only [ν]; rw [EuclideanSpace.inner_single_left]; simp
  have htn (w : PL.𝔼 (k+1)) (hw : ⟪ν,w⟫ = 0) : ‖tail w‖ = ‖w‖ := by
    rw [hν] at hw
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_succ (n := k),hw]
    simp [tail]
  refine ⟨⟨ν,by simp [ν],E₀.toContinuousLinearMap.comp (LinearMap.toContinuousLinearMap tail),
    (LinearMap.toContinuousLinearMap con).comp R₀,?_,fun w => hE (tail w),fun w hw => ?_,fun z => ?_,
    fun z hz => ?_⟩⟩
  · change E₀ (tail ν) = 0
    have : tail ν = 0 := by ext i; simp [tail,ν,Fin.succ_ne_zero]
    rw [this,map_zero]
  · change ‖E₀ (tail w)‖ = _
    rw [E₀.norm_map,htn w hw]
  · change ⟪ν,con (R₀ z)⟫ = 0
    rw [hν]; simp [con]
  · change E₀ (tail (con (R₀ z))) = z
    have : tail (con (R₀ z)) = R₀ z := by ext i; simp [tail,con]
    rw [this,hER z hz]

namespace StripCoord
variable {n d : ℕ} {W : Submodule ℝ (PL.𝔼 n)} (C : StripCoord d W)

theorem E_proj (w : PL.𝔼 d) : C.E (w-⟪C.ν,w⟫ • C.ν) = C.E w := by
  rw [map_sub,map_smul,C.E_ν,smul_zero,sub_zero]

theorem perp_proj (w : PL.𝔼 d) : ⟪C.ν,w-⟪C.ν,w⟫ • C.ν⟫ = 0 := by
  rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,C.unit]; ring

theorem norm_sq (w : PL.𝔼 d) : ‖w‖^2 = ‖C.E w‖^2+⟪C.ν,w⟫^2 := by
  rw [← C.E_proj,C.E_norm _ (C.perp_proj w),norm_sub_sq_real,inner_smul_right,real_inner_comm,
    norm_smul,C.unit,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem E_le (w : PL.𝔼 d) : ‖C.E w‖ ≤ ‖w‖ := by
  have h := C.norm_sq w
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ⟪C.ν,w⟫]) (norm_nonneg _)

theorem inner_E (w w' : PL.𝔼 d) : ⟪C.E w,C.E w'⟫ = ⟪w,w'⟫-⟪C.ν,w⟫*⟪C.ν,w'⟫ := by
  have h := C.norm_sq (w+w')
  rw [map_add,norm_add_sq_real,norm_add_sq_real,inner_add_right] at h
  have h1 := C.norm_sq w
  have h2 := C.norm_sq w'
  nlinarith

theorem ext' {w w' : PL.𝔼 d} (h1 : C.E w = C.E w') (h2 : ⟪C.ν,w⟫ = ⟪C.ν,w'⟫) : w = w' := by
  have h := C.norm_sq (w-w')
  rw [map_sub,h1,sub_self,norm_zero,inner_sub_right,h2,sub_self] at h
  have h3 : ‖w-w'‖ = 0 := by
    have : ‖w-w'‖^2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

theorem R_E (w : PL.𝔼 d) : C.R (C.E w) = w-⟪C.ν,w⟫ • C.ν :=
  C.ext' (by rw [C.E_R _ (C.E_mem w),C.E_proj]) (by rw [C.R_perp,C.perp_proj])

theorem norm_R {z : PL.𝔼 n} (hz : z ∈ W) : ‖C.R z‖ = ‖z‖ := by
  rw [← C.E_norm _ (C.R_perp z),C.E_R z hz]

/-- The point with foot `s` and height `r`; `o` is the origin of the plane. -/
def pt (o s : PL.𝔼 n) (r : ℝ) : PL.𝔼 d := C.R (s-o)+r • C.ν

/-- The foot of a point of the strip. -/
def ft (o : PL.𝔼 n) (w : PL.𝔼 d) : PL.𝔼 n := o+C.E w

variable {o : PL.𝔼 n}

theorem ft_pt {s : PL.𝔼 n} (hs : s-o ∈ W) (r : ℝ) : C.ft o (C.pt o s r) = s := by
  unfold ft pt
  rw [map_add,map_smul,C.E_ν,smul_zero,add_zero,C.E_R _ hs]; abel

theorem height_pt (s : PL.𝔼 n) (r : ℝ) : ⟪C.ν,C.pt o s r⟫ = r := by
  unfold pt
  rw [inner_add_right,C.R_perp,inner_smul_right,real_inner_self_eq_norm_sq,C.unit]; ring

theorem ft_mem (w : PL.𝔼 d) : C.ft o w-o ∈ W := by
  unfold ft; rw [add_sub_cancel_left]; exact C.E_mem w

theorem pt_ft (w : PL.𝔼 d) : C.pt o (C.ft o w) ⟪C.ν,w⟫ = w := by
  unfold pt ft
  rw [add_sub_cancel_left,C.R_E]; abel

theorem ft_sub (w w' : PL.𝔼 d) : C.ft o w-C.ft o w' = C.E (w-w') := by
  unfold ft; rw [map_sub]; abel

theorem dist_sq (w w' : PL.𝔼 d) :
    ‖w-w'‖^2 = ‖C.ft o w-C.ft o w'‖^2+(⟪C.ν,w⟫-⟪C.ν,w'⟫)^2 := by
  rw [C.ft_sub,← inner_sub_right]; exact C.norm_sq _

theorem ft_continuous : Continuous (C.ft o) := continuous_const.add C.E.continuous

theorem hasFDerivAt_ft (w : PL.𝔼 d) : HasFDerivAt (C.ft o) C.E w := C.E.hasFDerivAt.const_add o

theorem ft_contDiff {k : WithTop ℕ∞} : ContDiff ℝ k (C.ft o) := contDiff_const.add C.E.contDiff

theorem pt_continuous : Continuous fun z : PL.𝔼 n × ℝ => C.pt o z.1 z.2 := by
  unfold pt
  exact (C.R.continuous.comp (continuous_fst.sub continuous_const)).add
    (continuous_snd.smul continuous_const)

end StripCoord
end PL

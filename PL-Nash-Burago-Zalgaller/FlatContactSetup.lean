module

public import FlatListFrame
public import ContactDomainOverlap

@[expose] public section

/-! The complete constraint data of the flat lemma, built from exact
contacts on a compact set. Constraints are indexed by lists of marks
with a nonempty contact locus. -/

noncomputable section
open Matrix Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace PL

/-- Intrinsic data at a maximal face: a strictly short map, its compact
admissible set and the exact contact conditions there. -/
structure FlatContactData (k N : ℕ) (ι : Type) [Fintype ι] where
  p : ι → PL.𝔼 k
  q : ι → PL.𝔼 N
  F : PL.𝔼 k → PL.𝔼 N
  Ω : Set (PL.𝔼 k)
  A : Set (PL.𝔼 k)
  c : ℝ
  η : ℝ
  ζ : ℝ
  m : ℕ
  isOpen : IsOpen Ω
  compact : IsCompact A
  sub : A ⊆ Ω
  smooth : ContDiffOn ℝ 2 F Ω
  c_nonneg : 0 ≤ c
  c_lt : c < 1
  short : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (F x) (F y) ≤ c*dist x y
  imm : ∀ x ∈ Ω, Function.Injective (fderiv ℝ F x)
  ζ_nonneg : 0 ≤ ζ
  η_nonneg : 0 ≤ η
  defect : ∀ y ∈ A, ∀ v, ‖v‖^2-‖fderiv ℝ F y v‖^2 ≤ ζ^2*‖v‖^2
  rigid : ∀ y ∈ A, ∀ i j, ‖F y-q i‖ = ‖y-p i‖ → ‖F y-q j‖ = ‖y-p j‖ →
    ‖p i-p j‖ = ‖q i-q j‖
  functional : ∀ y ∈ A, ∃ ell : PL.𝔼 k →ₗ[ℝ] ℝ, ∀ i, ‖F y-q i‖ = ‖y-p i‖ → ell (p i-y) = 1
  card : ∀ y ∈ A, {i | ‖F y-q i‖ = ‖y-p i‖}.ncard ≤ m
  contact : ∀ y ∈ A, ∀ I : Finset ι, I.Nonempty → (∀ i ∈ I, ‖F y-q i‖ = ‖y-p i‖) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 k) (V : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
      LinearMap.range L.toLinearMap = Submodule.span ℝ {u : PL.𝔼 k | ∃ i ∈ I, u = p i-y} →
      (∀ i ∈ I, ∀ u, L u = p i-y → V u = q i-F y) →
      DiffContactCond η (fderiv ℝ F y) L V

namespace FlatContactData
variable {k N : ℕ} {ι : Type} [Fintype ι] (X : FlatContactData k N ι)

def locus (I : Finset ι) : Set (PL.𝔼 k) :=
  {y ∈ X.A | ∀ i ∈ I, ‖X.F y-X.q i‖ = ‖y-X.p i‖}

theorem F_continuousOn : ContinuousOn X.F X.Ω := X.smooth.continuousOn

theorem locus_compact (I : Finset ι) : IsCompact (X.locus I) := by
  have hc := X.F_continuousOn.mono X.sub
  have h : X.locus I = X.A ∩ ⋂ i ∈ I, {y ∈ X.A | ‖X.F y-X.q i‖ = ‖y-X.p i‖} := by
    ext y
    simp only [locus,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun h => ⟨h.1,fun i hi => ⟨h.1,h.2 i hi⟩⟩,fun h => ⟨h.1,fun i hi => (h.2 i hi).2⟩⟩
  rw [h]
  apply X.compact.inter_right
  apply isClosed_biInter
  intro i _
  exact X.compact.isClosed.isClosed_eq ((hc.sub continuousOn_const).norm)
    ((continuousOn_id.sub continuousOn_const).norm)

theorem fderiv_continuousOn : ContinuousOn (fderiv ℝ X.F) X.Ω :=
  X.smooth.continuousOn_fderiv_of_isOpen X.isOpen (by norm_num)

theorem fderiv_norm {x : PL.𝔼 k} (hx : x ∈ X.Ω) (v : PL.𝔼 k) :
    ‖fderiv ℝ X.F x v‖ ≤ X.c*‖v‖ := by
  have hLip : LipschitzOnWith (⟨X.c,X.c_nonneg⟩ : NNReal) X.F X.Ω :=
    LipschitzOnWith.of_dist_le_mul X.short
  have hn : ‖fderiv ℝ X.F x‖ ≤ X.c :=
    norm_fderiv_le_of_lipschitzOn ℝ (X.isOpen.mem_nhds hx) hLip
  exact ((fderiv ℝ X.F x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

abbrev Index := {I : Finset ι // I.Nonempty ∧ (X.locus I).Nonempty}

/-- Everything required by the flat lemma near the admissible set. -/
structure Setup (θ : ℝ) where
  O : Set (PL.𝔼 k)
  isOpen : IsOpen O
  sub : X.A ⊆ O
  sub' : O ⊆ X.Ω
  P : PL.𝔼 k → PolarData k N
  derivative : ∀ x ∈ O, ∀ v, fderiv ℝ X.F x v = (P x).J.toEuclideanLin ((P x).S.toEuclideanLin v)
  T_le : ∀ x, ∀ v : PL.𝔼 k, ‖(P x).T.toEuclideanLin v‖ ≤ 2*θ*‖v‖
  h : ℝ
  h_pos : 0 < h
  T_lower : ∀ x ∈ O, ∀ v : PL.𝔼 k, h*‖v‖ ≤ ‖(P x).T.toEuclideanLin v‖
  frame : ∀ a : X.Index, ListFrame X.p X.q a.val
  dom : X.Index → Set (PL.𝔼 k)
  closed : ∀ a, IsClosed (dom a)
  near : ∀ a, ∀ y ∈ X.locus a.val, dom a ∈ 𝓝 y
  outside : ∀ a, ∀ y ∈ X.locus a.val, X.p (frame a).i₀-y ∉ (frame a).S
  constr : ∀ (a : X.Index) (x : PL.𝔼 k), ConstraintData (P x) (frame a).rank
  constr_eq : ∀ a, ∀ x ∈ dom a, (constr a x).L = (frame a).L x ∧
    (constr a x).V = (frame a).V (X.F x) ∧ (constr a x).γ ≤ 4*θ
  continuous : ∀ a, ContinuousOn (frame a).L (dom a) ∧
    ContinuousOn (fun x => (frame a).V (X.F x)) (dom a)
  rank_le : ∀ a, 1 ≤ (frame a).rank ∧ (frame a).rank ≤ k
  overlap : ∀ x ∈ O, {a | x ∈ dom a}.ncard ≤ 2^X.m

set_option maxHeartbeats 2000000 in
theorem exists_setup (hle : k ≤ N) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4)
    (hζ : X.ζ < θ) (hη : X.η < θ) : Nonempty (X.Setup θ) := by
  classical
  have hθ2 : 2*θ < 1 := by linarith
  have hdca (y : PL.𝔼 k) (hy : y ∈ X.Ω) : ContinuousAt (fderiv ℝ X.F) y :=
    X.fderiv_continuousOn.continuousAt (X.isOpen.mem_nhds hy)
  have hFca (y : PL.𝔼 k) (hy : y ∈ X.Ω) : ContinuousAt X.F y :=
    X.F_continuousOn.continuousAt (X.isOpen.mem_nhds hy)
  obtain ⟨O₁,hO₁,hAO₁,hdef₁⟩ := sphere_tube X.A
    (fun y (u : PL.𝔼 k) => θ^2-(1-‖fderiv ℝ X.F y u‖^2)) (by
      intro y hy u hu
      refine ⟨?_,?_⟩
      · have h : ContinuousAt (fun z : PL.𝔼 k × PL.𝔼 k => fderiv ℝ X.F z.1 z.2) (y,u) :=
          (ContinuousAt.comp (f := Prod.fst) (hdca y (X.sub hy)) continuousAt_fst).clm_apply
            continuousAt_snd
        exact continuousAt_const.sub (continuousAt_const.sub (h.norm.pow 2))
      · have h := X.defect y hy u
        rw [mem_sphere_zero_iff_norm.mp hu] at h
        nlinarith [X.ζ_nonneg])
  let G := X.Ω ∩ O₁
  have hG : IsOpen G := X.isOpen.inter hO₁
  have hAG : X.A ⊆ G := subset_inter X.sub hAO₁
  have hdefG (x : PL.𝔼 k) (hx : x ∈ G) (v : PL.𝔼 k) :
      ‖v‖^2-‖fderiv ℝ X.F x v‖^2 ≤ θ^2*‖v‖^2 := by
    by_cases hv : v = 0
    · simp [hv]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hs := hdef₁ x hx.2 (‖v‖⁻¹ • v) (by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn])
    rw [map_smul,norm_smul,norm_inv,norm_norm,mul_pow] at hs
    have hh := mul_pos (sq_pos_of_ne_zero hn) hs
    have he : ‖v‖^2*(θ^2-(1-(‖v‖⁻¹)^2*‖fderiv ℝ X.F x v‖^2)) =
        θ^2*‖v‖^2-(‖v‖^2-‖fderiv ℝ X.F x v‖^2) := by field_simp
    rw [he] at hh
    linarith
  -- polar data
  obtain ⟨P₀,hP₀⟩ := polar_default (n := k) hle θ hθ (by linarith)
  have hpol (x : PL.𝔼 k) : ∃ P : PolarData k N,
      (x ∈ G → ∀ v, fderiv ℝ X.F x v = P.J.toEuclideanLin (P.S.toEuclideanLin v)) ∧
      ∀ v : PL.𝔼 k, ‖P.T.toEuclideanLin v‖ ≤ 2*θ*‖v‖ := by
    by_cases hx : x ∈ G
    · obtain ⟨P,hP⟩ := polar_of_strict (fderiv ℝ X.F x) (X.imm x hx.1) (fun v hv =>
        (X.fderiv_norm hx.1 v).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) X.c_lt))
      refine ⟨P,fun _ => hP,polar_T_bound_of_metric P θ hθ.le ?_⟩
      intro v
      have h := hdefG x hx v
      rw [hP,show ‖P.J.toEuclideanLin (P.S.toEuclideanLin v)‖ = ‖P.S.toEuclideanLin v‖ from
        (matrix_isometricLinear P.J P.hJ).norm_map _] at h
      exact h
    · exact ⟨P₀,fun h => (hx h).elim,hP₀⟩
  choose P hPd hPT using hpol
  have hs : 0 < (1-X.c^2)/2 := by nlinarith [X.c_nonneg,X.c_lt]
  let h := Real.sqrt ((1-X.c^2)/2)
  have hh : 0 < h := Real.sqrt_pos.mpr hs
  have hlow (x : PL.𝔼 k) (hx : x ∈ G) (v : PL.𝔼 k) : h*‖v‖ ≤ ‖(P x).T.toEuclideanLin v‖ := by
    have hd := polar_defect_comparison (P x) v
    have hn := pow_le_pow_left₀ (norm_nonneg _) (X.fderiv_norm hx.1 v) 2
    rw [hPd x hx,show ‖(P x).J.toEuclideanLin ((P x).S.toEuclideanLin v)‖ =
      ‖(P x).S.toEuclideanLin v‖ from
        (matrix_isometricLinear (P x).J (P x).hJ).norm_map _,mul_pow] at hn
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,Real.sq_sqrt hs.le]
    nlinarith [hd.2.1,hd.2.2]
  -- frames
  have hframe (a : X.Index) : Nonempty (ListFrame X.p X.q a.val) := by
    obtain ⟨y,hy⟩ := a.property.2
    exact ListFrame.exists_of_rigid a.property.1
      (fun i hi j hj => X.rigid y hy.1 i j (hy.2 i hi) (hy.2 j hj))
  let f (a : X.Index) := (hframe a).some
  have hout (a : X.Index) (y : PL.𝔼 k) (hy : y ∈ X.locus a.val) : X.p (f a).i₀-y ∉ (f a).S := by
    obtain ⟨ell,hell⟩ := X.functional y hy.1
    exact (f a).not_mem_of_functional y ell (fun i hi => hell i (hy.2 i hi))
  have houtV (a : X.Index) (y : PL.𝔼 k) (hy : y ∈ X.locus a.val) :
      X.q (f a).i₀-X.F y ∉ LinearMap.range (f a).T.toLinearMap :=
    (f a).target_not_mem y (X.F y) (hout a y hy) hy.2
  -- good neighborhoods of the loci
  have hgood (a : X.Index) : ∃ W : Set (PL.𝔼 k), IsOpen W ∧ X.locus a.val ⊆ W ∧ W ⊆ G ∧
      ∀ x ∈ W, X.p (f a).i₀-x ∉ (f a).S ∧
        X.q (f a).i₀-X.F x ∉ LinearMap.range (f a).T.toLinearMap ∧
        ∀ u ∈ sphere (0 : PL.𝔼 (f a).rank) 1,
          ‖((f a).V (X.F x)).toEuclideanLin u-fderiv ℝ X.F x (((f a).L x).toEuclideanLin u)‖^2 <
            θ^2*(1-‖fderiv ℝ X.F x (((f a).L x).toEuclideanLin u)‖^2) := by
    have happly (b : ℕ) : Continuous (fun z : Matrix (Fin b) (Fin (f a).rank) ℝ × PL.𝔼 (f a).rank =>
        z.1.toEuclideanLin z.2) := by
      have he : (fun z : Matrix (Fin b) (Fin (f a).rank) ℝ × PL.𝔼 (f a).rank =>
          z.1.toEuclideanLin z.2) = fun z => WithLp.toLp 2 (z.1.mulVec z.2.ofLp) := by
        funext z; exact Matrix.toLpLin_apply _ _ _ _
      rw [he]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
    obtain ⟨W₁,hW₁,hCW₁,htube⟩ := sphere_tube (X.locus a.val)
      (fun y (u : PL.𝔼 (f a).rank) =>
        θ^2*(1-‖fderiv ℝ X.F y (((f a).L y).toEuclideanLin u)‖^2)-
        ‖((f a).V (X.F y)).toEuclideanLin u-fderiv ℝ X.F y (((f a).L y).toEuclideanLin u)‖^2) (by
        intro y hy u hu
        have hyΩ := X.sub hy.1
        have hL : ContinuousAt (fun z : PL.𝔼 k × PL.𝔼 (f a).rank =>
            ((f a).L z.1).toEuclideanLin z.2) (y,u) := by
          have h0 : ContinuousAt (fun x => (f a).L x) y := (f a).L_continuousAt y (hout a y hy)
          have h0' : ContinuousAt (fun z : PL.𝔼 k × PL.𝔼 (f a).rank => (f a).L z.1) (y,u) :=
            h0.tendsto.comp (continuous_fst.tendsto (y,u))
          exact ContinuousAt.comp (f := fun z : PL.𝔼 k × PL.𝔼 (f a).rank => ((f a).L z.1,z.2))
            (happly k).continuousAt
            (h0'.prodMk continuousAt_snd)
        have hV : ContinuousAt (fun z : PL.𝔼 k × PL.𝔼 (f a).rank =>
            ((f a).V (X.F z.1)).toEuclideanLin z.2) (y,u) := by
          have h1 : ContinuousAt (fun x => (f a).V (X.F x)) y :=
            ContinuousAt.comp (f := X.F) ((f a).V_continuousAt _ (houtV a y hy)) (hFca y hyΩ)
          have h1' : ContinuousAt (fun z : PL.𝔼 k × PL.𝔼 (f a).rank => (f a).V (X.F z.1)) (y,u) :=
            h1.tendsto.comp (continuous_fst.tendsto (y,u))
          exact ContinuousAt.comp (f := fun z : PL.𝔼 k × PL.𝔼 (f a).rank => ((f a).V (X.F z.1),z.2))
            (happly N).continuousAt
            (h1'.prodMk continuousAt_snd)
        have hD : ContinuousAt (fun z : PL.𝔼 k × PL.𝔼 (f a).rank =>
            fderiv ℝ X.F z.1 (((f a).L z.1).toEuclideanLin z.2)) (y,u) :=
          (ContinuousAt.comp (f := Prod.fst) (hdca y hyΩ) continuousAt_fst).clm_apply hL
        refine ⟨(continuousAt_const.mul (continuousAt_const.sub (hD.norm.pow 2))).sub
          ((hV.sub hD).norm.pow 2),?_⟩
        obtain ⟨v,hv,hv',hspan,hrange⟩ := (f a).coords y (X.F y) (hout a y hy) hy.2
        let L := matrix_isometricLinear _ ((f a).L_gram y (hout a y hy))
        let V := matrix_isometricLinear _ ((f a).V_gram _ (houtV a y hy))
        have hc := X.contact y hy.1 a.val a.property.1 hy.2 _ L V hrange (by
          intro i hi w hw
          have : w = v ⟨i,hi⟩ := L.injective (hw.trans (hv ⟨i,hi⟩).symm)
          rw [this]
          exact hv' ⟨i,hi⟩)
        have hb := hc.slope_bound u
        have hn := X.fderiv_norm hyΩ (L u)
        rw [L.norm_map,mem_sphere_zero_iff_norm.mp hu,mul_one] at hn
        rw [mem_sphere_zero_iff_norm.mp hu] at hb
        have hpos : 0 < 1-‖fderiv ℝ X.F y (L u)‖^2 := by
          nlinarith [norm_nonneg (fderiv ℝ X.F y (L u)),X.c_lt]
        have hsq : X.η^2 < θ^2 := pow_lt_pow_left₀ hη X.η_nonneg (by norm_num)
        change 0 < θ^2*(1-‖fderiv ℝ X.F y (L u)‖^2)-‖V u-fderiv ℝ X.F y (L u)‖^2
        nlinarith [mul_pos (sub_pos.mpr hsq) hpos])
    let S₁ : Set (PL.𝔼 k) := {x | X.p (f a).i₀-x ∉ (f a).S}
    have hS₁ : IsOpen S₁ :=
      ((f a).S.isClosed_of_finiteDimensional.isOpen_compl).preimage (by fun_prop)
    let R₁ : Set (PL.𝔼 k) := X.Ω ∩ (fun x => X.q (f a).i₀-X.F x) ⁻¹'
      (LinearMap.range (f a).T.toLinearMap : Set (PL.𝔼 N))ᶜ
    have hR₁ : IsOpen R₁ := (continuousOn_const.sub X.F_continuousOn).isOpen_inter_preimage X.isOpen
      (LinearMap.range (f a).T.toLinearMap).isClosed_of_finiteDimensional.isOpen_compl
    refine ⟨W₁ ∩ S₁ ∩ R₁ ∩ G,((hW₁.inter hS₁).inter hR₁).inter hG,?_,inter_subset_right,?_⟩
    · intro y hy
      exact ⟨⟨⟨hCW₁ hy,hout a y hy⟩,X.sub hy.1,houtV a y hy⟩,hAG hy.1⟩
    · intro x hx
      refine ⟨hx.1.1.2,hx.1.2.2,fun u hu => ?_⟩
      exact sub_pos.mp (htube x hx.1.1.1 u hu)
  choose W hW hCW hWG hWg using hgood
  obtain ⟨r₀,hr₀,hov⟩ := compact_contact_loci_thickening X.A X.compact
    (fun a : X.Index => X.locus a.val) (fun a => X.locus_compact a.val)
  have hrad (a : X.Index) : ∃ r > 0, cthickening r (X.locus a.val) ⊆ W a :=
    (X.locus_compact a.val).exists_cthickening_subset_open (hW a) (hCW a)
  choose r hr hrW using hrad
  obtain ⟨s,hspos,hs₀,hsr⟩ : ∃ s > 0, s ≤ r₀ ∧ ∀ a, s ≤ r a := by
    have he : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ r₀ ∧ ∀ a, s ≤ r a := by
      apply Eventually.and
      · exact (Iic_mem_nhds hr₀ |> mem_nhdsWithin_of_mem_nhds)
      · exact eventually_all.mpr fun a => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hr a))
    obtain ⟨s,hs,hsp⟩ := (he.and self_mem_nhdsWithin).exists
    exact ⟨s,hsp,hs⟩
  let dom (a : X.Index) := cthickening s (X.locus a.val)
  have hdomW (a) : dom a ⊆ W a := (cthickening_mono (hsr a) _).trans (hrW a)
  have hconstr (a : X.Index) (x : PL.𝔼 k) : ∃ R : ConstraintData (P x) (f a).rank,
      x ∈ dom a → R.L = (f a).L x ∧ R.V = (f a).V (X.F x) ∧ R.γ ≤ 4*θ := by
    by_cases hx : x ∈ dom a
    · have hxW := hdomW a hx
      have hxG := hWG a hxW
      obtain ⟨h1,h2,h3⟩ := hWg a x hxW
      let L := matrix_isometricLinear _ ((f a).L_gram x h1)
      let V := matrix_isometricLinear _ ((f a).V_gram _ h2)
      let D := fderiv ℝ X.F x
      have hc : DiffContactCond θ D L V := by
        refine ⟨fun u => ?_,fun u hu => ?_,?_⟩
        · have hd := hdefG x hxG (L u)
          rwa [L.norm_map] at hd
        · have hd := X.fderiv_norm hxG.1 (L u)
          rw [L.norm_map] at hd
          exact hd.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hu) X.c_lt)
        · exact sq_bound_of_sphere (V.toLinearMap-D.toLinearMap ∘ₗ L.toLinearMap)
            (D.toLinearMap ∘ₗ L.toLinearMap) (θ^2) (fun u hu => (h3 u hu).le)
      obtain ⟨R,hRL,hRV,hRγ⟩ := constraint_of_diffContact (P x) θ (2*θ) hθ.le (by linarith) hθ2
        (hPT x) _ ((f a).L_gram x h1) _ ((f a).V_gram _ h2) D (hPd x hxG) hc
      exact ⟨R,fun _ => ⟨hRL,hRV,by rw [hRγ]; linarith⟩⟩
    · have hrk : (f a).rank ≤ k := by
        obtain ⟨y,hy⟩ := a.property.2
        exact ((f a).rank_le y (hout a y hy)).2
      obtain ⟨R⟩ := constraint_default (P x) hrk (2*θ) (by linarith) hθ2 (hPT x)
      exact ⟨R,fun h => (hx h).elim⟩
  choose constr hconstr' using hconstr
  refine ⟨⟨G ∩ thickening s X.A,hG.inter isOpen_thickening,
    subset_inter hAG (self_subset_thickening hspos _),fun x hx => hx.1.1,P,
    fun x hx => hPd x hx.1,hPT,h,hh,fun x hx => hlow x hx.1,f,dom,
    fun a => isClosed_cthickening,?_,hout,constr,hconstr',?_,?_,?_⟩⟩
  · intro a y hy
    exact mem_of_superset (closedBall_mem_nhds y hspos)
      (closedBall_subset_cthickening hy s)
  · intro a
    constructor
    · intro x hx
      exact ((f a).L_continuousAt x (hWg a x (hdomW a hx)).1).continuousWithinAt
    · intro x hx
      have hxW := hdomW a hx
      exact (ContinuousAt.comp (f := X.F) ((f a).V_continuousAt _ (hWg a x hxW).2.1)
        (hFca x (hWG a hxW).1)).continuousWithinAt
  · intro a
    obtain ⟨y,hy⟩ := a.property.2
    exact (f a).rank_le y (hout a y hy)
  · intro x hx
    have hxr : x ∈ cthickening r₀ X.A :=
      cthickening_mono hs₀ _ (thickening_subset_cthickening _ _ hx.2)
    obtain ⟨z,hz,hzC⟩ := hov x hxr
    let S : Finset ι := Finset.univ.filter fun i => ‖X.F z-X.q i‖ = ‖z-X.p i‖
    have hS : S.card ≤ X.m := by
      have hh := X.card z hz
      rwa [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred] at hh
    have hinj : InjOn (fun a : X.Index => a.val) {a | x ∈ dom a} :=
      fun a _ b _ h => Subtype.ext h
    rw [← hinj.ncard_image]
    calc
      _ ≤ ((S.powerset : Finset (Finset ι)) : Set (Finset ι)).ncard := by
        apply ncard_le_ncard _ (Finset.finite_toSet _)
        rintro _ ⟨a,ha,rfl⟩
        have hh := hzC a (cthickening_mono hs₀ _ ha)
        apply Finset.mem_coe.mpr
        exact Finset.mem_powerset.mpr fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2 i hi⟩
      _ = 2^S.card := by rw [ncard_coe_finset,Finset.card_powerset]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS

end FlatContactData
end PL

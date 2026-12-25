module

public import StripRel
public import JoinedFaceCommit

@[expose] public section

/-! The affine pieces of the joined map near `t₀` (§10, "bad pieces"). On a
piece either an old active mark is exact, or it is missed by a fixed amount
which does not depend on the mesh. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL

theorem AffineMap.sub_apply_linear {n N : ℕ} (B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N) (x y : PL.𝔼 n) :
    B x-B y = B.linear (x-y) := by
  rw [← vsub_eq_sub x y,AffineMap.linearMap_vsub,vsub_eq_sub]

theorem AffineMap.norm_linear_of_isometry {n N : ℕ} {B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N} (hB : Isometry B)
    (v : PL.𝔼 n) : ‖B.linear v‖ = ‖v‖ := by
  have h := hB.dist_eq v 0
  rw [dist_eq_norm,dist_eq_norm,AffineMap.sub_apply_linear,sub_zero] at h
  exact h

/-- A finite closed convex cover on which a map is affine and isometric. -/
structure FoldCover {n N : ℕ} (P : PL.𝔼 n → PL.𝔼 N) (K : Set (PL.𝔼 n)) where
  num : ℕ
  C : Fin num → Set (PL.𝔼 n)
  B : Fin num → (PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N)
  closed : ∀ m, IsClosed (C m)
  convex : ∀ m, Convex ℝ (C m)
  fat : ∀ m, (interior (C m)).Nonempty
  sub : ∀ m, C m ⊆ K
  isom : ∀ m, Isometry (B m)
  formula : ∀ m, ∀ x ∈ C m, P x = B m x
  cover : K ⊆ ⋃ m,C m

/-- Every piece is exact at the mark or misses it by at least `c`. -/
def FoldCover.Gap {n N : ℕ} {P : PL.𝔼 n → PL.𝔼 N} {K : Set (PL.𝔼 n)} (f : FoldCover P K) (c : ℝ)
    (p : PL.𝔼 n) (q : PL.𝔼 N) : Prop := ∀ m, f.B m p = q ∨ c ≤ ‖f.B m p-q‖

namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι] (Z : ContactCenter n N ι)

/-- Span of a list of marks seen from `t₀`. -/
def spanOf (I : Finset ι) : Submodule ℝ (PL.𝔼 n) :=
  Submodule.span ℝ (range fun j : I => Z.p j.val-Z.t₀)

theorem mem_spanOf {I : Finset ι} {v : PL.𝔼 n} :
    v ∈ Z.spanOf I ↔ ∃ c : ι → ℝ, (∀ j, j ∉ I → c j = 0) ∧ v = ∑ j, c j • (Z.p j-Z.t₀) := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
    refine ⟨fun j => if hj : j ∈ I then c ⟨j,hj⟩ else 0,fun j hj => dif_neg hj,?_⟩
    rw [← hc]
    have h1 : ∑ j, (if hj : j ∈ I then c ⟨j,hj⟩ else 0) • (Z.p j-Z.t₀) =
        ∑ j ∈ I, (if hj : j ∈ I then c ⟨j,hj⟩ else 0) • (Z.p j-Z.t₀) :=
      (Finset.sum_subset (Finset.subset_univ I) fun j _ hj => by rw [dif_neg hj,zero_smul]).symm
    rw [h1,← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun j _ => by rw [dif_pos j.property]
  · rintro ⟨c,hc,rfl⟩
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    · rw [hc j hj,zero_smul]; exact Submodule.zero_mem _

/-- Fixed distance of an active mark from the spans which do not contain it. -/
theorem exists_span_gap : ∃ c > 0, ∀ (i : ι) (I : Finset ι), Z.p i-Z.t₀ ∉ Z.spanOf I →
    ∀ v ∈ Z.spanOf I, c ≤ ‖Z.p i-Z.t₀-v‖ := by
  have h : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ (a : ι × Finset ι), Z.p a.1-Z.t₀ ∉ Z.spanOf a.2 →
      ∀ v ∈ Z.spanOf a.2, c ≤ ‖Z.p a.1-Z.t₀-v‖ := by
    apply eventually_all.mpr
    intro a
    by_cases ha : Z.p a.1-Z.t₀ ∈ Z.spanOf a.2
    · exact Eventually.of_forall fun _ h => (h ha).elim
    have hc : IsClosed (Z.spanOf a.2 : Set (PL.𝔼 n)) := (Z.spanOf a.2).closed_of_finiteDimensional
    have hpos := (hc.notMem_iff_infDist_pos ⟨0,Submodule.zero_mem _⟩).mp ha
    filter_upwards [Ioo_mem_nhdsGT hpos] with c hc _ v hv
    have := infDist_le_dist_of_mem (x := Z.p a.1-Z.t₀) hv
    rw [dist_eq_norm] at this
    linarith [hc.2]
  obtain ⟨c,h1,h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨c,h2,fun i I => h1 (i,I)⟩

/-- Dichotomy for the affine formula of one class of joins. -/
theorem exists_piece_gap {κ : ℝ} (hκ : 0 < κ) : ∃ c > 0, ∃ θ > 0,
    ∀ (U : PL.𝔼 n → PL.𝔼 N) (M : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N) (Q : Set (PL.𝔼 n)), Isometry M →
      (∀ y ∈ Q, U y = M y) → (∀ z ∈ Z.span, κ*‖z‖ ≤ ‖M.linear z-Z.V z‖) →
      ∀ (I : Finset ι), (∀ j ∈ I, Z.Act j) → ∀ (D : Set (PL.𝔼 n)) (B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N),
        affineSpan ℝ D = ⊤ →
        (∀ x ∈ D, ∃ J : MarkedJoin Z.p Z.q U, J.y ∈ Q ∧ (∀ j, 0 < J.weight (some j) ↔ j ∈ I) ∧
          J.point = x ∧ J.image = B x ∧ ‖J.y-Z.t₀‖+‖U J.y-Z.z₀‖ ≤ θ) →
        ∀ i, Z.Act i → B (Z.p i) = Z.q i ∨ c ≤ ‖B (Z.p i)-Z.q i‖ := by
  obtain ⟨c₁,hc₁,hgap⟩ := Z.exists_span_gap
  refine ⟨κ/2*c₁,by positivity,κ/(2*(‖Z.ell‖+1)),by positivity,?_⟩
  intro U M Q hM hUQ hMV I hI D B hspan hD i hi
  obtain ⟨x₀,hx₀⟩ : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,AffineSubspace.span_empty] at hspan
    exact AffineSubspace.bot_ne_top ℝ _ _ hspan
  obtain ⟨J₀,hJQ,hJI,hJx,hJB,hJθ⟩ := hD x₀ hx₀
  set y₀ := J₀.y with hy₀
  have hMn (v) : ‖M.linear v‖ = ‖v‖ := AffineMap.norm_linear_of_isometry hM v
  -- the relation given by motions of the exterior point and of the weights
  let Con (d : PL.𝔼 n) : Prop := ∀ j ∈ I, ⟪M.linear d,Z.q j-U y₀⟫ = ⟪d,Z.p j-y₀⟫
  let R : Submodule ℝ (PL.𝔼 n × PL.𝔼 N) :=
    { carrier := {v | ∃ (d : PL.𝔼 n) (c : ι → ℝ), Con d ∧ (∀ j, j ∉ I → c j = 0) ∧
        v.1 = d+∑ j, c j • (Z.p j-y₀) ∧ v.2 = M.linear d+∑ j, c j • (Z.q j-U y₀)}
      add_mem' := by
        rintro v w ⟨d,c,h1,h2,h3,h4⟩ ⟨d',c',h1',h2',h3',h4'⟩
        refine ⟨d+d',c+c',fun j hj => ?_,fun j hj => ?_,?_,?_⟩
        · rw [map_add,inner_add_left,inner_add_left,h1 j hj,h1' j hj]
        · rw [Pi.add_apply,h2 j hj,h2' j hj,add_zero]
        · simp only [Prod.fst_add,h3,h3',Pi.add_apply,add_smul,Finset.sum_add_distrib]; abel
        · simp only [Prod.snd_add,h4,h4',Pi.add_apply,add_smul,Finset.sum_add_distrib,map_add]; abel
      zero_mem' := ⟨0,0,fun j _ => by simp,fun _ _ => rfl,by simp,by simp⟩
      smul_mem' := by
        rintro r v ⟨d,c,h1,h2,h3,h4⟩
        refine ⟨r • d,r • c,fun j hj => ?_,fun j hj => ?_,?_,?_⟩
        · rw [map_smul,inner_smul_left,inner_smul_left,h1 j hj]
        · rw [Pi.smul_apply,h2 j hj,smul_zero]
        · simp only [Prod.smul_fst,h3,smul_add,Finset.smul_sum,Pi.smul_apply,smul_smul,smul_eq_mul]
        · simp only [Prod.smul_snd,h4,smul_add,Finset.smul_sum,Pi.smul_apply,smul_smul,smul_eq_mul,
            map_smul] }
  have hcon0 (j) (hj : j ∈ I) : ‖U y₀-Z.q j‖ = ‖y₀-Z.p j‖ := J₀.contact j ((hJI j).mpr hj)
  -- the relation is isometric
  have hR (v : PL.𝔼 n × PL.𝔼 N) (hv : v ∈ R) : ‖v.2‖ = ‖v.1‖ := by
    obtain ⟨d,c,h1,h2,h3,h4⟩ := hv
    set s := ∑ j, c j • (Z.p j-y₀)
    set t := ∑ j, c j • (Z.q j-U y₀)
    have h5 : ⟪M.linear d,t⟫ = ⟪d,s⟫ := by
      simp only [s,t,inner_sum,inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ I
      · rw [h1 j hj]
      · rw [h2 j hj,zero_mul,zero_mul]
    have h7 (j k) (hj : j ∈ I) (hk : k ∈ I) :
        ⟪Z.q j-U y₀,Z.q k-U y₀⟫ = ⟪Z.p j-y₀,Z.p k-y₀⟫ := by
      have h8 := norm_sub_sq_real (Z.q j-U y₀) (Z.q k-U y₀)
      have h9 := norm_sub_sq_real (Z.p j-y₀) (Z.p k-y₀)
      rw [sub_sub_sub_cancel_right] at h8 h9
      have h10 := hcon0 j hj
      have h11 := hcon0 k hk
      rw [norm_sub_rev,norm_sub_rev y₀] at h10 h11
      rw [h10,h11,← Z.rigid (hI j hj) (hI k hk)] at h8
      linarith
    have h6 : ⟪t,t⟫ = ⟪s,s⟫ := by
      simp only [s,t,sum_inner,inner_sum,inner_smul_left,inner_smul_right,conj_trivial]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ I
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ I
        · first | rw [h7 k j hk hj] | rw [h7 j k hj hk]
        · rw [h2 k hk]; ring
      · rw [h2 j hj]; ring
    have h7 : ‖v.2‖^2 = ‖v.1‖^2 := by
      rw [h3,h4,norm_add_sq_real,norm_add_sq_real,h5,hMn,← real_inner_self_eq_norm_sq t,h6,
        real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h7
  -- it is the graph of the linear part of `B`
  have hBR (v : PL.𝔼 n) : (v,B.linear v) ∈ R := by
    have h1 : v ∈ Submodule.span ℝ ((fun x => x-x₀) '' D) := by
      have h2 := direction_affineSpan ℝ D
      rw [hspan,AffineSubspace.direction_top,vectorSpan_eq_span_vsub_set_right ℝ hx₀] at h2
      have h3 : v ∈ (⊤ : Submodule ℝ (PL.𝔼 n)) := Submodule.mem_top
      rw [h2] at h3
      exact h3
    induction h1 using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x,hx,rfl⟩ := hv
      obtain ⟨J,hQ,hs,hp,hb,_⟩ := hD x hx
      refine ⟨J.weight none • (J.y-y₀),fun j => J.weight (some j)-J₀.weight (some j),?_,?_,?_,?_⟩
      · intro j hj
        have h1 := J.contact j ((hs j).mpr hj)
        have h2 := hcon0 j hj
        have h3 : U J.y-U y₀ = M.linear (J.y-y₀) := by
          rw [hUQ _ hQ,hUQ _ hJQ,AffineMap.sub_apply_linear]
        have h4 : U J.y-Z.q j = M.linear (J.y-y₀)-(Z.q j-U y₀) := by rw [← h3]; abel
        have h5 : J.y-Z.p j = (J.y-y₀)-(Z.p j-y₀) := by abel
        rw [h4,h5] at h1
        have h6 := norm_sub_sq_real (M.linear (J.y-y₀)) (Z.q j-U y₀)
        have h7 := norm_sub_sq_real (J.y-y₀) (Z.p j-y₀)
        rw [norm_sub_rev,norm_sub_rev y₀] at h2
        rw [h1,hMn,h2] at h6
        rw [map_smul,inner_smul_left,inner_smul_left]
        congr 1; linarith
      · intro j hj
        have h1 : J.weight (some j) = 0 :=
          le_antisymm (not_lt.mp fun h => hj ((hs j).mp h)) (J.nonneg _)
        have h2 : J₀.weight (some j) = 0 :=
          le_antisymm (not_lt.mp fun h => hj ((hJI j).mp h)) (J₀.nonneg _)
        change J.weight (some j)-J₀.weight (some j) = 0
        rw [h1,h2,sub_zero]
      · have h1 := J.point_sub y₀
        have h2 := J₀.point_sub y₀
        rw [← hy₀,sub_self,smul_zero,zero_add,hJx] at h2
        rw [hp] at h1
        have h3 : x-x₀ = (x-y₀)-(x₀-y₀) := by abel
        change x-x₀ = _
        rw [h3,h1,h2]
        simp only [sub_smul,Finset.sum_sub_distrib]; abel
      · have h1 := J.image_sub (U y₀)
        have h2 := J₀.image_sub (U y₀)
        rw [← hy₀,sub_self,smul_zero,zero_add,hJB] at h2
        rw [hb] at h1
        have h3 : B.linear (x-x₀) = (B x-U y₀)-(B x₀-U y₀) := by
          rw [← AffineMap.sub_apply_linear]; abel
        change B.linear (x-x₀) = _
        rw [h3,h1,h2,map_smul,← AffineMap.sub_apply_linear,← hUQ _ hQ,← hUQ _ hJQ]
        simp only [sub_smul,Finset.sum_sub_distrib]; abel
    | zero => rw [map_zero]; exact R.zero_mem
    | add v w _ _ h1 h2 => rw [map_add]; exact R.add_mem h1 h2
    | smul r v _ h1 => rw [map_smul]; exact R.smul_mem r h1
  have huniq (v : PL.𝔼 n) (w : PL.𝔼 N) (h : (v,w) ∈ R) : B.linear v = w := by
    have h1 := hR _ (R.sub_mem (hBR v) h)
    simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp h1)
  have hzero : Con 0 := fun j _ => by simp
  have hBy : B y₀ = U y₀ := by
    have h1 := huniq (x₀-y₀) (B x₀-U y₀) ⟨0,fun j => J₀.weight (some j),hzero,fun j hj =>
      le_antisymm (not_lt.mp fun h => hj ((hJI j).mp h)) (J₀.nonneg _),by
        have h2 := J₀.point_sub y₀
        rw [← hy₀,sub_self,smul_zero,zero_add,hJx] at h2
        simp only [zero_add]; exact h2,by
        have h2 := J₀.image_sub (U y₀)
        rw [← hy₀,sub_self,smul_zero,zero_add,hJB] at h2
        simp only [map_zero,zero_add]; exact h2⟩
    rw [← AffineMap.sub_apply_linear] at h1
    exact sub_right_injective h1
  have hBp : B (Z.p i)-U y₀ = B.linear (Z.p i-y₀) := by rw [← hBy,AffineMap.sub_apply_linear]
  by_cases hmem : Z.p i-Z.t₀ ∈ Z.spanOf I
  · -- an affine combination of the list
    left
    obtain ⟨c,hc,hce⟩ := (Z.mem_spanOf).mp hmem
    have hs : ∑ j, c j = 1 := by
      have h1 := congrArg Z.ell hce
      rw [Z.ell_eq i hi,map_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,smul_eq_mul]
      by_cases hj : j ∈ I
      · rw [Z.ell_eq j (hI j hj),mul_one]
      · rw [hc j hj,zero_mul]
    have h1 : B.linear (Z.p i-y₀) = Z.q i-U y₀ := by
      refine huniq _ _ ⟨0,c,hzero,hc,?_,?_⟩
      · simp only [zero_add]
        have h2 : ∑ j, c j • (Z.p j-y₀) = ∑ j, c j • (Z.p j-Z.t₀)+(Z.t₀-y₀) := by
          simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]; abel
        rw [h2,← hce]; abel
      · simp only [map_zero,zero_add]
        have h2 : ∑ j, c j • (Z.q j-U y₀) = ∑ j, c j • (Z.q j-Z.z₀)+(Z.z₀-U y₀) := by
          simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]; abel
        have h3 : ∑ j, c j • (Z.q j-Z.z₀) = Z.q i-Z.z₀ := by
          rw [← Z.V_eq i hi,hce,map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
          by_cases hj : j ∈ I
          · rw [Z.V_eq j (hI j hj)]
          · rw [hc j hj,zero_smul,zero_smul]
        rw [h2,h3]; abel
    rw [h1] at hBp
    exact sub_left_injective hBp
  · right
    obtain ⟨d,c,_,hc,h1,h2⟩ := hBR (Z.p i-y₀)
    simp only at h1 h2
    let v := ∑ j, c j • (Z.p j-Z.t₀)
    have hv : v ∈ Z.spanOf I := (Z.mem_spanOf).mpr ⟨c,hc,rfl⟩
    let d₀ := Z.p i-Z.t₀-v
    have hd₀ : c₁ ≤ ‖d₀‖ := hgap i I hmem v hv
    let r := 1-∑ j, c j
    have hell : Z.ell d₀ = r := by
      simp only [d₀,v,r]
      rw [map_sub,Z.ell_eq i hi,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,smul_eq_mul]
      by_cases hj : j ∈ I
      · rw [Z.ell_eq j (hI j hj),mul_one]
      · rw [hc j hj,zero_mul]
    have hrb : |r| ≤ ‖Z.ell‖*‖d₀‖ := by rw [← hell,← Real.norm_eq_abs]; exact Z.ell.le_opNorm _
    have hd : d = d₀+r • (Z.t₀-y₀) := by
      have h3 : ∑ j, c j • (Z.p j-y₀) = v+(∑ j, c j) • (Z.t₀-y₀) := by
        simp only [v,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]; abel
      rw [h3] at h1
      have h4 : d = (Z.p i-y₀)-(v+(∑ j, c j) • (Z.t₀-y₀)) := by rw [h1]; abel
      rw [h4]; simp only [d₀,r,sub_smul,one_smul]; abel
    have hVv : Z.V v = ∑ j, c j • (Z.q j-Z.z₀) := by
      simp only [v]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      by_cases hj : j ∈ I
      · rw [Z.V_eq j (hI j hj)]
      · rw [hc j hj,zero_smul,zero_smul]
    have hdiff : B (Z.p i)-Z.q i = (M.linear d₀-Z.V d₀)+r • (M.linear (Z.t₀-y₀)-(Z.z₀-U y₀)) := by
      have h3 : B (Z.p i)-Z.q i = (B (Z.p i)-U y₀)-(Z.q i-U y₀) := by abel
      have h4 : ∑ j, c j • (Z.q j-U y₀) = Z.V v+(∑ j, c j) • (Z.z₀-U y₀) := by
        rw [hVv]; simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]; abel
      have h5 : Z.V d₀ = (Z.q i-Z.z₀)-Z.V v := by simp only [d₀]; rw [map_sub,Z.V_eq i hi]
      rw [h3,hBp,h2,h4,hd,h5,map_add,map_smul]
      simp only [r,sub_smul,one_smul,smul_sub]; abel
    have hspan₀ : d₀ ∈ Z.span := by
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩) (Submodule.sum_mem _ fun j _ => ?_)
      by_cases hj : j ∈ I
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hI j hj,rfl⟩)
      · rw [hc j hj,zero_smul]; exact Submodule.zero_mem _
    have h3 := hMV d₀ hspan₀
    have h4 : ‖r • (M.linear (Z.t₀-y₀)-(Z.z₀-U y₀))‖ ≤ κ/2*‖d₀‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      have h5 : ‖M.linear (Z.t₀-y₀)-(Z.z₀-U y₀)‖ ≤ κ/(2*(‖Z.ell‖+1)) := by
        refine (norm_sub_le _ _).trans ?_
        rw [hMn,norm_sub_rev,norm_sub_rev Z.z₀]; exact hJθ
      calc _ ≤ (‖Z.ell‖*‖d₀‖)*(κ/(2*(‖Z.ell‖+1))) := mul_le_mul hrb h5 (norm_nonneg _) (by positivity)
        _ = (‖Z.ell‖/(‖Z.ell‖+1))*(κ/2*‖d₀‖) := by field_simp
        _ ≤ 1*(κ/2*‖d₀‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith [norm_nonneg Z.ell]
        _ = _ := one_mul _
    rw [hdiff]
    have h5 := norm_sub_le (M.linear d₀-Z.V d₀+r • (M.linear (Z.t₀-y₀)-(Z.z₀-U y₀)))
      (r • (M.linear (Z.t₀-y₀)-(Z.z₀-U y₀)))
    rw [add_sub_cancel_right] at h5
    have h6 : κ/2*c₁ ≤ κ/2*‖d₀‖ := mul_le_mul_of_nonneg_left hd₀ (by positivity)
    linarith

end ContactCenter
end PL
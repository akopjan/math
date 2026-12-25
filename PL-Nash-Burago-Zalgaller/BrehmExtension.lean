module

public import FaceStepBase
public import Correction
public import ActiveFrame

@[expose] public section

open Set Metric Topology
open scoped BigOperators RealInnerProductSpace
namespace PL
noncomputable section

/-- The distance to the integer lattice on the real line. -/
def latticeFold (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem latticeFold_short (x y : ℝ) :
    |latticeFold x-latticeFold y| ≤ |x-y| := by
  have h (x y : ℝ) : latticeFold x ≤ |x-y|+latticeFold y := by
    calc
      latticeFold x ≤ |x-(round y : ℝ)| := round_le x (round y)
      _ = |(x-y)+(y-(round y : ℝ))| := by congr 1; ring
      _ ≤ |x-y|+latticeFold y := abs_add_le _ _
  rw [abs_sub_le_iff]
  constructor
  · linarith [h x y]
  · linarith [h y x, abs_sub_comm y x]

/-- Coordinatewise lattice fold. Its image is bounded independently
of the size of the source domain. -/
def boundedFold (n : ℕ) (x : PL.𝔼 n) : PL.𝔼 n :=
  WithLp.toLp 2 (fun i => latticeFold (x i))

theorem boundedFold_short (n : ℕ) : LipschitzWith 1 (boundedFold n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (latticeFold (x i)-latticeFold (y i))^2 ≤ (x i-y i)^2
  exact (sq_le_sq).mpr (latticeFold_short (x i) (y i))

theorem boundedFold_bound (n : ℕ) (x : PL.𝔼 n) : ‖boundedFold n x‖ ≤ (n:ℝ)+1 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change latticeFold (x i)^2 ≤ 1
      have h := abs_sub_round (x i)
      have hn : 0 ≤ latticeFold (x i) := abs_nonneg _
      change latticeFold (x i) ≤ 1/2 at h
      nlinarith
    _ ≤ _ := by simp; nlinarith [show 0 ≤ (n:ℝ) by positivity]

/-- Finite exact isometric cover of the lattice fold on a compact ball.
The cells are specified by a rounded integer and a sign in each
coordinate. -/
theorem boundedFold_finite_cover (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ C : Finset (Set (PL.𝔼 n)),
      (∀ c ∈ C, c ⊆ closedBall 0 R) ∧
      (∀ x ∈ closedBall (0:PL.𝔼 n) R, ∃ c ∈ C, x ∈ c) ∧
      ∀ c ∈ C, ∀ x ∈ c, ∀ y ∈ c, ‖boundedFold n x-boundedFold n y‖ = ‖x-y‖ := by
  classical
  obtain ⟨M,hM⟩ := exists_int_gt (R+1)
  let I := Finset.Icc (-M) M
  let T := Fin n → I × Bool
  let Q (a : T) : Set (PL.𝔼 n) := {x ∈ closedBall 0 R |
    ∀ i, round (x i) = (a i).1.val ∧
      (if (a i).2 then 0 ≤ x i-((a i).1.val:ℝ) else x i-((a i).1.val:ℝ) ≤ 0)}
  let C : Finset (Set (PL.𝔼 n)) := Finset.univ.image Q
  refine ⟨C,?_,?_,?_⟩
  · intro c hc
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc
    exact fun _ hx => hx.1
  · intro x hx
    have hmem (i : Fin n) : round (x i) ∈ I := by
      have hb : ‖x i‖ ≤ R := (PiLp.norm_apply_le x i).trans (by simpa [mem_closedBall,dist_zero_right] using hx)
      rw [Real.norm_eq_abs,abs_le] at hb
      have ha := abs_sub_round (x i)
      rw [abs_sub_le_iff] at ha
      apply Finset.mem_Icc.mpr
      constructor
      · exact_mod_cast (by push_cast; linarith : (-(M:ℝ)) ≤ (round (x i):ℝ))
      · exact_mod_cast (by linarith : (round (x i):ℝ) ≤ (M:ℝ))
    let a : T := fun i => (⟨round (x i), hmem i⟩, decide (0 ≤ x i-(round (x i):ℝ)))
    refine ⟨Q a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,hx,?_⟩
    intro i
    refine ⟨rfl,?_⟩
    dsimp [a]
    split_ifs with h <;> simp_all <;> linarith
  · intro c hc x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc
    apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hx1,hx2⟩ := hx.2 i
    obtain ⟨hy1,hy2⟩ := hy.2 i
    change (latticeFold (x i)-latticeFold (y i))^2 = (x i-y i)^2
    unfold latticeFold
    rw [hx1,hy1]
    split_ifs at hx2 hy2
    · rw [abs_of_nonneg hx2,abs_of_nonneg hy2]
      ring
    · rw [abs_of_nonpos hx2,abs_of_nonpos hy2]
      ring

end
end PL

namespace PL
noncomputable section

/-- Finite short interpolation by an exact finite isometric cover on
an arbitrarily large ball. This is the metric form of Brehm's
construction, using the bounded lattice fold as a starting map. -/
theorem finite_short_interpolation {n N : ℕ} (hn : 0 < n) (hle : n ≤ N)
    {ι : Type*} (I : Finset ι) (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (r : ℝ) (hr : 0 < r) :
    ∃ R : ℝ, r < R ∧ ∃ U : PL.𝔼 n → PL.𝔼 N,
      LipschitzOnWith 1 U (closedBall 0 R) ∧
      (∀ i ∈ I, U (p i) = q i ∧ p i ∈ closedBall 0 R) ∧
      ∃ C : Finset (Set (PL.𝔼 n)),
        (∀ c ∈ C, c ⊆ closedBall 0 R) ∧
        (∀ x ∈ closedBall (0:PL.𝔼 n) R, ∃ c ∈ C, x ∈ c) ∧
        (∀ c ∈ C, ∀ x ∈ c, ∀ y ∈ c, ‖U x-U y‖ = ‖x-y‖) := by
  classical
  let R := r+(n:ℝ)+3+∑ i ∈ I, (‖p i‖+‖q i‖)
  have hsum : 0 ≤ ∑ i ∈ I, (‖p i‖+‖q i‖) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : r < R := by dsimp [R]; linarith [show 0 ≤ (n:ℝ) by positivity]
  have hR2 : 1 ≤ R := by dsimp [R]; linarith [show 0 ≤ (n:ℝ) by positivity]
  obtain ⟨A,hA,hA0⟩ := exists_affineIsometry_at hle (0:PL.𝔼 n) (0:PL.𝔼 N)
  let W := A ∘ boundedFold n
  have hW : LipschitzWith 1 W := by simpa [W] using hA.lipschitz.comp (boundedFold_short n)
  have hWnorm (x : PL.𝔼 n) : ‖W x‖ ≤ (n:ℝ)+1 := by
    have hh := hA.dist_eq (boundedFold n x) 0
    rw [hA0,dist_zero_right,dist_zero_right] at hh
    change ‖A (boundedFold n x)‖ ≤ _
    rw [hh]
    exact boundedFold_bound n x
  have hpq (i) (hi : i ∈ I) : ‖p i‖+‖q i‖ ≤ ∑ j ∈ I, (‖p j‖+‖q j‖) :=
    Finset.single_le_sum (f := fun j => ‖p j‖+‖q j‖) (fun j _ => by positivity) hi
  have hp (i) (hi : i ∈ I) : p i ∈ closedBall (0:PL.𝔼 n) R := by
    rw [mem_closedBall,dist_zero_right]
    dsimp [R]
    linarith [hpq i hi,norm_nonneg (q i),show 0 ≤ (n:ℝ) by positivity]
  have hother (i) (hi : i ∈ I) : ∃ x ∈ closedBall (0:PL.𝔼 n) R, x ≠ p i := by
    by_cases he : p i = 0
    · let e := EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1:ℝ)
      have hne : e ≠ 0 := by
        intro hh
        have h := congrArg (fun x : PL.𝔼 n => x ⟨0,hn⟩) hh
        simp [e] at h
      have hnorm : ‖e‖ = 1 := by simp [e]
      exact ⟨e,by rw [mem_closedBall,dist_zero_right,hnorm]; exact hR2,he ▸ hne⟩
    · exact ⟨0,mem_closedBall_self hR.le,Ne.symm he⟩
  have hboundary (x : PL.𝔼 n) (hx : x ∈ closedBall (0:PL.𝔼 n) R) (hxi : x ∉ interior (closedBall 0 R))
      (i) (hi : i ∈ I) : ‖W x-q i‖ ≤ ‖x-p i‖ := by
    have hxR : R ≤ ‖x‖ := by
      by_contra! hlt
      exact hxi (ball_subset_interior_closedBall (by simpa [mem_ball,dist_zero_right] using hlt))
    have ht := norm_sub_le (W x) (q i)
    have ht' := norm_sub_le x (p i)
    have hl := norm_sub_le (x-p i) (-p i)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hl
    dsimp [R] at hxR
    linarith [hWnorm x,hpq i hi]
  obtain ⟨C,hCsub,hCcov,hCiso⟩ := boundedFold_finite_cover n R hR
  have hCiso' (c : Set (PL.𝔼 n)) (hc : c ∈ C) (x : PL.𝔼 n) (hx : x ∈ c) (y : PL.𝔼 n) (hy : y ∈ c) : ‖W x-W y‖ = ‖x-y‖ := by
    have hh := hA.dist_eq (boundedFold n x) (boundedFold n y)
    rw [dist_eq_norm,dist_eq_norm] at hh
    exact hh.trans (hCiso c hc x hx y hy)
  obtain ⟨U,hU,_,hUmarks,D,hDsub,hDcov,hDiso⟩ :=
    finite_mark_correction_isometric_cover I (closedBall (0:PL.𝔼 n) R)
      (isCompact_closedBall _ _) (convex_closedBall _ _) W hW.lipschitzOnWith p q
      hp hother hpair hboundary C hCsub hCcov hCiso'
  exact ⟨R,hRr,U,hU,fun i hi => ⟨hUmarks i hi,hp i hi⟩,D,hDsub,hDcov,hDiso⟩

end
end PL

namespace PL
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Gram argument with finitely supported coefficient functions,
so the original family need not itself be finite. -/
theorem exists_span_isometry_of_gram {ι : Type*} (p : ι → E) (q : ι → F)
    (hGram : ∀ i j, inner ℝ (p i) (p j) = inner ℝ (q i) (q j)) :
    let H := Submodule.span ℝ (range p)
    ∃ V : H →ₗᵢ[ℝ] F, ∀ i, V ⟨p i,Submodule.subset_span ⟨i,rfl⟩⟩ = q i := by
  classical
  intro H
  let P := Finsupp.linearCombination ℝ p
  let Q := Finsupp.linearCombination ℝ q
  have hPH : LinearMap.range P = H := Finsupp.range_linearCombination ℝ
  let P' : (ι →₀ ℝ) →ₗ[ℝ] H := P.codRestrict H fun w => by
    rw [← hPH]; exact ⟨w,rfl⟩
  have hsurj : Function.Surjective P' := by
    intro x
    have hx : (x:E) ∈ LinearMap.range P := by rw [hPH]; exact x.property
    obtain ⟨w,hw⟩ := hx
    exact ⟨w,Subtype.ext hw⟩
  obtain ⟨R,hR⟩ := P'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hR' (x : H) : P (R x) = (x:E) := congrArg Subtype.val (LinearMap.congr_fun hR x)
  have hnorm (w : ι →₀ ℝ) : ‖P w‖ = ‖Q w‖ := by
    have hs : ‖P w‖^2 = ‖Q w‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      simp only [P,Q,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
        inner_smul_left,inner_smul_right,conj_trivial,hGram]
    nlinarith [norm_nonneg (P w),norm_nonneg (Q w)]
  let V : H →ₗᵢ[ℝ] F :=
    { toLinearMap := Q.comp R
      norm_map' := fun x => by change ‖Q (R x)‖ = ‖x‖; rw [← hnorm,hR']; rfl }
  refine ⟨V,?_⟩
  intro i
  let x : H := ⟨p i,Submodule.subset_span ⟨i,rfl⟩⟩
  let w : ι →₀ ℝ := Finsupp.single i 1
  have hp : P w = p i := by simp [P,w]
  have hq : Q w = q i := by simp [Q,w]
  have he : P (R x-w) = 0 := by rw [map_sub,hR',hp]; exact sub_self _
  have h := hnorm (R x-w)
  rw [he,norm_zero,map_sub,hq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

/-- Extend an arbitrary rigid subset of a Euclidean space by an affine
isometry; no full-dimensionality or independence of its points is
required. -/
theorem affine_isometry_of_isometric_set {n N : ℕ} (hle : n ≤ N)
    (U : PL.𝔼 n → PL.𝔼 N) (C : Set (PL.𝔼 n))
    (hC : ∀ x ∈ C, ∀ y ∈ C, ‖U x-U y‖ = ‖x-y‖) :
    ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧ ∀ x ∈ C, U x = A x := by
  classical
  by_cases hn : C.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hn
    let p : C → PL.𝔼 n := fun x => x.val-x₀
    let q : C → PL.𝔼 N := fun x => U x.val-U x₀
    have hn' (i : C) : ‖p i‖ = ‖q i‖ := (hC i.val i.property x₀ hx₀).symm
    have hd (i j : C) : ‖p i-p j‖ = ‖q i-q j‖ := by
      dsimp [p,q]
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      exact (hC i.val i.property j.val j.property).symm
    have hGram (i j : C) : inner ℝ (p i) (p j) = inner ℝ (q i) (q j) := by
      have h := congrArg (fun t : ℝ => t^2) (hd i j)
      rw [norm_sub_sq_real (p i) (p j),norm_sub_sq_real (q i) (q j),hn' i,hn' j] at h
      linarith
    obtain ⟨V,hV⟩ := exists_span_isometry_of_gram p q hGram
    obtain ⟨L,hL⟩ := linearIsometry_extend hle (Submodule.span ℝ (range p)) V
    let A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N :=
      { toFun := fun x => U x₀ + L (x-x₀)
        linear := L.toLinearMap
        map_vadd' := fun x v => by
          simp only [vadd_eq_add,add_sub_assoc,map_add]
          change U x₀ + (L v + L (x-x₀)) = L v + (U x₀ + L (x-x₀))
          abel }
    refine ⟨A,Isometry.of_dist_eq fun x y => ?_,?_⟩
    · rw [dist_eq_norm,dist_eq_norm]
      change ‖(U x₀+L (x-x₀))-(U x₀+L (y-x₀))‖ = ‖x-y‖
      rw [add_sub_add_left_eq_sub,← map_sub L,sub_sub_sub_cancel_right,L.norm_map]
    · intro x hx
      have h := hL (⟨p ⟨x,hx⟩,Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩⟩ : Submodule.span ℝ (range p))
      rw [hV] at h
      change L (x-x₀) = U x-U x₀ at h
      change U x = U x₀+L (x-x₀)
      rw [h]; abel
  · obtain ⟨A,hA,_⟩ := exists_affineIsometry_at hle (0:PL.𝔼 n) (0:PL.𝔼 N)
    exact ⟨A,hA,fun x hx => (hn ⟨x,hx⟩).elim⟩

/-- On a convex domain, a short map agrees with an isometry throughout
the convex hull of any set of agreement. -/
theorem short_eq_affine_on_combination {n N : ℕ}
    (K : Set (PL.𝔼 n)) (hK : Convex ℝ K) (U : PL.𝔼 n → PL.𝔼 N)
    (hU : LipschitzOnWith 1 U K) (A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N) (hA : Isometry A)
    {ι : Type*} [Fintype ι] (a : ι → ℝ) (p : ι → PL.𝔼 n)
    (ha : ∑ i, a i = 1) (hn : ∀ i, 0 ≤ a i) (hp : ∀ i, p i ∈ K)
    (he : ∀ i, U (p i) = A (p i)) :
    U (∑ i, a i • p i) = A (∑ i, a i • p i) := by
  let y := ∑ i, a i • p i
  have hy : y ∈ K := hK.sum_mem (fun i _ => hn i) ha (fun i _ => hp i)
  have hdist (i j : ι) : ‖p i-p j‖ = ‖A (p i)-A (p j)‖ := by
    simpa [dist_eq_norm] using (hA.dist_eq (p i) (p j)).symm
  have hshort (i : ι) : ‖U y-A (p i)‖ ≤ ‖y-p i‖ := by
    rw [← he]
    simpa [dist_eq_norm] using hU.dist_le_mul y hy (p i) (hp i)
  have h := rigid_barycenter a p (fun i => A (p i)) ha hn hdist (U y)
    (fun i => by simpa [barycenter,y] using hshort i)
  have hm := Finset.map_affineCombination (s := Finset.univ) p a ha A
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha,
    Finset.affineCombination_eq_linear_combination _ _ _ ha] at hm
  exact h.trans (by simpa [barycenter,y,Function.comp_def] using hm.symm)

end
end PL

namespace PL
noncomputable section

/-- A short map with a finite isometric cover on a closed convex set
has a finite cover by closed convex affine-isometric coincidence sets. -/
theorem closed_convex_affine_cover {n N : ℕ} (hle : n ≤ N)
    (K : Set (PL.𝔼 n)) (hK : IsClosed K) (hconv : Convex ℝ K)
    (U : PL.𝔼 n → PL.𝔼 N) (hU : LipschitzOnWith 1 U K)
    (C : Finset (Set (PL.𝔼 n)))
    (hcov : ∀ x ∈ K, ∃ c ∈ C, x ∈ c)
    (hiso : ∀ c ∈ C, ∀ x ∈ c, ∀ y ∈ c, ‖U x-U y‖ = ‖x-y‖) :
    ∃ (Q : C → Set (PL.𝔼 n)) (A : C → PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N),
      K ⊆ ⋃ i, Q i ∧
      ∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i) ∧ Isometry (A i) ∧
        ∀ y ∈ Q i, U y = A i y := by
  classical
  choose A hA he using fun i : C => affine_isometry_of_isometric_set hle U i.val (hiso _ i.property)
  let Q (i : C) : Set (PL.𝔼 n) := {x ∈ K | U x = A i x}
  refine ⟨Q,A,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,hxc⟩ := hcov x hx
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,hx,he ⟨c,hc⟩ x hxc⟩
  · intro i
    refine ⟨hK.isClosed_eq hU.continuousOn (A i).continuous_of_finiteDimensional.continuousOn,?_,hA i,fun y hy => hy.2⟩
    apply convexHull_eq_self.mp
    apply Subset.antisymm _ (subset_convexHull ℝ _)
    intro x hx
    obtain ⟨ι,_,a,p,hn,ha,hp,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    exact ⟨hconv.sum_mem (fun j _ => hn j) ha (fun j _ => (hp j).1),
      short_eq_affine_on_combination K hconv U hU (A i) (hA i) a p ha hn
        (fun j => (hp j).1) (fun j => (hp j).2)⟩

/-- Uniform approximation of a short map on a compact convex set by a
finite affine-isometric fold, interpolating any specified finite set. -/
theorem approximate_short_with_marks {n N : ℕ} (hn : 0 < n) (hle : n ≤ N)
    (K : Set (PL.𝔼 n)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (f : PL.𝔼 n → PL.𝔼 N) (hf : LipschitzOnWith 1 f K)
    (M : Finset (PL.𝔼 n)) (hM : ∀ x ∈ M, x ∈ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : PL.𝔼 n → PL.𝔼 N, LipschitzOnWith 1 U K ∧
      (∀ x ∈ M, U x = f x) ∧ (∀ x ∈ K, ‖U x-f x‖ ≤ ε) ∧
      ∃ (C : Finset (Set (PL.𝔼 n))) (Q : C → Set (PL.𝔼 n)) (A : C → PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N),
        K ⊆ ⋃ i, Q i ∧ ∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i) ∧
          Isometry (A i) ∧ ∀ y ∈ Q i, U y = A i y := by
  classical
  obtain ⟨t,htK,htfin,htcov⟩ := hK.finite_cover_balls (show 0 < ε/2 by positivity)
  let I := M ∪ htfin.toFinset
  have hI (x) (hx : x ∈ I) : x ∈ K := by
    rcases Finset.mem_union.mp hx with hm | ht
    · exact hM x hm
    · exact htK (htfin.mem_toFinset.mp ht)
  obtain ⟨r,hr,hKr⟩ := hK.isBounded.subset_closedBall_lt 0 (0:PL.𝔼 n)
  have hpq (i) (hi : i ∈ I) (j) (hj : j ∈ I) : ‖f i-f j‖ ≤ ‖id i-id j‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul i (hI i hi) j (hI j hj)
  obtain ⟨R,hR,U,hU,hUI,C,hCsub,hCcov,hCiso⟩ :=
    finite_short_interpolation hn hle I id f hpq r hr
  have hKR : K ⊆ closedBall (0:PL.𝔼 n) R := hKr.trans (closedBall_subset_closedBall hR.le)
  have hUK := hU.mono hKR
  have hM' (x) (hx : x ∈ M) : U x = f x := (hUI x (Finset.mem_union_left _ hx)).1
  refine ⟨U,hUK,hM',?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (htcov hx)
    have hyI : y ∈ I := Finset.mem_union_right _ (htfin.mem_toFinset.mpr hy)
    have hyK := hI y hyI
    have he : U y = f y := (hUI y hyI).1
    have h1 := hUK.dist_le_mul x hx y hyK
    have h2 := hf.dist_le_mul x hx y hyK
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,he] at h1
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at h2
    have h3 := norm_sub_le (U x) (f y)
    have ht := norm_sub_le (U x-f y) (f x-f y)
    rw [sub_sub_sub_cancel_right] at ht
    rw [mem_ball,dist_eq_norm] at hyx
    linarith
  · obtain ⟨Q,A,hcov,hQA⟩ := closed_convex_affine_cover hle K hK.isClosed hconv U hUK C
      (fun x hx => hCcov x (hKR hx)) hCiso
    exact ⟨C,Q,A,hcov,hQA⟩

end
end PL

module

public import PLJoinLocal
public import JoinCoverage

@[expose] public section

open Set Metric Topology
namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The homogeneous local fan of a finite piecewise-isometric map is
obtained without constructing its polyhedral cells explicitly. Dilate
the convex pieces incident to the base point and close the resulting
cones. Shortness proves consistency on their intersections, including
directions present only in the closures. -/
theorem exists_homogeneous_tangent_fan
    (U : E → F) (r : ℝ) (hr : 0 < r)
    (hU : LipschitzOnWith 1 U (ball (0:E) r))
    {k : ℕ} (Q : Fin k → Set E) (A : Fin k → E →L[ℝ] F)
    (hQ : ∀ i, Convex ℝ (Q i)) (hQ0 : ∀ i, 0 ∈ Q i)
    (hcov : ball (0:E) r ⊆ ⋃ i,Q i)
    (hA : ∀ i x, ‖A i x‖ = ‖x‖)
    (hUA : ∀ i, ∀ y ∈ Q i ∩ ball (0:E) r, U y = A i y) :
    ∃ (G : E → F) (C : Fin k → Set E),
      LipschitzWith 1 G ∧ (∀ x, ‖G x‖ = ‖x‖) ∧
      (∀ t : ℝ, 0 < t → ∀ x, G (t • x) = t • G x) ∧
      (∀ i, IsClosed (C i)) ∧ (univ : Set E) ⊆ ⋃ i,C i ∧
      (∀ i, ∀ x ∈ C i, G x = A i x) ∧
      (∀ y ∈ ball (0:E) r, U y = G y) := by
  classical
  let D (i : Fin k) : Set E := {x | ∃ t : ℝ, 0 < t ∧ t • x ∈ Q i ∩ ball (0:E) r}
  let C (i : Fin k) := closure (D i)
  have hC (i : Fin k) : IsClosed (C i) := isClosed_closure
  have hDcov (x : E) : ∃ i, x ∈ D i := by
    let t := r/(‖x‖+1)
    have ht : 0 < t := by positivity
    have htx : t • x ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
      dsimp [t]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov htx)
    exact ⟨i,t,ht,hi,htx⟩
  have hscale (i : Fin k) (x : E) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
      (hst : s ≤ t) (hx : t • x ∈ Q i ∩ ball (0:E) r) :
      s • x ∈ Q i ∩ ball (0:E) r := by
    have hconv : Convex ℝ (Q i ∩ ball (0:E) r) :=
      (hQ i).inter (convex_ball _ _)
    have h0 : (0:E) ∈ Q i ∩ ball (0:E) r := ⟨hQ0 i,mem_ball_self hr⟩
    have hst' : s/t ≤ 1 := (div_le_one ht).mpr hst
    have h := hconv h0 hx (sub_nonneg.mpr hst') (div_nonneg hs.le ht.le)
      (by ring : (1-s/t)+s/t=1)
    rw [smul_zero,zero_add,smul_smul,div_mul_cancel₀ s ht.ne'] at h
    exact h
  have hpairD (i j : Fin k) (x : E) (hxD : x ∈ D i) (y : E) (hyD : y ∈ D j) :
      ‖A i x-A j y‖ ≤ ‖x-y‖ := by
    obtain ⟨t,ht,htx⟩ := hxD
    obtain ⟨s,hs,hsy⟩ := hyD
    let a := min t s
    have ha : 0 < a := lt_min ht hs
    have hx := hscale i x t a ht ha (min_le_left _ _) htx
    have hy := hscale j y s a hs ha (min_le_right _ _) hsy
    have h := hU.dist_le_mul (a • x) hx.2 (a • y) hy.2
    simp only [NNReal.coe_one,one_mul,dist_eq_norm,hUA i _ hx,hUA j _ hy,map_smul,
      ← smul_sub,norm_smul,Real.norm_of_nonneg ha.le] at h
    exact le_of_mul_le_mul_left h ha
  have hpair (i j : Fin k) (x : E) (hxC : x ∈ C i) (y : E) (hyC : y ∈ C j) :
      ‖A i x-A j y‖ ≤ ‖x-y‖ := by
    have hx := hxC
    have hy := hyC
    have hy' (z : E) (hz : z ∈ D i) : ‖A i z-A j y‖ ≤ ‖z-y‖ := by
      apply closure_minimal (s := D j)
        (t := {w | ‖A i z-A j w‖ ≤ ‖z-w‖}) _ _ hy
      · exact fun w hw => hpairD i j z hz w hw
      · exact isClosed_le (continuous_const.sub ((A j).continuous)).norm
          (continuous_const.sub continuous_id).norm
    apply closure_minimal (s := D i)
      (t := {z | ‖A i z-A j y‖ ≤ ‖z-y‖}) hy' _ hx
    exact isClosed_le ((A i).continuous.sub continuous_const).norm
      (continuous_id.sub continuous_const).norm
  have hCcov (x : E) : ∃ i, x ∈ C i := by
    obtain ⟨i,hi⟩ := hDcov x
    exact ⟨i,subset_closure hi⟩
  let G (x : E) := A (Classical.choose (hCcov x)) x
  have hG (i : Fin k) (x : E) (hxC : x ∈ C i) : G x = A i x := by
    have h := hpair (Classical.choose (hCcov x)) i x
      (Classical.choose_spec (hCcov x)) x hxC
    rw [sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hCs (i : Fin k) (t : ℝ) (ht : 0 < t) (x : E) (hxC : x ∈ C i) : t • x ∈ C i := by
    have hc : MapsTo (fun z : E => t • z) (D i) (D i) := by
      rintro z ⟨s,hs,hz⟩
      refine ⟨s/t,div_pos hs ht,?_⟩
      rwa [smul_smul,div_mul_cancel₀ s ht.ne']
    exact hc.closure (continuous_const.smul continuous_id) hxC
  refine ⟨G,C,?_,?_,?_,hC,?_,hG,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hpair (Classical.choose (hCcov x)) (Classical.choose (hCcov y)) x
      (Classical.choose_spec (hCcov x)) y (Classical.choose_spec (hCcov y))
    simpa [dist_eq_norm,G] using h
  · intro x
    exact hA _ _
  · intro t ht x
    obtain ⟨i,hi⟩ := hCcov x
    rw [hG i _ (hCs i t ht x hi),hG i x hi,map_smul]
  · intro x _
    exact mem_iUnion.mpr (hCcov x)
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    have h : x ∈ D i := ⟨1,zero_lt_one,by simpa using And.intro hi hx⟩
    exact (hUA i x ⟨hi,hx⟩).trans (hG i x (subset_closure h)).symm

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extract the tangent fan directly from finite closed convex affine
pieces covering a neighborhood. Only slopes of pieces incident to the
base point occur. Nonincident indices are harmless duplicates of one
incident slope, so the index bound is unchanged. -/
theorem exists_tangent_fan_of_affine_cover
    (U : E → F) (y₀ : E) (R : ℝ) (hR : 0 < R)
    (hU : LipschitzOnWith 1 U (ball y₀ R))
    {k : ℕ} (Q : Fin k → Set E) (A : Fin k → E →L[ℝ] F) (b : Fin k → F)
    (hQ : ∀ i, IsClosed (Q i)) (hconv : ∀ i, Convex ℝ (Q i))
    (hcov : ball y₀ R ⊆ ⋃ i,Q i)
    (hA : ∀ i, y₀ ∈ Q i → ∀ x, ‖A i x‖ = ‖x‖)
    (hUA : ∀ i, ∀ y ∈ Q i ∩ ball y₀ R, U y = A i y+b i) :
    ∃ (r : ℝ) (G : E → F) (C : Fin k → Set E) (B : Fin k → E →L[ℝ] F),
      0 < r ∧ LipschitzWith 1 G ∧ (∀ x, ‖G x‖ = ‖x‖) ∧
      (∀ t : ℝ, 0 < t → ∀ x, G (t • x) = t • G x) ∧
      (∀ i, IsClosed (C i)) ∧ (univ : Set E) ⊆ ⋃ i,C i ∧
      (∀ i, ∀ x ∈ C i, G x = B i x) ∧
      (∀ i, ∃ j, y₀ ∈ Q j ∧ B i = A j) ∧
      (∀ y ∈ ball (0:E) r, U (y+y₀)-U y₀ = G y) := by
  classical
  obtain ⟨i₀,hi₀⟩ := mem_iUnion.mp (hcov (mem_ball_self hR))
  let O : Fin k → Set E := fun i => if y₀ ∈ Q i then univ else (Q i)ᶜ
  have hO : IsOpen (ball y₀ R ∩ ⋂ i,O i) :=
    isOpen_ball.inter (isOpen_iInter_of_finite (fun i => by
      dsimp [O]; split_ifs
      · exact isOpen_univ
      · exact (hQ i).isOpen_compl))
  have hyO : y₀ ∈ ball y₀ R ∩ ⋂ i,O i := by
    refine ⟨mem_ball_self hR,mem_iInter.mpr (fun i => ?_)⟩
    dsimp [O]; split_ifs with h
    · exact mem_univ _
    · exact h
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hO y₀ hyO
  let U' : E → F := fun x => U (x+y₀)-U y₀
  let j (i : Fin k) : Fin k := if y₀ ∈ Q i then i else i₀
  let B (i : Fin k) := A (j i)
  let Q' (i : Fin k) : Set E := (fun x => x+y₀) ⁻¹' Q (j i)
  have hj (i : Fin k) : y₀ ∈ Q (j i) := by
    dsimp [j]; split_ifs with h
    · exact h
    · exact hi₀
  have hball' (x : E) (hx : x ∈ ball (0:E) r) :
      x+y₀ ∈ ball y₀ R ∩ ⋂ i,O i := by
    apply hball
    simpa [mem_ball,dist_eq_norm] using hx
  have hU' : LipschitzOnWith 1 U' (ball (0:E) r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hU.dist_le_mul _ (hball' x hx).1 _ (hball' y hy).1
    simpa [U',dist_eq_norm,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using h
  have hQ' (i : Fin k) : Convex ℝ (Q' i) := by
    intro x hx y hy a c ha hc hac
    change (a • x+c • y)+y₀ ∈ Q (j i)
    have h := hconv (j i) hx hy ha hc hac
    change a • (x+y₀)+c • (y+y₀) ∈ Q (j i) at h
    rw [smul_add,smul_add,show (a • x+a • y₀)+(c • y+c • y₀) =
      (a • x+c • y)+(a+c) • y₀ by module,hac,one_smul] at h
    exact h
  have hQ0 (i : Fin k) : 0 ∈ Q' i := by simpa [Q'] using hj i
  have hcov' : ball (0:E) r ⊆ ⋃ i,Q' i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (hball' x hx).1)
    have hactive : y₀ ∈ Q i := by
      by_contra h
      have hn := mem_iInter.mp (hball' x hx).2 i
      have hh : x+y₀ ∉ Q i := by simpa [O,h] using hn
      exact hh hi
    exact mem_iUnion.mpr ⟨i,by simpa [Q',j,hactive] using hi⟩
  have hUA' (i : Fin k) (x : E) (hx : x ∈ Q' i ∩ ball (0:E) r) : U' x = B i x := by
    dsimp [U',B]
    rw [hUA (j i) _ ⟨hx.1,(hball' x hx.2).1⟩,
      hUA (j i) _ ⟨hj i,mem_ball_self hR⟩,map_add]
    abel
  obtain ⟨G,C,hG,hn,hh,hC,hcovC,hGC,hGU⟩ :=
    exists_homogeneous_tangent_fan U' r hr hU' Q' B hQ' hQ0 hcov'
      (fun i => hA (j i) (hj i)) hUA'
  exact ⟨r,G,C,B,hr,hG,hn,hh,hC,hcovC,hGC,fun i => ⟨j i,hj i,rfl⟩,hGU⟩

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]

/-- Piecewise-isometric local Lemma 2 in the form needed for the output
of the flat lemma. It needs only the finite closed convex affine cover
and the invertibility condition on incident slopes, not a decomposition
into homogeneous polyhedral cones. -/
theorem MarkedJoin.pl_local_exists_of_affine_cover
    {p : ι → E} {q : ι → F} {U : E → F} (J : MarkedJoin p q U)
    (hJ : 0 < J.weight none) (I : Finset ι)
    (hI : ∀ i, i ∈ I ↔ ‖U J.y-q i‖ = ‖J.y-p i‖)
    (H : Submodule ℝ E) (v : I → H) (V : H →ₗᵢ[ℝ] F) (s : H)
    (hv : ∀ i, (v i:E) = p i.val-J.y)
    (hV : ∀ i, V (v i) = q i.val-U J.y)
    (hs : ∀ i, inner ℝ s (v i) = 1)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (hU : LipschitzOnWith 1 U (ball J.y R₀))
    {k : ℕ} (Q : Fin k → Set E) (A : Fin k → E →L[ℝ] F) (b : Fin k → F)
    (hQ : ∀ i, IsClosed (Q i)) (hconv : ∀ i, Convex ℝ (Q i))
    (hcov : ball J.y R₀ ⊆ ⋃ i,Q i)
    (hA : ∀ i, J.y ∈ Q i → ∀ x, ‖A i x‖ = ‖x‖)
    (hUA : ∀ i, ∀ y ∈ Q i ∩ ball J.y R₀, U y = A i y+b i)
    (hinj : ∀ i, J.y ∈ Q i → Function.Injective (ContinuousLinearMap.id ℝ H -
      V.toLinearMap.adjoint.toContinuousLinearMap.comp ((A i).comp H.subtypeL)))
    (K : Set E) (R : ℝ) (hR : 0 < R)
    (hK : ∀ y ∈ ball J.y R, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → y ∈ K) :
    ∃ δ > 0, ∀ x ∈ ball J.point δ,
      ∃ L : MarkedJoin p q U, L.y ∈ K ∧ 0 < L.weight none ∧ L.point = x := by
  obtain ⟨r,G,C,B,hr,hG,hn,hh,hC,hcovC,hGC,hBA,hGU⟩ :=
    exists_tangent_fan_of_affine_cover U J.y R₀ hR₀ hU Q A b hQ hconv hcov hA hUA
  have hB (i : Fin k) : ‖B i‖ ≤ 1 := by
    obtain ⟨j,hj,hij⟩ := hBA i
    rw [hij]
    apply (A j).opNorm_le_bound zero_le_one
    intro x
    simp [hA j hj x]
  have hBi (i : Fin k) : Function.Injective (ContinuousLinearMap.id ℝ H -
      V.toLinearMap.adjoint.toContinuousLinearMap.comp ((B i).comp H.subtypeL)) := by
    obtain ⟨j,hj,hij⟩ := hBA i
    rw [hij]
    exact hinj j hj
  exact J.pl_local_exists hJ I hI H v V s hv hV hs G hG hn hh C B hC hcovC hB hGC hBi r hr hGU K R hR hK

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]

/-- Relative global Lemma 3 for a finite piecewise-isometric exterior.
The only geometric local inputs are the contact frame, positive exterior
mass, a ball with an affine cover, the full contact inverse, and the
admissibility collar. Consequently no local-homeomorphism or separate
face-compressed inverse construction is required. -/
theorem lemma3_pl_relative_extension {p : ι → E} {q : ι → F} {U : E → F}
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (K : Set E) (hK : IsCompact K) (hU : LipschitzOnWith 1 U K)
    (S : Set E) (hS : IsPreconnected S)
    (hbase : ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point ∈ S)
    {k : ℕ} (Q : Fin k → Set E) (A : Fin k → E →L[ℝ] F) (b : Fin k → F)
    (hQ : ∀ i, IsClosed (Q i)) (hconv : ∀ i, Convex ℝ (Q i))
    (hA : ∀ i x, ‖A i x‖ = ‖x‖)
    (hlocal : ∀ J : MarkedJoin p q U, J.y ∈ K → J.point ∈ S →
      0 < J.weight none ∧
      (∃ (I : Finset ι) (H : Submodule ℝ E) (v : I → H) (V : H →ₗᵢ[ℝ] F) (s : H),
        (∀ i, i ∈ I ↔ ‖U J.y-q i‖ = ‖J.y-p i‖) ∧
        (∀ i, (v i:E) = p i.val-J.y) ∧ (∀ i, V (v i) = q i.val-U J.y) ∧
        (∀ i, inner ℝ s (v i) = 1) ∧
        (∀ i, J.y ∈ Q i → Function.Injective (ContinuousLinearMap.id ℝ H -
          V.toLinearMap.adjoint.toContinuousLinearMap.comp ((A i).comp H.subtypeL)))) ∧
      (∃ R₀ > 0, LipschitzOnWith 1 U (ball J.y R₀) ∧ ball J.y R₀ ⊆ ⋃ i,Q i ∧
        (∀ i, ∀ y ∈ Q i ∩ ball J.y R₀, U y = A i y+b i)) ∧
      (∃ R > 0, ∀ y ∈ ball J.y R, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → y ∈ K)) :
    ∃ P : closure S → F, LipschitzWith 1 P ∧
      (∀ x ∈ closure S, ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x) ∧
      ∀ (J : MarkedJoin p q U) (_hy : J.y ∈ K) (hx : J.point ∈ closure S),
        P ⟨J.point,hx⟩ = J.image := by
  apply lemma3_relative_extension hmarks K hK hU S hS hbase
  intro J hJK hJS
  obtain ⟨hρ,⟨I,H,v,V,s,hI,hv,hV,hs,hinj⟩,⟨R₀,hR₀,hU₀,hcov,hUA⟩,
    R,hR,hRK⟩ := hlocal J hJK hJS
  obtain ⟨δ,hδ,hex⟩ := J.pl_local_exists_of_affine_cover hρ I hI H v V s hv hV hs
    R₀ hR₀ hU₀ Q A b hQ hconv hcov (fun i _ => hA i) hUA hinj K R hR hRK
  exact ⟨ball J.point δ,isOpen_ball,mem_ball_self hδ,fun x hx => by
    obtain ⟨L,hLK,_,hLx⟩ := hex x hx.2
    exact ⟨L,hLK,hLx⟩⟩

end PL

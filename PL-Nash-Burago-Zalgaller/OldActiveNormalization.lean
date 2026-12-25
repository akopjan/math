module

public import OldActiveConfig

@[expose] public section
open Filter Set Topology
open scoped BigOperators RealInnerProductSpace
namespace PL
variable {E W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℝ W] in
/-- Reconstruction at the vanishing mass boundary, (29). All marks of
each side are fixed and active at its respective limiting exterior point.
The uniqueness premise is exactly the old join uniqueness on the source,
including exclusion of a zero exterior mass when the other is positive. -/
theorem limit_cone_normalization_on
    (S : JoinSide ι E W) (T : JoinSide κ E W)
    (m : W →L[ℝ] ℝ)
    (hmS : ∀ i, m (S.q i) = 1) (hmT : ∀ i, m (T.q i) = 1)
    (hmY : m S.Y = 1) (hmZ : m T.Y = 1)
    (x₀ : E) (a₀ : ι → ℝ) (b₀ : κ → ℝ)
    (ha₀ : JoinSide.Valid 0 a₀) (hb₀ : JoinSide.Valid 0 b₀)
    (hx : S.src 0 a₀ = x₀) (hx' : T.src 0 b₀ = x₀)
    (P : E → W) (U : Set E) (hU : U ∈ 𝓝 x₀) (hinj : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      S.src r a ∈ U → T.src s b ∈ U →
      P (S.src r a) = P (T.src s b) → S.src r a = T.src s b)
    (realS : ∀ r a, JoinSide.Valid r a → P (S.src r a) = S.tgt r a)
    (realT : ∀ r a, JoinSide.Valid r a → P (T.src r a) = T.tgt r a)
    (unique : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      0 < r → S.src r a = T.src s b → r = s ∧ S.y = T.y)
    (t : ℝ) (ht : 0 ≤ t)
    (hcone : S.Y - t • T.Y ∈ polyhedralCone (Sum.elim (fun i => -S.q i) T.q)) :
    t = 1 ∧ S.y = T.y := by
  obtain ⟨c,hc,he⟩ := hcone
  let a : ι → ℝ := fun i => c (.inl i)
  let b : κ → ℝ := fun i => c (.inr i)
  have he' : S.tgt 1 a = T.tgt t b := by
    simp [Fintype.sum_sum_type, Finset.sum_neg_distrib] at he
    change -(∑ i, a i • S.q i) + ∑ i, b i • T.q i = S.Y - t • T.Y at he
    unfold JoinSide.tgt
    rw [one_smul]
    apply sub_eq_zero.mp
    rw [show S.Y + ∑ i, a i • S.q i - (t • T.Y + ∑ i, b i • T.q i) =
      (S.Y - t • T.Y) - (-(∑ i, a i • S.q i) + ∑ i, b i • T.q i) by abel, ← he,sub_self]
  let M : ℝ := 1 + ∑ i, a i
  have hM : 0 < M := by
    have h := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hc (.inl i))
    dsimp [M,a]
    linarith
  have hM' : M = t + ∑ i, b i := by
    have h := congrArg m he'
    simp [JoinSide.tgt,map_add,map_sum,map_smul,hmS,hmT,hmY,hmZ,smul_eq_mul] at h
    exact h
  have hsum₀ : ∑ i, a₀ i = 1 := by simpa using ha₀.2.2
  have hsum₀' : ∑ i, b₀ i = 1 := by simpa using hb₀.2.2
  let A : ℝ → ι → ℝ := fun s i => s*a i + (1-s*M)*a₀ i
  let B : ℝ → κ → ℝ := fun s i => s*b i + (1-s*M)*b₀ i
  have hvA (s : ℝ) (hs : 0 ≤ s) (hm : s*M ≤ 1) : JoinSide.Valid s (A s) := by
    refine ⟨hs,fun i => add_nonneg (mul_nonneg hs (hc (.inl i))) (mul_nonneg (sub_nonneg.mpr hm) (ha₀.2.1 i)),?_⟩
    simp only [A,Finset.sum_add_distrib,← Finset.mul_sum,hsum₀,mul_one]
    dsimp [M]
    ring
  have hvB (s : ℝ) (hs : 0 ≤ s) (hm : s*M ≤ 1) : JoinSide.Valid (s*t) (B s) := by
    refine ⟨mul_nonneg hs ht,fun i => add_nonneg (mul_nonneg hs (hc (.inr i))) (mul_nonneg (sub_nonneg.mpr hm) (hb₀.2.1 i)),?_⟩
    simp only [B,Finset.sum_add_distrib,← Finset.mul_sum,hsum₀',mul_one,hM']
    ring
  have limA : Tendsto (fun s : ℝ => S.src s (A s)) (𝓝 0) (𝓝 x₀) := by
    have h : Continuous (fun s : ℝ => S.src s (A s)) := by
      unfold JoinSide.src A
      fun_prop
    have h0 : S.src 0 (A 0) = x₀ := by simpa [A] using hx
    rw [← h0]
    exact h.continuousAt
  have limB : Tendsto (fun s : ℝ => T.src (s*t) (B s)) (𝓝 0) (𝓝 x₀) := by
    have h : Continuous (fun s : ℝ => T.src (s*t) (B s)) := by
      unfold JoinSide.src B
      fun_prop
    have h0 : T.src (0*t) (B 0) = x₀ := by simpa [B] using hx'
    rw [← h0]
    exact h.continuousAt
  have hmLim : ∀ᶠ s : ℝ in 𝓝[>] 0, s*M < 1 := by
    have h : Tendsto (fun s : ℝ => s*M) (𝓝[>] 0) (𝓝 (0*M)) :=
      (continuous_id.mul continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by simp)
  have ex : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi (0 : ℝ) ∧ s*M < 1 ∧
      S.src s (A s) ∈ U ∧ T.src (s*t) (B s) ∈ U := by
    filter_upwards [self_mem_nhdsWithin,hmLim,
      (limA.mono_left nhdsWithin_le_nhds) hU,(limB.mono_left nhdsWithin_le_nhds) hU] with s h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨s,hs,hm,hsU,htU⟩ := ex.exists
  have hs' : 0 < s := hs
  have hvalidA := hvA s hs'.le hm.le
  have hvalidB := hvB s hs'.le hm.le
  have hbase : S.tgt 0 a₀ = T.tgt 0 b₀ := by
    rw [← realS 0 a₀ ha₀,← realT 0 b₀ hb₀,hx,hx']
  have hA : S.tgt s (A s) = s • S.tgt 1 a + (1-s*M) • S.tgt 0 a₀ := by
    simp only [JoinSide.tgt,A,add_smul,mul_smul,Finset.sum_add_distrib,
      ← Finset.smul_sum,smul_add,one_smul,zero_smul,zero_add]
    abel
  have hB : T.tgt (s*t) (B s) = s • T.tgt t b + (1-s*M) • T.tgt 0 b₀ := by
    simp only [JoinSide.tgt,B,add_smul,mul_smul,Finset.sum_add_distrib,
      ← Finset.smul_sum,smul_add,zero_smul,zero_add]
    abel
  have hP : P (S.src s (A s)) = P (T.src (s*t) (B s)) := by
    rw [realS _ _ hvalidA,realT _ _ hvalidB,hA,hB,he',hbase]
  obtain ⟨hmass,hy⟩ := unique _ _ _ _ hvalidA hvalidB hs' (hinj _ _ _ _ hvalidA hvalidB hsU htU hP)
  exact ⟨by exact (mul_left_cancel₀ hs'.ne' (by simpa using hmass.symm : s*t = s*1)),hy⟩


omit [FiniteDimensional ℝ W] in
/-- The full limiting argument at positive and vanishing exterior masses.
In the positive case old source uniqueness alone suffices. In the zero
case the cone reconstruction uses local injectivity of the old map. -/
theorem normalization_of_limits_on
    (S : JoinSide ι E W) (T : JoinSide κ E W)
    (m : W →L[ℝ] ℝ)
    (hmS : ∀ i, m (S.q i) = 1) (hmT : ∀ i, m (T.q i) = 1)
    (hmY : m S.Y = 1) (hmZ : m T.Y = 1)
    (x₀ : E) (a₀ : ι → ℝ) (b₀ : κ → ℝ)
    (r t : ℝ) (ht : 0 ≤ t)
    (ha₀ : JoinSide.Valid r a₀) (hb₀ : JoinSide.Valid (r*t) b₀)
    (hx : S.src r a₀ = x₀) (hx' : T.src (r*t) b₀ = x₀)
    (P : E → W) (U : Set E) (hU : U ∈ 𝓝 x₀) (hinj : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      S.src r a ∈ U → T.src s b ∈ U →
      P (S.src r a) = P (T.src s b) → S.src r a = T.src s b)
    (realS : ∀ r a, JoinSide.Valid r a → P (S.src r a) = S.tgt r a)
    (realT : ∀ r a, JoinSide.Valid r a → P (T.src r a) = T.tgt r a)
    (unique : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      0 < r → S.src r a = T.src s b → r = s ∧ S.y = T.y)
    (hcone : S.Y - t • T.Y ∈ polyhedralCone (Sum.elim (fun i => -S.q i) T.q)) :
    t = 1 ∧ S.y = T.y := by
  rcases ha₀.1.eq_or_lt with h | h
  · subst r
    simp only [zero_mul] at hb₀ hx'
    exact limit_cone_normalization_on S T m hmS hmT hmY hmZ x₀ a₀ b₀
      ha₀ hb₀ hx hx' P U hU hinj realS realT unique t ht hcone
  · obtain ⟨he,hy⟩ := unique r a₀ (r*t) b₀ ha₀ hb₀ h (hx.trans hx'.symm)
    exact ⟨mul_left_cancel₀ h.ne' (by simpa using he.symm : r*t = r*1),hy⟩

/-- A sequential version of (29). The compactness step supplies the
convergent subsequence and both limiting active lists. Source coincidence
may be supplied independently, e.g. by uniform convergence to an embedding.
For localization use the identity as the old map, in homogeneous coordinates. -/
theorem normalization_sequence_on
    (S : JoinSide ι E W) (T : JoinSide κ E W)
    (m : W →L[ℝ] ℝ)
    (hmS : ∀ i, m (S.q i) = 1) (hmT : ∀ i, m (T.q i) = 1)
    (hmY : m S.Y = 1) (hmZ : m T.Y = 1)
    (x₀ : E) (P : E → W) (U : Set E) (hU : U ∈ 𝓝 x₀) (hinj : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      S.src r a ∈ U → T.src s b ∈ U →
      P (S.src r a) = P (T.src s b) → S.src r a = T.src s b)
    (realS : ∀ r a, JoinSide.Valid r a → P (S.src r a) = S.tgt r a)
    (realT : ∀ r a, JoinSide.Valid r a → P (T.src r a) = T.tgt r a)
    (unique : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      0 < r → S.src r a = T.src s b → r = s ∧ S.y = T.y)
    (y z : ℕ → E) (Y Z : ℕ → W) (ρ σ : ℕ → ℝ) (a : ℕ → ι → ℝ) (b : ℕ → κ → ℝ)
    (r t : ℝ) (a₀ : ι → ℝ) (b₀ : κ → ℝ)
    (hy : Tendsto y atTop (𝓝 S.y)) (hz : Tendsto z atTop (𝓝 T.y))
    (hY : Tendsto Y atTop (𝓝 S.Y)) (hZ : Tendsto Z atTop (𝓝 T.Y))
    (hρ : Tendsto ρ atTop (𝓝 r)) (ht : Tendsto (fun n => σ n / ρ n) atTop (𝓝 t))
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i)))
    (hb : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)))
    (hpos : ∀ n, 0 < ρ n)
    (hva : ∀ n, JoinSide.Valid (ρ n) (a n)) (hvb : ∀ n, JoinSide.Valid (σ n) (b n))
    (hx : Tendsto (fun n => ρ n • y n + ∑ i, a n i • S.p i) atTop (𝓝 x₀))
    (hx' : Tendsto (fun n => σ n • z n + ∑ j, b n j • T.p j) atTop (𝓝 x₀))
    (he : ∀ n, ρ n • Y n + ∑ i, a n i • S.q i =
      σ n • Z n + ∑ j, b n j • T.q j) :
    t = 1 ∧ S.y = T.y := by
  have hσ : Tendsto σ atTop (𝓝 (r*t)) := by
    have h := hρ.mul ht
    convert h using 1
    ext n
    field_simp [(hpos n).ne']
  have ht₀ : 0 ≤ t := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n => div_nonneg (hvb n).1 (hpos n).le)
  have hsumA := hρ.add (tendsto_finsetSum Finset.univ fun i _ => ha i)
  have hsumB := hσ.add (tendsto_finsetSum Finset.univ fun i _ => hb i)
  have htotalA : r + ∑ i, a₀ i = 1 := tendsto_nhds_unique hsumA
    (by simpa only [funext fun n => (hva n).2.2] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
  have htotalB : r*t + ∑ i, b₀ i = 1 := tendsto_nhds_unique hsumB
    (by simpa only [funext fun n => (hvb n).2.2] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
  have hvalidA : JoinSide.Valid r a₀ :=
    ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hρ (Eventually.of_forall fun n => (hva n).1),
      fun i => le_of_tendsto_of_tendsto tendsto_const_nhds (ha i) (Eventually.of_forall fun n => (hva n).2.1 i),htotalA⟩
  have hvalidB : JoinSide.Valid (r*t) b₀ :=
    ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hσ (Eventually.of_forall fun n => (hvb n).1),
      fun i => le_of_tendsto_of_tendsto tendsto_const_nhds (hb i) (Eventually.of_forall fun n => (hvb n).2.1 i),htotalB⟩
  have hsrcA : S.src r a₀ = x₀ := tendsto_nhds_unique
    ((hρ.smul hy).add (tendsto_finsetSum Finset.univ fun i _ => (ha i).smul tendsto_const_nhds)) hx
  have hsrcB : T.src (r*t) b₀ = x₀ := tendsto_nhds_unique
    ((hσ.smul hz).add (tendsto_finsetSum Finset.univ fun i _ => (hb i).smul tendsto_const_nhds)) hx'
  exact normalization_of_limits_on S T m hmS hmT hmY hmZ x₀ a₀ b₀ r t ht₀
    hvalidA hvalidB hsrcA hsrcB P U hU hinj realS realT unique
    (normalization_cone_limit S.q T.q Y Z S.Y T.Y ρ σ a b t hY hZ ht hpos
      (fun n => (hva n).2.1) (fun n => (hvb n).2.1) he)

end PL

namespace PL
open Set Filter Topology
open scoped BigOperators

abbrev HomTarget (N : ℕ) := WithLp 2 (PL.𝔼 N × ℝ)

def homLift {N : ℕ} (y : PL.𝔼 N) : HomTarget N := WithLp.toLp 2 (y,1)

def homMass (N : ℕ) : HomTarget N →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (PL.𝔼 N) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PL.𝔼 N) ℝ).toContinuousLinearMap

def homProj (N : ℕ) : HomTarget N →L[ℝ] PL.𝔼 N := (ContinuousLinearMap.fst ℝ (PL.𝔼 N) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PL.𝔼 N) ℝ).toContinuousLinearMap

theorem homLift_injective {N : ℕ} : Function.Injective (@homLift N) := by
  intro x y h
  exact congrArg (homProj N) h

theorem homLift_continuous {N : ℕ} : Continuous (@homLift N) := by
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (PL.𝔼 N) ℝ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

theorem homLift_sum {N : ℕ} {ι : Type*} [Fintype ι] (y : PL.𝔼 N)
    (p : ι → PL.𝔼 N) (r : ℝ) (a : ι → ℝ) (hv : JoinSide.Valid r a) :
    homLift (r • y + ∑ i,a i • p i) = r • homLift y + ∑ i,a i • homLift (p i) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (PL.𝔼 N) ℝ).injective
  apply Prod.ext
  · change homProj N (homLift (r • y + ∑ i,a i • p i)) = homProj N (r • homLift y + ∑ i,a i • homLift (p i))
    simp only [map_add,map_sum,map_smul]
    rfl
  · change homMass N (homLift (r • y + ∑ i,a i • p i)) = homMass N (r • homLift y + ∑ i,a i • homLift (p i))
    simp only [map_add,map_sum,map_smul]
    change 1 = r * 1 + ∑ i,a i * 1
    simpa only [mul_one] using hv.2.2.symm

noncomputable section
namespace OldActiveConfig
variable {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} {σ θ : X.K.faces}
    {ι κ : Type*} [Fintype ι] [Fintype κ]

def side (G : OldActiveConfig st σ ι) : JoinSide ι (PL.𝔼 X.m) (HomTarget N) :=
  ⟨G.p,homLift ∘ G.q,G.y.val,homLift G.Y⟩

def ambientImage (st : SkeletonState X N axis) (x : PL.𝔼 X.m) : HomTarget N := by
  classical
  exact if hx : x ∈ X.K.space then homLift (st.P ⟨x,hx⟩) else homLift 0

theorem ambientImage_point (G : OldActiveConfig st σ ι) (r : ℝ) (a : ι → ℝ)
    (hv : JoinSide.Valid r a) :
    ambientImage st (G.side.src r a) = G.side.tgt r a := by
  change ambientImage st (G.point r a) = _
  have hmem : G.point r a ∈ X.K.space := (G.pointX r a hv).property
  unfold ambientImage
  rw [dif_pos hmem]
  change homLift (st.P (G.pointX r a hv)) = _
  rw [G.image_point r a hv,homLift_sum _ _ _ _ hv]
  rfl

/-- Local injectivity is needed only for valid source combinations. -/
theorem local_ambientImage (G : OldActiveConfig st σ ι) (H : OldActiveConfig st θ κ)
    (x₀ : X) : ∃ U : Set (PL.𝔼 X.m), U ∈ 𝓝 x₀.val ∧
    (∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      G.side.src r a ∈ U → H.side.src s b ∈ U →
      ambientImage st (G.side.src r a) = ambientImage st (H.side.src s b) →
      G.side.src r a = H.side.src s b) := by
  obtain ⟨O,hO,hxO,hinj⟩ := st.P_locInj x₀
  obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp hO
  have hxU : x₀.val ∈ U := by rw [← Set.mem_preimage,hpre]; exact hxO
  have hlocal : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      G.side.src r a ∈ U → H.side.src s b ∈ U →
      ambientImage st (G.side.src r a) = ambientImage st (H.side.src s b) →
      G.side.src r a = H.side.src s b := by
    intro r a s b ha hb hG hH he
    change G.point r a = H.point s b
    have h₁ : G.pointX r a ha ∈ O := by rw [← hpre]; exact hG
    have h₂ : H.pointX s b hb ∈ O := by rw [← hpre]; exact hH
    have hg : G.point r a ∈ X.K.space := (G.pointX r a ha).property
    have hh : H.point s b ∈ X.K.space := (H.pointX s b hb).property
    change ambientImage st (G.point r a) = ambientImage st (H.point s b) at he
    unfold ambientImage at he
    rw [dif_pos hg,dif_pos hh] at he
    exact congrArg Subtype.val (hinj h₁ h₂ (homLift_injective he))
  exact ⟨U,hU.mem_nhds hxU,hlocal⟩

/-- Local injectivity on the polyhedron, not on its ambient Euclidean
space, suffices for the cone argument. -/
theorem normalized_limits (G : OldActiveConfig st σ ι) (H : OldActiveConfig st θ κ)
    (hmax : (∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
      (∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) ∨
      (∀ ω, ω ⊂ θ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
      (∀ ω ∈ X.K.faces, θ.val ⊆ ω → ω = θ.val))
    (x₀ : X) (a₀ : ι → ℝ) (b₀ : κ → ℝ) (r t : ℝ) (ht : 0 ≤ t)
    (ha : JoinSide.Valid r a₀) (hb : JoinSide.Valid (r*t) b₀)
    (hx : G.point r a₀ = x₀.val) (hx' : H.point (r*t) b₀ = x₀.val)
    (hcone : G.side.Y - t • H.side.Y ∈
      polyhedralCone (Sum.elim (fun i => -G.side.q i) H.side.q)) :
    t = 1 ∧ G.y = H.y := by
  obtain ⟨U,hU,hlocal⟩ := G.local_ambientImage H x₀
  obtain ⟨ht',hy⟩ := normalization_of_limits_on G.side H.side (homMass N)
    (fun _ => rfl) (fun _ => rfl) rfl rfl x₀.val a₀ b₀ r t ht ha hb hx hx'
    (ambientImage st) U hU hlocal G.ambientImage_point H.ambientImage_point
    (fun r a s b ha hb hr he => by
      obtain ⟨_,hm,hy⟩ := G.maximal_source_unique H hmax r a s b ha hb hr he
      exact ⟨hm,congrArg Subtype.val hy⟩) hcone
  exact ⟨ht',Subtype.ext hy⟩

/-- Equality of the limiting exterior points now forces equality of the
simplex labels; no global compatibility between exterior charts is needed. -/
theorem face_eq_of_exterior_eq (G : OldActiveConfig st σ ι) (H : OldActiveConfig st θ κ)
    (hmax : (∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
      (∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) ∨
      (∀ ω, ω ⊂ θ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
      (∀ ω ∈ X.K.faces, θ.val ⊆ ω → ω = θ.val))
    (he : G.y = H.y) : σ = θ := by
  have ha : JoinSide.Valid 1 (0 : ι → ℝ) := by simp [JoinSide.Valid]
  have hb : JoinSide.Valid 1 (0 : κ → ℝ) := by simp [JoinSide.Valid]
  have hG : G.point 1 0 = G.y.val := by simp [point]
  have hH : H.point 1 0 = H.y.val := by simp [point]
  exact (G.maximal_source_unique H hmax 1 0 1 0 ha hb zero_lt_one
    (by rw [hG,hH,he])).1

/-- Sequential normalization for actual old active configurations. The
homogeneous coordinate is supplied automatically by the valid weights. -/
theorem normalized_sequence (G : OldActiveConfig st σ ι) (H : OldActiveConfig st θ κ)
    (hmax : (∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
      (∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) ∨
      (∀ ω, ω ⊂ θ.val → ω ∈ X.K.faces → ω ∈ st.S) ∧
      (∀ ω ∈ X.K.faces, θ.val ⊆ ω → ω = θ.val))
    (x₀ : X) (y z : ℕ → PL.𝔼 X.m) (Y Z : ℕ → PL.𝔼 N)
    (ρ s : ℕ → ℝ) (a : ℕ → ι → ℝ) (b : ℕ → κ → ℝ)
    (r t : ℝ) (a₀ : ι → ℝ) (b₀ : κ → ℝ)
    (hy : Tendsto y atTop (𝓝 G.y.val)) (hz : Tendsto z atTop (𝓝 H.y.val))
    (hY : Tendsto Y atTop (𝓝 G.Y)) (hZ : Tendsto Z atTop (𝓝 H.Y))
    (hρ : Tendsto ρ atTop (𝓝 r)) (ht : Tendsto (fun n => s n / ρ n) atTop (𝓝 t))
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i)))
    (hb : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)))
    (hpos : ∀ n, 0 < ρ n)
    (hva : ∀ n, JoinSide.Valid (ρ n) (a n)) (hvb : ∀ n, JoinSide.Valid (s n) (b n))
    (hx : Tendsto (fun n => ρ n • y n + ∑ i, a n i • G.p i) atTop (𝓝 x₀.val))
    (hx' : Tendsto (fun n => s n • z n + ∑ j, b n j • H.p j) atTop (𝓝 x₀.val))
    (he : ∀ n, ρ n • Y n + ∑ i, a n i • G.q i =
      s n • Z n + ∑ j, b n j • H.q j) :
    σ = θ ∧ t = 1 ∧ G.y = H.y := by
  obtain ⟨U,hU,hlocal⟩ := G.local_ambientImage H x₀
  have hhom (n : ℕ) : ρ n • homLift (Y n) + ∑ i,a n i • G.side.q i =
      s n • homLift (Z n) + ∑ i,b n i • H.side.q i := by
    change ρ n • homLift (Y n) + ∑ i,a n i • homLift (G.q i) =
      s n • homLift (Z n) + ∑ i,b n i • homLift (H.q i)
    rw [← homLift_sum _ _ _ _ (hva n),← homLift_sum _ _ _ _ (hvb n),he n]
  obtain ⟨ht',hy'⟩ := normalization_sequence_on G.side H.side (homMass N)
    (fun _ => rfl) (fun _ => rfl) rfl rfl x₀.val (ambientImage st) U hU hlocal
    G.ambientImage_point H.ambientImage_point
    (fun r a s b ha hb hr he => by
      obtain ⟨_,hm,hy⟩ := G.maximal_source_unique H hmax r a s b ha hb hr he
      exact ⟨hm,congrArg Subtype.val hy⟩)
    y z (homLift ∘ Y) (homLift ∘ Z) ρ s a b r t a₀ b₀ hy hz
    (homLift_continuous.continuousAt.tendsto.comp hY)
    (homLift_continuous.continuousAt.tendsto.comp hZ)
    hρ ht ha hb hpos hva hvb hx hx' hhom
  have he' : G.y = H.y := Subtype.ext hy'
  exact ⟨G.face_eq_of_exterior_eq H hmax he',ht',he'⟩


/-- A processed second side can be any fixed finite affine cell. Its
external weight is identically zero. The cone normalization would force
that zero weight to have positive ratio, a contradiction.

The only input about the processed cell is its realization by the old
map and containment in a single processed simplex. -/
theorem no_processed_collision_sequence
    (G : OldActiveConfig st σ ι)
    (T : JoinSide κ (PL.𝔼 X.m) (HomTarget N))
    (ω : Finset (PL.𝔼 X.m)) (hω : ω ∈ st.S)
    (hmT : ∀ i, homMass N (T.q i) = 1) (hmZ : homMass N T.Y = 1)
    (memT : ∀ r b, JoinSide.Valid r b → T.src r b ∈ simplex ω)
    (realT : ∀ r b, JoinSide.Valid r b → ambientImage st (T.src r b) = T.tgt r b)
    (x₀ : X) (y : ℕ → PL.𝔼 X.m) (Y : ℕ → PL.𝔼 N)
    (ρ : ℕ → ℝ) (a : ℕ → ι → ℝ) (b : ℕ → κ → ℝ)
    (r : ℝ) (a₀ : ι → ℝ) (b₀ : κ → ℝ)
    (hy : Tendsto y atTop (𝓝 G.y.val)) (hY : Tendsto Y atTop (𝓝 G.Y))
    (hρ : Tendsto ρ atTop (𝓝 r))
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i)))
    (hb : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)))
    (hpos : ∀ n, 0 < ρ n)
    (hva : ∀ n, JoinSide.Valid (ρ n) (a n)) (hvb : ∀ n, JoinSide.Valid 0 (b n))
    (hx : Tendsto (fun n => ρ n • y n + ∑ i, a n i • G.p i) atTop (𝓝 x₀.val))
    (hx' : Tendsto (fun n => T.src 0 (b n)) atTop (𝓝 x₀.val))
    (he : ∀ n, ρ n • homLift (Y n) + ∑ i,a n i • G.side.q i = T.tgt 0 (b n)) :
    False := by
  obtain ⟨O,hO,hxO,hinj⟩ := st.P_locInj x₀
  obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp hO
  have hxU : x₀.val ∈ U := by rw [← Set.mem_preimage,hpre]; exact hxO
  have hlocal : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      G.side.src r a ∈ U → T.src s b ∈ U →
      ambientImage st (G.side.src r a) = ambientImage st (T.src s b) →
      G.side.src r a = T.src s b := by
    intro r a s b ha hb hG hT he
    have hg : G.side.src r a ∈ X.K.space := (G.pointX r a ha).property
    have ht : T.src s b ∈ X.K.space := X.K.convexHull_subset_space (st.S_sub ω hω) (memT s b hb)
    have h₁ : (⟨G.side.src r a,hg⟩ : X) ∈ O := by rw [← hpre]; exact hG
    have h₂ : (⟨T.src s b,ht⟩ : X) ∈ O := by rw [← hpre]; exact hT
    unfold ambientImage at he
    rw [dif_pos hg,dif_pos ht] at he
    exact congrArg Subtype.val (hinj h₁ h₂ (homLift_injective he))
  have hunique : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      0 < r → G.side.src r a = T.src s b → r = s ∧ G.side.y = T.y := by
    intro r a s b ha hb hp he
    exfalso
    change G.point r a = T.src s b at he
    exact G.positive_outside r a ha hp ω hω (he.symm ▸ memT s b hb)
  obtain ⟨hzero,_⟩ := normalization_sequence_on G.side T (homMass N)
    (fun _ => rfl) hmT rfl hmZ x₀.val (ambientImage st) U (hU.mem_nhds hxU)
    hlocal G.ambientImage_point realT hunique
    y (fun _ => T.y) (homLift ∘ Y) (fun _ => T.Y) ρ (fun _ => 0) a b r 0 a₀ b₀
    hy tendsto_const_nhds (homLift_continuous.continuousAt.tendsto.comp hY)
    tendsto_const_nhds hρ (by simpa only [zero_div] using tendsto_const_nhds)
    ha hb hpos hva hvb hx hx' he
  exact zero_ne_one hzero


end OldActiveConfig
end
end PL

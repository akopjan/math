module

public import FanProjection

@[expose] public section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {E W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A fixed list of old marks and one limiting external point. The target
coordinates include the homogeneous coordinate (equal to one). -/
structure JoinSide (ι E W : Type*) where
  p : ι → E
  q : ι → W
  y : E
  Y : W

namespace JoinSide
variable {ι : Type*} [Fintype ι]

def src (S : JoinSide ι E W) (r : ℝ) (a : ι → ℝ) :=
  r • S.y + ∑ i, a i • S.p i

def tgt (S : JoinSide ι E W) (r : ℝ) (a : ι → ℝ) :=
  r • S.Y + ∑ i, a i • S.q i

def Valid (r : ℝ) (a : ι → ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, 0 ≤ a i) ∧ r + ∑ i, a i = 1

end JoinSide

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℝ W] in
/-- Reconstruction at the vanishing mass boundary, (29). All marks of
each side are fixed and active at its respective limiting exterior point.
The uniqueness premise is exactly the old join uniqueness on the source,
including exclusion of a zero exterior mass when the other is positive. -/
theorem limit_cone_normalization
    (S : JoinSide ι E W) (T : JoinSide κ E W)
    (m : W →L[ℝ] ℝ)
    (hmS : ∀ i, m (S.q i) = 1) (hmT : ∀ i, m (T.q i) = 1)
    (hmY : m S.Y = 1) (hmZ : m T.Y = 1)
    (x₀ : E) (a₀ : ι → ℝ) (b₀ : κ → ℝ)
    (ha₀ : JoinSide.Valid 0 a₀) (hb₀ : JoinSide.Valid 0 b₀)
    (hx : S.src 0 a₀ = x₀) (hx' : T.src 0 b₀ = x₀)
    (P : E → W) (U : Set E) (hU : U ∈ 𝓝 x₀) (hinj : Set.InjOn P U)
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
  obtain ⟨hmass,hy⟩ := unique _ _ _ _ hvalidA hvalidB hs' (hinj hsU htU hP)
  exact ⟨by exact (mul_left_cancel₀ hs'.ne' (by simpa using hmass.symm : s*t = s*1)),hy⟩


omit [FiniteDimensional ℝ W] in
/-- Exact equality of two weighted images gives the conic relation of
(29) before taking any limit. No individual normalized weight is bounded. -/
theorem normalization_cone_of_eq
    (p : ι → W) (q : κ → W) (u v : W) (r s : ℝ)
    (hr : 0 < r) (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (he : r • u + ∑ i, a i • p i = s • v + ∑ j, b j • q j) :
    u - (s/r) • v ∈ polyhedralCone (Sum.elim (fun i => -p i) q) := by
  refine ⟨Sum.elim (fun i => a i/r) (fun j => b j/r),?_ ,?_⟩
  · intro i
    cases i with
    | inl j => exact div_nonneg (ha j) hr.le
    | inr j => exact div_nonneg (hb j) hr.le
  · have hh := congrArg (fun x : W => r⁻¹ • x) he
    simp only [smul_add,smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at hh
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv, mul_comm _ r⁻¹,
      ← smul_smul,← Finset.smul_sum,smul_neg,Finset.sum_neg_distrib]
    rw [smul_smul]
    have hEq : u - (r⁻¹ * s) • v =
        -(r⁻¹ • ∑ i, a i • p i) + r⁻¹ • ∑ j, b j • q j := by
      apply sub_eq_zero.mp
      rw [show u - (r⁻¹ * s) • v - (-(r⁻¹ • ∑ i, a i • p i) + r⁻¹ • ∑ j, b j • q j) =
        (u + r⁻¹ • ∑ i, a i • p i) - ((r⁻¹ * s) • v + r⁻¹ • ∑ j, b j • q j) by abel,hh,sub_self]
    simpa [smul_neg] using hEq.symm

/-- Closedness passes the conic relation to the limiting external points.
The ratio and the external points are the only limiting quantities needed. -/
theorem normalization_cone_limit
    (p : ι → W) (q : κ → W) (u v : ℕ → W) (u₀ v₀ : W)
    (r s : ℕ → ℝ) (a : ℕ → ι → ℝ) (b : ℕ → κ → ℝ) (t : ℝ)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (ht : Tendsto (fun n => s n/r n) atTop (𝓝 t))
    (hr : ∀ n, 0 < r n)
    (ha : ∀ n i, 0 ≤ a n i) (hb : ∀ n j, 0 ≤ b n j)
    (he : ∀ n, r n • u n + ∑ i, a n i • p i =
      s n • v n + ∑ j, b n j • q j) :
    u₀ - t • v₀ ∈ polyhedralCone (Sum.elim (fun i => -p i) q) := by
  classical
  apply (isClosed_polyhedralCone_general _).mem_of_tendsto (hu.sub (ht.smul hv))
  exact Eventually.of_forall (fun n => normalization_cone_of_eq p q _ _ _ _
    (hr n) _ _ (ha n) (hb n) (he n))

omit [FiniteDimensional ℝ W] in
/-- The full limiting argument at positive and vanishing exterior masses.
In the positive case old source uniqueness alone suffices. In the zero
case the cone reconstruction uses local injectivity of the old map. -/
theorem normalization_of_limits
    (S : JoinSide ι E W) (T : JoinSide κ E W)
    (m : W →L[ℝ] ℝ)
    (hmS : ∀ i, m (S.q i) = 1) (hmT : ∀ i, m (T.q i) = 1)
    (hmY : m S.Y = 1) (hmZ : m T.Y = 1)
    (x₀ : E) (a₀ : ι → ℝ) (b₀ : κ → ℝ)
    (r t : ℝ) (ht : 0 ≤ t)
    (ha₀ : JoinSide.Valid r a₀) (hb₀ : JoinSide.Valid (r*t) b₀)
    (hx : S.src r a₀ = x₀) (hx' : T.src (r*t) b₀ = x₀)
    (P : E → W) (U : Set E) (hU : U ∈ 𝓝 x₀) (hinj : Set.InjOn P U)
    (realS : ∀ r a, JoinSide.Valid r a → P (S.src r a) = S.tgt r a)
    (realT : ∀ r a, JoinSide.Valid r a → P (T.src r a) = T.tgt r a)
    (unique : ∀ r a s b, JoinSide.Valid r a → JoinSide.Valid s b →
      0 < r → S.src r a = T.src s b → r = s ∧ S.y = T.y)
    (hcone : S.Y - t • T.Y ∈ polyhedralCone (Sum.elim (fun i => -S.q i) T.q)) :
    t = 1 ∧ S.y = T.y := by
  rcases ha₀.1.eq_or_lt with h | h
  · subst r
    simp only [zero_mul] at hb₀ hx'
    exact limit_cone_normalization S T m hmS hmT hmY hmZ x₀ a₀ b₀
      ha₀ hb₀ hx hx' P U hU hinj realS realT unique t ht hcone
  · obtain ⟨he,hy⟩ := unique r a₀ (r*t) b₀ ha₀ hb₀ h (hx.trans hx'.symm)
    exact ⟨mul_left_cancel₀ h.ne' (by simpa using he.symm : r*t = r*1),hy⟩

omit [FiniteDimensional ℝ W] in
/-- First line of (56) without bounds on individual normalized old weights.
The affine inverse on the active mark list is encoded by a linear map on
homogeneous target coordinates. -/
theorem grouped_source_normalization
    (p : ι → E) (q : ι → W) (p' : κ → E) (q' : κ → W)
    (B : W →L[ℝ] E) (hB : ∀ i, B (q i) = p i) (hB' : ∀ j, B (q' j) = p' j)
    (u v : ℕ → E) (U V : ℕ → W) (r s : ℕ → ℝ)
    (a : ℕ → ι → ℝ) (b : ℕ → κ → ℝ)
    (u₀ : E) (U₀ : W)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 u₀))
    (hU : Tendsto U atTop (𝓝 U₀)) (hV : Tendsto V atTop (𝓝 U₀))
    (ht : Tendsto (fun n => s n/r n) atTop (𝓝 1)) (hr : ∀ n, 0 < r n)
    (he : ∀ n, r n • U n + ∑ i, a n i • q i =
      s n • V n + ∑ j, b n j • q' j) :
    Tendsto (fun n => (r n)⁻¹ •
      ((r n • u n + ∑ i, a n i • p i) -
        (s n • v n + ∑ j, b n j • p' j))) atTop (𝓝 0) := by
  have eq (n : ℕ) : (r n)⁻¹ •
      ((r n • u n + ∑ i, a n i • p i) - (s n • v n + ∑ j, b n j • p' j)) =
      (u n - B (U n)) - (s n/r n) • (v n - B (V n)) := by
    have hh := congrArg B (he n)
    simp only [map_add,map_smul,map_sum,hB,hB'] at hh
    have haux : ∑ i, a n i • p i - ∑ j, b n j • p' j =
      s n • B (V n) - r n • B (U n) := by
      apply sub_eq_zero.mp
      rw [show ∑ i, a n i • p i - ∑ j, b n j • p' j -
          (s n • B (V n) - r n • B (U n)) =
          (r n • B (U n) + ∑ i, a n i • p i) -
          (s n • B (V n) + ∑ j, b n j • p' j) by abel,hh,sub_self]
    rw [show r n • u n + ∑ i, a n i • p i - (s n • v n + ∑ j, b n j • p' j) =
      (r n • u n - s n • v n) + (∑ i, a n i • p i - ∑ j, b n j • p' j) by abel,haux]
    simp only [smul_add,smul_sub,smul_smul,inv_mul_cancel₀ (hr n).ne',one_smul,div_eq_mul_inv]
    rw [mul_comm (s n) (r n)⁻¹]
    abel
  simp_rw [eq]
  have h := (hu.sub (B.continuous.tendsto U₀ |>.comp hU)).sub
    (ht.smul (hv.sub (B.continuous.tendsto U₀ |>.comp hV)))
  simpa using h


/-- A sequential version of (29). The compactness step supplies the
convergent subsequence and both limiting active lists. Source coincidence
may be supplied independently, e.g. by uniform convergence to an embedding.
For localization use the identity as the old map, in homogeneous coordinates. -/
theorem normalization_sequence
    (S : JoinSide ι E W) (T : JoinSide κ E W)
    (m : W →L[ℝ] ℝ)
    (hmS : ∀ i, m (S.q i) = 1) (hmT : ∀ i, m (T.q i) = 1)
    (hmY : m S.Y = 1) (hmZ : m T.Y = 1)
    (x₀ : E) (P : E → W) (U : Set E) (hU : U ∈ 𝓝 x₀) (hinj : Set.InjOn P U)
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
  exact normalization_of_limits S T m hmS hmT hmY hmZ x₀ a₀ b₀ r t ht₀
    hvalidA hvalidB hsrcA hsrcB P U hU hinj realS realT unique
    (normalization_cone_limit S.q T.q Y Z S.Y T.Y ρ σ a b t hY hZ ht hpos
      (fun n => (hva n).2.1) (fun n => (hvb n).2.1) he)

end PL

namespace PL
open scoped RealInnerProductSpace
variable {E F G W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The inverse affine frame on the common old list extends linearly to
homogeneous coordinates. This supplies B in grouped_source_normalization. -/
theorem exists_homogeneous_inverse
    (L : G →ₗᵢ[ℝ] E) (V : G →ₗᵢ[ℝ] F)
    (π : W →L[ℝ] F) (m : W →L[ℝ] ℝ) (y₀ : E) (Y₀ : F) :
    ∃ B : W →L[ℝ] E, ∀ (q : W) (z : G),
      m q = 1 → π q = Y₀ + V z → B q = y₀ + L z := by
  let B := L.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint ∘L
    (π - m.smulRight Y₀) + m.smulRight y₀
  refine ⟨B,fun q z hm hq => ?_⟩
  have h := congrArg (fun f : G →L[ℝ] G => f z) V.adjoint_comp_self
  change V.toContinuousLinearMap.adjoint (V z) = z at h
  simp [B,hm,hq,h,add_comm]

omit [CompleteSpace F] in
/-- Any isometric join is realized by a short map agreeing with its support.
This is valid for positive and zero exterior mass, and does not require
affine independence or a unique list of mark weights. -/
theorem MarkedJoin.realized_by_short {ι : Type*} [Fintype ι]
    {p : ι → E} {q : ι → F} {U : E → F}
    (J : MarkedJoin p q U) (v : F)
    (hv : ∀ i, 0 < J.weight i → ‖J.target i-v‖ ≤ ‖J.source i-J.point‖) :
    J.image = v := by
  have h := supported_join_defect J.weight (fun _ : Unit => (1:ℝ))
    J.source (fun _ => J.point) J.target (fun _ => v)
    J.total (by simp) J.nonneg (by simp)
    J.internal_exact (by intro i j _ _; simp) (fun i _ hi _ => hv i hi) none ()
  have hn : 0 ≤ J.weight none * 1 *
      (‖J.source none-J.point‖^2 - ‖J.target none-v‖^2) := by
    by_cases hpos : 0 < J.weight none
    · exact mul_nonneg (mul_nonneg (J.nonneg _) zero_le_one)
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hv _ hpos) 2))
    · simp [le_antisymm (le_of_not_gt hpos) (J.nonneg _)]
  have he : 0 ≤ -(‖J.image-v‖^2) := by
    simpa [MarkedJoin.point,MarkedJoin.image,barycenter] using hn.trans h
  have hz : ‖J.image-v‖ = 0 := by nlinarith [sq_nonneg ‖J.image-v‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

omit [CompleteSpace G] in
/-- A normalized signed sum controls every affine perturbation of the
contact differences. This is the reason individual weight differences in
(31) need not be bounded. -/
theorem affine_contact_error {ι : Type*} [Fintype ι]
    (α : ι → G) (ℓ : G →L[ℝ] ℝ) (hℓ : ∀ i, ℓ (α i) = 1)
    (a b c d : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, c i ≤ 0) (hd : ∀ i, d i ≤ 0)
    (hca : ∀ i, a i*c i = 0) (hdb : ∀ i, b i*d i = 0)
    (z e : G) (k ρ : ℝ) (hρ : 0 < ρ)
    (he : ∀ i, c i-d i = ⟪α i,z + e⟫ + k) :
    let w := ρ⁻¹ • ∑ i, (b i-a i) • α i
    ⟪w,z⟫ ≤ ‖w‖ * (‖e‖ + |k| * ‖ℓ‖) := by
  intro w
  have hsum := complementary_slackness_sum a b c d ha hb hc hd hca hdb
  simp_rw [he,mul_add] at hsum
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at hsum
  have hw : ⟪w,z+e⟫ = ρ⁻¹ * ∑ i, (b i-a i)*⟪α i,z+e⟫ := by
    simp [w,real_inner_smul_left,sum_inner]
  have hmass : ℓ w = ρ⁻¹ * ∑ i, (b i-a i) := by
    simp [w,map_smul,map_sum,hℓ,smul_eq_mul]
  have h := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hρ.le) hsum
  rw [mul_add,← hw,show ρ⁻¹ * ((∑ i, (b i-a i))*k) = (ρ⁻¹ * ∑ i, (b i-a i))*k by ring,
    ← hmass,inner_add_right] at h
  have h₁ := (neg_le_abs _).trans (abs_real_inner_le_norm w e)
  have h₂ : -(ℓ w*k) ≤ ‖ℓ‖ * ‖w‖ * |k| := (neg_le_abs (ℓ w*k)).trans (by
    rw [abs_mul,← Real.norm_eq_abs (ℓ w)]
    exact mul_le_mul_of_nonneg_right (ℓ.le_opNorm w) (abs_nonneg _))
  linarith only [h,h₁,h₂,show ‖w‖*(‖e‖+|k| *‖ℓ‖) =
    ‖w‖*‖e‖+‖ℓ‖*‖w‖*|k| by ring]

end PL

namespace PL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Affine simplex heights commute with grouped joins. -/
theorem grouped_height (h : E →ᵃ[ℝ] ℝ) (y : E) (p : ι → E)
    (r : ℝ) (a : ι → ℝ) (ht : r + ∑ i, a i = 1) :
    h (r • y + ∑ i, a i • p i) = r*h y + ∑ i, a i*h (p i) := by
  let v : Option ι → E := fun i => i.elim y p
  let w : Option ι → ℝ := fun i => i.elim r a
  have hw : ∑ i, w i = 1 := by rw [Fintype.sum_option]; exact ht
  have he := Finset.map_affineCombination (s := Finset.univ) v w hw h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw] at he
  simpa [Fintype.sum_option,v,w,Function.comp_def,smul_eq_mul] using he

/-- Second line of (56), expressed in affine heights of a simplex.
The lower estimate holds for every face. The upper estimate holds for
a common zero height of the old marks, or in the absence of old mass. -/
theorem grouped_height_bounds {κ : Type*} [Fintype κ]
    (h : κ → E →ᵃ[ℝ] ℝ) (y : E) (p : ι → E)
    (r : ℝ) (a : ι → ℝ) (ht : JoinSide.Valid r a) (d M : ℝ)
    (hy : ∀ j, d ≤ h j y ∧ h j y ≤ M) (hp : ∀ j i, 0 ≤ h j (p i))
    (hz : ∃ j, ∀ i, 0 < a i → h j (p i) = 0)
    (x : E) (hx : x = r • y + ∑ i, a i • p i) :
    (∀ j, r*d ≤ h j x) ∧ ∃ j, h j x ≤ r*M := by
  constructor
  · intro j
    rw [hx,grouped_height _ _ _ _ _ ht.2.2]
    exact (mul_le_mul_of_nonneg_left (hy j).1 ht.1).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (ht.2.1 i) (hp j i)))
  · obtain ⟨j,hj⟩ := hz
    refine ⟨j,?_⟩
    rw [hx,grouped_height _ _ _ _ _ ht.2.2]
    have he : ∑ i, a i * h j (p i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases (ht.2.1 i).eq_or_lt with hi | hi
      · simp [← hi]
      · simp [hj i hi]
    rw [he,add_zero]
    exact mul_le_mul_of_nonneg_left (hy j).2 ht.1

/-- A normalized external argument in an interpolated formal representation
stays in the common small ball, even if the two masses approach zero at
different rates. Used to localize all intermediate points in §12. -/
theorem interpolated_group_bound
    (u v x₀ : E) (r s t d : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : ‖u-x₀‖ ≤ d) (hv : ‖v-x₀‖ ≤ d) :
    let m := (1-t)*r+t*s
    0 < m ∧ ‖m⁻¹ • (((1-t)*r) • u + (t*s) • v) - x₀‖ ≤ d := by
  intro m
  have ha : 0 ≤ (1-t)*r := mul_nonneg (sub_nonneg.mpr ht.2) hr.le
  have hb : 0 ≤ t*s := mul_nonneg ht.1 hs.le
  have hm : 0 < m := by
    by_cases h : t = 0
    · simpa [m,h] using hr
    · exact add_pos_of_nonneg_of_pos ha (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hs)
  refine ⟨hm,?_⟩
  have he : m⁻¹ • (((1-t)*r) • u + (t*s) • v) - x₀ =
      m⁻¹ • (((1-t)*r) • (u-x₀) + (t*s) • (v-x₀)) := by
    simp only [smul_sub,smul_add, smul_smul]
    have h : m⁻¹*((1-t)*r)+m⁻¹*(t*s) = 1 := by
      rw [← mul_add]
      exact inv_mul_cancel₀ hm.ne'
    rw [show (m⁻¹*((1-t)*r)) • u - (m⁻¹*((1-t)*r)) • x₀ +
        ((m⁻¹*(t*s)) • v - (m⁻¹*(t*s)) • x₀) =
        (m⁻¹*((1-t)*r)) • u + (m⁻¹*(t*s)) • v -
        (m⁻¹*((1-t)*r)+m⁻¹*(t*s)) • x₀ by rw [add_smul]; abel,
        h,one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm)]
  have hnorm : ‖((1-t)*r) • (u-x₀) + (t*s) • (v-x₀)‖ ≤ ((1-t)*r)*d + (t*s)*d := (norm_add_le (((1-t)*r) • (u-x₀)) ((t*s) • (v-x₀))).trans
    (by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb))
  calc
    _ ≤ m⁻¹ * (((1-t)*r)*d + (t*s)*d) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hm.le)
    _ = d := by rw [← add_mul,← mul_assoc,show (1-t)*r+t*s = m from rfl,inv_mul_cancel₀ hm.ne',one_mul]

end PL

namespace PL
open scoped RealInnerProductSpace
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Expanding around the common old external point, the change in each
contact defect is affine in its active contact coordinate. -/
theorem contact_centered_difference
    (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (α : G) (x x' : E) (Y Y' : F) :
    let c := fun (x : E) (Y : F) => (‖Y-V α‖^2 - ‖x-L α‖^2)/2
    c x Y - c x' Y' =
      ⟪α,L.adjoint (x-x')-V.adjoint (Y-Y')⟫ +
      (‖Y‖^2-‖Y'‖^2-‖x‖^2+‖x'‖^2)/2 := by
  dsimp
  rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,inner_sub_right,inner_sub_right]
  simp only [norm_sub_sq_real,real_inner_comm (L α) x,real_inner_comm (L α) x',
    real_inner_comm (V α) Y,real_inner_comm (V α) Y']
  ring

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The common quadratic remainder of the centered contact expansion. -/
theorem squared_norm_difference_bound (x x' : E) :
    |‖x‖^2-‖x'‖^2| ≤ (‖x‖+‖x'‖)*‖x-x'‖ := by
  rw [show ‖x‖^2-‖x'‖^2 = (‖x‖+‖x'‖)*(‖x‖-‖x'‖) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

/-- Equation (31) with a quantitative error measured by the centered
arguments and images. Extra affine errors can be handled by
affine_contact_error before using the same bound. -/
theorem centered_complementarity {ι : Type*} [Fintype ι]
    (L : G →L[ℝ] E) (V : G →L[ℝ] F)
    (α : ι → G) (ℓ : G →L[ℝ] ℝ) (hℓ : ∀ i, ℓ (α i) = 1)
    (x x' : E) (Y Y' : F) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hc : ∀ i, (‖Y-V (α i)‖^2 - ‖x-L (α i)‖^2)/2 ≤ 0)
    (hd : ∀ i, (‖Y'-V (α i)‖^2 - ‖x'-L (α i)‖^2)/2 ≤ 0)
    (hca : ∀ i, a i*((‖Y-V (α i)‖^2 - ‖x-L (α i)‖^2)/2) = 0)
    (hdb : ∀ i, b i*((‖Y'-V (α i)‖^2 - ‖x'-L (α i)‖^2)/2) = 0) :
    let w := ρ⁻¹ • ∑ i, (b i-a i) • α i
    ⟪w,L.adjoint (x-x')-V.adjoint (Y-Y')⟫ ≤
      ‖w‖ * (((‖Y‖+‖Y'‖)*‖Y-Y'‖ + (‖x‖+‖x'‖)*‖x-x'‖)/2 * ‖ℓ‖) := by
  intro w
  let k := (‖Y‖^2-‖Y'‖^2-‖x‖^2+‖x'‖^2)/2
  have h := affine_contact_error α ℓ hℓ a b
    (fun i => (‖Y-V (α i)‖^2 - ‖x-L (α i)‖^2)/2)
    (fun i => (‖Y'-V (α i)‖^2 - ‖x'-L (α i)‖^2)/2)
    ha hb hc hd hca hdb (L.adjoint (x-x')-V.adjoint (Y-Y')) 0 k ρ hρ
    (fun i => by simpa [k] using contact_centered_difference L V (α i) x x' Y Y')
  dsimp only at h
  rw [norm_zero,zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ℓ)) (norm_nonneg w))
  unfold k
  rw [show ‖Y‖^2-‖Y'‖^2-‖x‖^2+‖x'‖^2 = (‖Y‖^2-‖Y'‖^2)-(‖x‖^2-‖x'‖^2) by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (abs_sub _ _).trans (add_le_add (squared_norm_difference_bound Y Y')
    (squared_norm_difference_bound x x'))

end PL

namespace PL
open scoped BigOperators
open Geometry
/-- Specialization to the actual induction state. Any valid representation
in a simplex gives P at its argument, including on the old skeleton. -/
theorem SkeletonState.realize_active_join {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis) (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    {ι : Type*} [Fintype ι] (idx : ι → Fin st.numMarks)
    (x y : X) (hx : x.val ∈ simplex σ.val) (hy : y.val ∈ simplex σ.val)
    (hadm : X.chart σ y.val ∈ st.extAdm σ)
    (hface : ∀ i, (st.marks (idx i)).p ∈ simplex σ.val)
    (hcontact : ∀ i, contactDefect X σ (st.extMap σ) (st.marks (idx i)) (X.chart σ y.val) = 0)
    (r : ℝ) (a : ι → ℝ) (hv : JoinSide.Valid r a)
    (he : X.chart σ x.val = r • X.chart σ y.val +
      ∑ i, a i • X.chart σ (st.marks (idx i)).p) :
    st.P x = r • st.extMap σ (X.chart σ y.val) + ∑ i, a i • (st.marks (idx i)).q := by
  classical
  let p := fun i => X.chart σ (st.marks (idx i)).p
  let q := fun i => (st.marks (idx i)).q
  have hc (i : ι) : ‖st.extMap σ (X.chart σ y.val)-q i‖ =
      ‖X.chart σ y.val-p i‖ := by
    have h := hcontact i
    unfold contactDefect at h
    rw [dist_eq_norm,dist_eq_norm] at h
    change 1/2 * (‖st.extMap σ (X.chart σ y.val)-q i‖^2 - ‖X.chart σ y.val-p i‖^2) = 0 at h
    nlinarith [norm_nonneg (st.extMap σ (X.chart σ y.val)-q i),
      norm_nonneg (X.chart σ y.val-p i)]
  have hrigid (i j : ι) : ‖p i-p j‖ = ‖q i-q j‖ := by
    have hi : idx i ∈ Finset.univ.filter (fun i =>
      (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ y.val) = 0) := by
      simp [hface,hcontact]
    have hj : idx j ∈ Finset.univ.filter (fun i =>
      (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ y.val) = 0) := by
      simp [hface,hcontact]
    obtain ⟨_,_,_,_,h⟩ := st.active_in_processed_face σ hσ _ hadm ⟨_,hi⟩
    simpa only [dist_eq_norm, p, q] using (h _ hi _ hj).symm
  let J : MarkedJoin p q (st.extMap σ) := {
    y := X.chart σ y.val
    weight := fun i => i.elim r a
    nonneg := fun i => by cases i with
      | none => exact hv.1
      | some i => exact hv.2.1 i
    total := by rw [Fintype.sum_option]; exact hv.2.2
    admissible := fun i => (hc i).le
    contact := fun i _ => hc i
    rigid := fun i j _ _ => hrigid i j }
  have hJ : J.point = X.chart σ x.val := by
    simpa [J,MarkedJoin.point,barycenter,MarkedJoin.source,Fintype.sum_option,p] using he.symm
  have hreal := J.realized_by_short (st.P x) (by
    intro i _
    rw [hJ]
    cases i with
    | none =>
      have h := st.P_short σ y x hy hx
      rw [st.P_eq_extMap σ hσ y hy hadm,dist_eq_norm,dist_eq_norm] at h
      simpa [J,MarkedJoin.source,MarkedJoin.target] using h
    | some i =>
      have h := st.P_short σ ⟨(st.marks (idx i)).p,(st.marks (idx i)).mem_space⟩ x (hface i) hx
      rw [← st.marks_eq_P (idx i),dist_eq_norm,dist_eq_norm] at h
      simpa [J,MarkedJoin.source,MarkedJoin.target,p,q] using h)
  simpa [J,MarkedJoin.image,barycenter,MarkedJoin.target,Fintype.sum_option,q] using hreal.symm

end PL

namespace PL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- An actual simplex face contains every positive-weight point of a
convex combination lying in it. This is essential when two limiting
representations are initially given in different incident simplices. -/
theorem positive_weight_mem_face {ι : Type*} [Fintype ι]
    (σ τ : Finset E) (hσ : AffineIndependent ℝ ((↑) : σ → E)) (hτ : τ ⊆ σ)
    (p : ι → E) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i = 1)
    (hp : ∀ i, p i ∈ convexHull ℝ (σ : Set E))
    (hx : ∑ i, a i • p i ∈ convexHull ℝ (τ : Set E))
    (i : ι) (hi : 0 < a i) : p i ∈ convexHull ℝ (τ : Set E) := by
  classical
  choose w hw hws hwp using fun i => Finset.mem_convexHull'.mp (hp i)
  obtain ⟨v,hv,hvs,hvp⟩ := Finset.mem_convexHull'.mp hx
  let A : E → ℝ := fun x => ∑ j, a j*w j x
  let B : E → ℝ := fun x => if x ∈ τ then v x else 0
  have hA : ∑ x ∈ σ, A x = 1 := by
    unfold A
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, hws, mul_one] using ht
  have hB : ∑ x ∈ σ, B x = 1 := by
    rw [← Finset.sum_subset hτ (fun x _ hx => by simp [B,hx])]
    simpa [B] using hvs
  have hAp : ∑ x ∈ σ, A x • x = ∑ j, a j • p j := by
    unfold A
    simp only [Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum,hwp]
  have hBp : ∑ x ∈ σ, B x • x = ∑ j, a j • p j := by
    rw [← Finset.sum_subset hτ (fun x _ hx => by simp [B,hx])]
    simpa [B] using hvp
  have he := hσ.eq_of_sum_eq_sum_subtype (hA.trans hB.symm) (hAp.trans hBp.symm)
  have hz : ∀ x ∈ σ, x ∉ τ → w i x = 0 := by
    intro x hx hxt
    have h := he x hx
    have hzero : A x = 0 := by simpa [B,hxt] using h
    have hn : a i*w i x ≤ A x :=
      Finset.single_le_sum (fun j _ => mul_nonneg (ha j) (hw j x hx)) (Finset.mem_univ i)
    exact le_antisymm (nonpos_of_mul_nonpos_right (hn.trans_eq hzero) hi) (hw i x hx)
  apply Finset.mem_convexHull'.mpr
  refine ⟨w i,fun x hx => hw i x (hτ hx),?_,?_⟩
  · rw [Finset.sum_subset hτ hz]
    exact hws i
  · rw [Finset.sum_subset hτ (fun x hx hxt => by rw [hz x hx hxt,zero_smul])]
    exact hwp i

end PL

namespace PL
open Geometry
/-- A positive support point belongs to both incident simplices when the
represented point lies in their intersection. -/
theorem positive_weight_mem_common_face {n : ℕ} (X : Polyhedron n)
    (σ τ : X.K.faces) {ι : Type*} [Fintype ι]
    (p : ι → PL.𝔼 X.m) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i = 1)
    (hp : ∀ i, p i ∈ simplex σ.val)
    (hx : ∑ i, a i • p i ∈ simplex σ.val ∩ simplex τ.val)
    (i : ι) (hi : 0 < a i) : p i ∈ simplex σ.val ∩ simplex τ.val := by
  classical
  have he : simplex σ.val ∩ simplex τ.val = simplex (σ.val ∩ τ.val) := by
    unfold simplex
    rw [X.K.convexHull_inter_convexHull σ.property τ.property,Finset.coe_inter]
  rw [he] at hx ⊢
  exact positive_weight_mem_face σ.val _ (X.K.indep σ.property)
    Finset.inter_subset_left p a ha ht hp hx i hi

/-- In a genuine positive-mass old representation the argument is outside
S. This excludes the zero-mass alternative in old source uniqueness.
Ambient coordinates here refer to the common realization of the complex. -/
theorem SkeletonState.positive_join_outside_processed {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis) (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    {ι : Type*} [Fintype ι]
    (p : ι → PL.𝔼 X.m) (a : ι → ℝ)
    (y : PL.𝔼 X.m) (hy : y ∈ simplex σ.val)
    (hadm : X.chart σ y ∈ st.extAdm σ)
    (r : ℝ) (hr : 0 < r) (hv : JoinSide.Valid r a)
    (hp : ∀ i, p i ∈ simplex σ.val) (ω : Finset (PL.𝔼 X.m)) (hω : ω ∈ st.S) :
    r • y + ∑ i, a i • p i ∉ simplex ω := by
  intro hx
  let P : Option ι → PL.𝔼 X.m := fun i => i.elim y p
  let w : Option ι → ℝ := fun i => i.elim r a
  have hw : ∑ i, w i = 1 := by rw [Fintype.sum_option]; exact hv.2.2
  have hn (i : Option ι) : 0 ≤ w i := by cases i with
    | none => exact hv.1
    | some i => exact hv.2.1 i
  have hP (i : Option ι) : P i ∈ simplex σ.val := by cases i with
    | none => exact hy
    | some i => exact hp i
  have hC : ∑ i, w i • P i ∈ simplex σ.val := by
    unfold simplex
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact convexHull_min (show Set.range P ⊆ convexHull ℝ (σ.val : Set (PL.𝔼 X.m)) from by rintro _ ⟨i,rfl⟩; exact hP i) (convex_convexHull ℝ _) (affineCombination_mem_convexHull (fun i _ => hn i) hw)
  have hC' : ∑ i, w i • P i ∈ simplex ω := by simpa [Fintype.sum_option,P,w] using hx
  exact st.extAdm_disjoint_S σ hσ y hy hadm ω hω
    (positive_weight_mem_common_face X σ ⟨ω,st.S_sub ω hω⟩ P w hn hw hP ⟨hC,hC'⟩ none hr).2

end PL

namespace PL
open Geometry
/-- A chart equality lifts to an equality of convex combinations in the
common ambient realization. This justifies using the previous two lemmas
for representations originally given in the metric chart. -/
theorem Polyhedron.lift_join_chart {n : ℕ} (X : Polyhedron n)
    (σ : X.K.faces) {ι : Type*} [Fintype ι]
    (x y : PL.𝔼 X.m) (hx : x ∈ simplex σ.val) (hy : y ∈ simplex σ.val)
    (p : ι → PL.𝔼 X.m) (hp : ∀ i, p i ∈ simplex σ.val)
    (r : ℝ) (a : ι → ℝ) (hv : JoinSide.Valid r a)
    (he : X.chart σ x = r • X.chart σ y + ∑ i, a i • X.chart σ (p i)) :
    x = r • y + ∑ i, a i • p i := by
  let P : Option ι → PL.𝔼 X.m := fun i => i.elim y p
  let w : Option ι → ℝ := fun i => i.elim r a
  have hw : ∑ i, w i = 1 := by rw [Fintype.sum_option]; exact hv.2.2
  have hn (i : Option ι) : 0 ≤ w i := by cases i with
    | none => exact hv.1
    | some i => exact hv.2.1 i
  have hP (i : Option ι) : P i ∈ simplex σ.val := by cases i with
    | none => exact hy
    | some i => exact hp i
  have hC : ∑ i, w i • P i ∈ simplex σ.val := by
    unfold simplex
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact convexHull_min (show Set.range P ⊆ convexHull ℝ (σ.val : Set (PL.𝔼 X.m)) from by rintro _ ⟨i,rfl⟩; exact hP i) (convex_convexHull ℝ _) (affineCombination_mem_convexHull (fun i _ => hn i) hw)
  have hmap := Finset.map_affineCombination (s := Finset.univ) P w hw (X.chart σ)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw] at hmap
  have hC' : r • y + ∑ i, a i • p i ∈ simplex σ.val := by simpa [Fintype.sum_option,P,w] using hC
  have hmap' : X.chart σ (r • y + ∑ i, a i • p i) =
      r • X.chart σ y + ∑ i, a i • X.chart σ (p i) := by
    simpa [Fintype.sum_option,P,w,Function.comp_def] using hmap
  exact X.faithful σ hx hC' (he.trans hmap'.symm)

end PL

namespace PL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The external weight is determined by the source alone once the
exterior point is fixed. All participating marks lie in one proper face
and the exterior point is outside that face. The two lists can differ. -/
theorem simplex_external_mass_unique
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ τ : Finset E) (hσ : AffineIndependent ℝ ((↑) : σ → E)) (hτ : τ ⊆ σ)
    (y : E) (hy : y ∈ convexHull ℝ (σ : Set E)) (hy' : y ∉ convexHull ℝ (τ : Set E))
    (p : ι → E) (q : κ → E) (hp : ∀ i, p i ∈ convexHull ℝ (τ : Set E))
    (hq : ∀ j, q j ∈ convexHull ℝ (τ : Set E))
    (r s : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : r + ∑ i, a i = 1) (hb : s + ∑ j, b j = 1)
    (he : r • y + ∑ i, a i • p i = s • y + ∑ j, b j • q j) :
    r = s := by
  classical
  obtain ⟨w,hw,hws,hwy⟩ := Finset.mem_convexHull'.mp hy
  choose u hu hus hup using fun i => Finset.mem_convexHull'.mp (hp i)
  choose v hv hvs hvq using fun j => Finset.mem_convexHull'.mp (hq j)
  let A : E → ℝ := fun x => if x ∈ τ then ∑ i, a i*u i x else 0
  let B : E → ℝ := fun x => if x ∈ τ then ∑ j, b j*v j x else 0
  have hA : ∑ x ∈ σ, A x = ∑ i, a i := by
    rw [← Finset.sum_subset hτ (fun x _ hxt => by simp [A,hxt])]
    simp only [A,Finset.sum_ite_mem,Finset.inter_self]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,hus]
  have hB : ∑ x ∈ σ, B x = ∑ i, b i := by
    rw [← Finset.sum_subset hτ (fun x _ hxt => by simp [B,hxt])]
    simp only [B,Finset.sum_ite_mem,Finset.inter_self]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,hvs]
  have hAp : ∑ x ∈ σ, A x • x = ∑ i, a i • p i := by
    rw [← Finset.sum_subset hτ (fun x _ hxt => by simp [A,hxt])]
    calc
      _ = ∑ x ∈ τ, ∑ i, (a i*u i x) • x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [A,hx,Finset.sum_smul]
      _ = _ := by rw [Finset.sum_comm]; simp [mul_smul,← Finset.smul_sum,hup]
  have hBp : ∑ x ∈ σ, B x • x = ∑ i, b i • q i := by
    rw [← Finset.sum_subset hτ (fun x _ hxt => by simp [B,hxt])]
    calc
      _ = ∑ x ∈ τ, ∑ i, (b i*v i x) • x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [B,hx,Finset.sum_smul]
      _ = _ := by rw [Finset.sum_comm]; simp [mul_smul,← Finset.smul_sum,hvq]
  have hsum : ∑ x ∈ σ, (r*w x + A x) = ∑ x ∈ σ, (s*w x + B x) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hws,mul_one,hA,hB,ha,hb]
  have hpoint : ∑ x ∈ σ, (r*w x + A x) • x =
      ∑ x ∈ σ, (s*w x + B x) • x := by
    simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,hwy,hAp,hBp,he]
  have hcoef := hσ.eq_of_sum_eq_sum_subtype hsum hpoint
  have hex : ∃ x ∈ σ, x ∉ τ ∧ w x ≠ 0 := by
    by_contra! h
    apply hy'
    refine Finset.mem_convexHull'.mpr ⟨w,fun x hx => hw x (hτ hx),?_,?_⟩
    · rw [Finset.sum_subset hτ h]
      exact hws
    · rw [Finset.sum_subset hτ (fun x hx hxt => by rw [h x hx hxt,zero_smul])]
      exact hwy
  obtain ⟨x,hx,hxt,hn⟩ := hex
  have hh := hcoef x hx
  simp [A,B,hxt] at hh
  exact hh.resolve_right hn

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Old source uniqueness of the exterior point for distinct supported
lists. Once the two representations have been restricted to their common
simplex, the strict exterior-to-exterior term forces their endpoints to
coincide. No global local-homeomorphism argument is repeated. -/
theorem MarkedJoin.exterior_unique_distinct {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → E} {q : ι → F} {p' : κ → E} {q' : κ → F}
    {U : E → F} (J : MarkedJoin p q U) (K : MarkedJoin p' q' U)
    (hcross : ∀ i j, 0 < J.weight i → 0 < K.weight j →
      ‖J.target i-K.target j‖ ≤ ‖J.source i-K.source j‖)
    (hshort : J.y ≠ K.y → ‖U J.y-U K.y‖ < ‖J.y-K.y‖)
    (hJ : 0 < J.weight none) (hK : 0 < K.weight none)
    (he : J.point = K.point) : J.y = K.y := by
  by_contra hn
  have h := supported_join_defect J.weight K.weight J.source K.source J.target K.target
    J.total K.total J.nonneg K.nonneg J.internal_exact K.internal_exact hcross none none
  change J.weight none*K.weight none*(‖J.y-K.y‖^2-‖U J.y-U K.y‖^2) ≤
    ‖J.point-K.point‖^2-‖J.image-K.image‖^2 at h
  have hp : 0 < ‖J.y-K.y‖^2-‖U J.y-U K.y‖^2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (hshort hn) (norm_nonneg _) (by norm_num : 2 ≠ 0))
  rw [he,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_sub] at h
  exact (not_lt_of_ge (h.trans (neg_nonpos.mpr (sq_nonneg _)))) (mul_pos (mul_pos hJ hK) hp)

end PL

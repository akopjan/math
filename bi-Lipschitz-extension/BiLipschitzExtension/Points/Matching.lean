module

public import BiLipschitzExtension.Geometry.Paste
public import BiLipschitzExtension.Collar.Dilation
public import BiLipschitzExtension.Points.Packing
public import BiLipschitzExtension.Points.Coloring
public import BiLipschitzExtension.Points.Clearance

@[expose] public section
noncomputable section

open Set

namespace BiLipschitzExtension

private theorem move_one {n : ℕ} (u v : E n) {β : ℝ} (hβ : 0 < β) (hstep : dist u v ≤ β/2) :
    ∃ T : E n ≃ₜ E n, BL 2 univ T ∧ T u = v ∧ EqOn T id (Metric.ball u β)ᶜ := by
  let w (x : E n) := max (1 - dist x u / β) 0
  let p (x : E n) := w x • (v-u)
  have hp (x y : E n) : dist (p x) (p y) ≤ dist x y / 2 := by
    have hb : |w x - w y| ≤ dist x y / β := by
      dsimp [w]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show 1 - dist x u / β - (1-dist y u/β) = (dist y u-dist x u)/β by ring,
        abs_div, abs_of_pos hβ]
      exact div_le_div_of_nonneg_right (by simpa only [dist_comm y x] using abs_dist_sub_le y x u) hβ.le
    rw [dist_eq_norm, show p x-p y=(w x-w y) • (v-u) from (sub_smul _ _ _).symm,
      norm_smul,Real.norm_eq_abs,← dist_eq_norm,dist_comm v u]
    calc
      _ ≤ dist x y / β * (β/2) := mul_le_mul hb hstep dist_nonneg (by positivity)
      _ = _ := by field_simp
  obtain ⟨T,hT,ht⟩ := perturb p hp
  refine ⟨T,hT,?_ ,?_⟩
  · rw [ht]
    simp [p,w]
  · intro x hx
    have he : β ≤ dist x u := le_of_not_gt hx
    have hz : 1-dist x u/β ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hβ).mpr (by simpa using he))
    simp [ht,p,w,max_eq_right hz]

private theorem bl_homeo_trans {n : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g : E n ≃ₜ E n) (hf : BL A univ f) (hg : BL B univ g) :
    BL (A*B) univ (f.trans g) := bl_comp (f := (f : E n → E n)) (g := (g : E n → E n)) hA hB hf hg

private theorem bl_id {n : ℕ} : BL 1 univ (Homeomorph.refl (E n)) := by
  intro x _ y _
  exact ⟨by simp,by simp⟩

private theorem ball_disjoint_of_ge_sum {n : ℕ} (x y : E n) (r : ℝ) (h : 2*r ≤ dist x y) :
    Disjoint (Metric.ball x r) (Metric.ball y r) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  have ht := dist_triangle_right x y z
  rw [dist_comm x z,dist_comm y z] at ht
  exact (not_lt_of_ge h) (ht.trans_lt (by linarith [Metric.mem_ball.mp hz,Metric.mem_ball.mp hw]))

/-- A small first shift puts sources a uniform distance from all targets. -/
private theorem shift_sources {n : ℕ} (hn : 1 ≤ n) (ι : Type) (a b : ι → E n)
    (ha : Sep 1 a) (hb : Sep 1 b) :
    ∃ c : ι → E n, Sep (9/10) c ∧
      (∀ i, dist (c i) (a i) ≤ 1/20) ∧
      (∀ i j, 1/25 ≤ dist (c i) (b j)) ∧
      ∃ T : E n ≃ₜ E n, BL 2 univ T ∧ ∀ i, T (a i) = c i := by
  classical
  let e : E n := EuclideanSpace.single ⟨0,by omega⟩ (1/20)
  have he : ‖e‖ = 1/20 := by norm_num [e,Real.norm_eq_abs]
  have ht (i : ι) : ∃ c : E n, dist c (a i) ≤ 1/20 ∧ ∀ j, 1/25 ≤ dist c (b j) := by
    let x := a i+e
    let y := a i-e
    have hx : dist x (a i) = 1/20 := by simp [x,dist_eq_norm,he]
    have hy : dist y (a i) = 1/20 := by simp [y,he]
    have hxy : dist x y = 1/10 := by
      rw [dist_eq_norm,show x-y = (2:ℝ) • e by dsimp [x,y]; module,
        norm_smul,he]
      norm_num
    by_cases h₁ : ∀ j, 1/25 ≤ dist x (b j)
    · exact ⟨x,hx.le,h₁⟩
    · refine ⟨y,hy.le,?_⟩
      push Not at h₁
      obtain ⟨j,hj⟩ := h₁
      intro k
      by_contra! hk
      have hEq : j = k := by
        by_contra hne
        have hSep := hb j k hne
        have htri₁ := dist_triangle (b j) x (b k)
        have htri₂ := dist_triangle x y (b k)
        rw [dist_comm (b j) x] at htri₁
        linarith
      subst k
      have htri := dist_triangle_right x y (b j)
      linarith
  choose c hc hcb using ht
  have hSep : Sep (9/10) c := by
    intro i j hne
    have htri₁ := dist_triangle (a i) (c i) (a j)
    have htri₂ := dist_triangle (c i) (c j) (a j)
    rw [dist_comm (a i) (c i)] at htri₁
    linarith [ha i j hne,hc i,hc j]
  have hi (i : ι) := move_one (a i) (c i) (β:=1/4) (by norm_num)
    (by rw [dist_comm]; linarith [hc i])
  choose F hF hFc hOut using hi
  let U := fun i => Metric.ball (a i) (1/4)
  have hDis : Pairwise (fun i j => Disjoint (U i) (U j)) :=
    fun i j hij => ball_disjoint_of_ge_sum _ _ _ (by linarith [ha i j hij])
  obtain ⟨T,hT,hTOn,_⟩ := paste U F 2 (by norm_num) (fun _ => Metric.isOpen_ball) hDis
    (fun i => ⟨hF i,hOut i⟩)
  exact ⟨c,hSep,hc,hcb,T,hT,fun i => (hTOn i (Metric.mem_ball_self (by norm_num))).trans (hFc i)⟩

/-- Compose a finite chain of elementary moves along a piecewise linear path. -/
private theorem move_chain {n : ℕ} (p : ℕ → E n) (β : ℝ) (hβ : 0 < β)
    (C Z : Set (E n)) (k : ℕ)
    (hstep : ∀ i < k, dist (p i) (p (i+1)) ≤ β/2)
    (hBall : ∀ i < k, Metric.ball (p i) β ⊆ C)
    (hObs : ∀ i < k, Disjoint Z (Metric.ball (p i) β)) :
    ∃ T : E n ≃ₜ E n, BL ((2:ℝ)^k) univ T ∧ T (p 0) = p k ∧
      EqOn T id Cᶜ ∧ EqOn T id Z := by
  induction k with
  | zero => exact ⟨Homeomorph.refl _, by simpa using (bl_id (n:=n)), rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT,hTp,hTc,hTz⟩ := ih
      (fun i hi => hstep i (by omega)) (fun i hi => hBall i (by omega)) (fun i hi => hObs i (by omega))
    obtain ⟨S,hS,hSp,hSfix⟩ := move_one (p k) (p (k+1)) hβ (hstep k (by omega))
    refine ⟨T.trans S, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]
      exact bl_homeo_trans (by positivity) (by norm_num) T S hT hS
    · simp [hTp,hSp]
    · intro x hx
      have hTx : T x = x := hTc hx
      have hSx : S x = x := hSfix (fun hy => hx (hBall k (by omega) hy))
      simp [hTx,hSx]
    · intro x hx
      have hTx : T x = x := hTz hx
      have hSx : S x = x := hSfix (fun hy => disjoint_left.mp (hObs k (by omega)) hx hy)
      simp [hTx,hSx]


private theorem norm_onSeg_le {n : ℕ} (x y : E n) {B t : ℝ} (hx : ‖x‖ ≤ B)
    (hy : ‖y‖ ≤ B) (ht : t ∈ Icc (0:ℝ) 1) : ‖onSeg x y t‖ ≤ B := by
  simp only [onSeg]
  calc
    _ ≤ ‖(1-t) • x‖ + ‖t • y‖ := norm_add_le _ _
    _ = (1-t)*‖x‖ + t*‖y‖ := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    _ ≤ (1-t)*B + t*B := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hy ht.1)
    _ = B := by ring

private theorem move_segment {n : ℕ} (o x y : E n) (B β ξ : ℝ) (Z : Set (E n)) (k : ℕ)
    (_hB : 0 ≤ B) (hβ : 0 < β) (hβ' : β ≤ 1) (hξ : β ≤ ξ)
    (hk : 0 < k) (hstep : 2*B ≤ β/2*(k:ℝ))
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hZ : ∀ z ∈ Z, ∀ t ∈ Icc (0:ℝ) 1, ξ ≤ dist z (o + onSeg x y t)) :
    ∃ T : E n ≃ₜ E n, BL ((2:ℝ)^k) univ T ∧ T (o+x) = o+y ∧
      EqOn T id (Metric.ball o (B+1))ᶜ ∧ EqOn T id Z := by
  let p (i : ℕ) : E n := o + onSeg x y ((i:ℝ)/(k:ℝ))
  have hk' : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hi (i : ℕ) (hi : i ≤ k) : (i:ℝ)/(k:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hk').mpr (by exact_mod_cast hi)⟩
  have hd : dist x y ≤ 2*B := by
    have h := norm_sub_le x y
    rw [← dist_eq_norm] at h
    linarith
  have hs (i : ℕ) : dist (p i) (p (i+1)) ≤ β/2 := by
    rw [show dist (p i) (p (i+1)) = (k:ℝ)⁻¹ * dist x y by
      have ht : (i:ℝ)/(k:ℝ) - ((i+1:ℕ):ℝ)/(k:ℝ) = -(k:ℝ)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one, ← sub_div]
        ring
      simp only [p,onSeg,dist_eq_norm,add_sub_add_left_eq_sub]
      rw [show ((1-(i:ℝ)/(k:ℝ)) • x + ((i:ℝ)/(k:ℝ)) • y) -
          ((1-((i+1:ℕ):ℝ)/(k:ℝ)) • x + (((i+1:ℕ):ℝ)/(k:ℝ)) • y) =
          ((i:ℝ)/(k:ℝ) - ((i+1:ℕ):ℝ)/(k:ℝ)) • (y-x) by module,
        ht,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hk'),norm_sub_rev]]
    calc
      _ ≤ (k:ℝ)⁻¹ * (2*B) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := by
        rw [← div_eq_inv_mul]
        exact (div_le_iff₀ hk').mpr hstep
  have hBall (i : ℕ) (h : i < k) : Metric.ball (p i) β ⊆ Metric.ball o (B+1) := by
    intro z hz
    have ht := dist_triangle z (p i) o
    have hn := norm_onSeg_le x y hx hy (hi i h.le)
    have hd : dist (p i) o = ‖onSeg x y ((i:ℝ)/(k:ℝ))‖ := by simp [p,dist_eq_norm]
    rw [Metric.mem_ball] at hz ⊢
    linarith
  have hObs (i : ℕ) (h : i < k) : Disjoint Z (Metric.ball (p i) β) :=
    disjoint_left.mpr fun z hz hb => not_lt_of_ge (hξ.trans (hZ z hz _ (hi i h.le))) (Metric.mem_ball.mp hb)
  obtain ⟨T,hT,hw,hout,hobs⟩ :=
    move_chain p β hβ (Metric.ball o (B+1)) Z k (fun i _ => hs i) hBall hObs
  refine ⟨T,hT,?_,hout,hobs⟩
  simpa [p,onSeg,hk'.ne'] using hw

private theorem move_path {n : ℕ} (o v q : E n) (B β ξ : ℝ) (Z : Set (E n)) (k : ℕ)
    (hB : 0 ≤ B) (hβ : 0 < β) (hβ' : β ≤ 1) (hξ : β ≤ ξ)
    (hk : 0 < k) (hstep : 2*B ≤ β/2*(k:ℝ))
    (hv : ‖v‖ ≤ B) (hq : ‖q‖ ≤ B)
    (hZ : ∀ z ∈ Z, ∀ t ∈ Icc (0:ℝ) 1, ξ ≤ dist z (o + onSeg 0 v t) ∧
      ξ ≤ dist z (o + onSeg v q t)) :
    ∃ T : E n ≃ₜ E n, BL (((2:ℝ)^k)^2) univ T ∧ T o = o+q ∧
      EqOn T id (Metric.ball o (B+1))ᶜ ∧ EqOn T id Z := by
  obtain ⟨T,hT,hTv,hTfix,hTobs⟩ := move_segment o 0 v B β ξ Z k hB hβ hβ' hξ hk hstep
    (by simpa) hv (fun z hz t ht => (hZ z hz t ht).1)
  obtain ⟨U,hU,hUv,hUfix,hUobs⟩ := move_segment o v q B β ξ Z k hB hβ hβ' hξ hk hstep
    hv hq (fun z hz t ht => (hZ z hz t ht).2)
  have hTv' : T o = o+v := by simpa using hTv
  refine ⟨T.trans U,?_,by simp [hTv',hUv],?_,?_⟩
  · rw [pow_two]
    exact bl_homeo_trans (by positivity) (by positivity) T U hT hU
  · intro x hx
    simp [hTfix hx,hUfix hx]
  · intro x hx
    simp [hTobs hx,hUobs hx]


/-- Uniform motion within a ball, fixing every obstacle of a separated configuration. -/
private theorem local_matching {n : ℕ} (hn : 2 ≤ n) (B : ℝ) (hB : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (o b : E n) (Z : Set (E n)),
      dist o b ≤ B → 1/25 ≤ dist o b →
      (∀ z ∈ Z, 1/25 ≤ dist z o ∧ 1/25 ≤ dist z b) →
      (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 1/25 ≤ dist x y) →
      ∃ T : E n ≃ₜ E n, BL K univ T ∧ T o = b ∧
        EqOn T id (Metric.ball o (B+1))ᶜ ∧ EqOn T id Z := by
  classical
  obtain ⟨ξ,hξ,hξ1,hClear⟩ := clearance n hn B hB
  let β := min (1/4) ξ
  have hβ : 0 < β := lt_min (by norm_num) hξ
  have hβ1 : β ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hβξ : β ≤ ξ := min_le_right _ _
  obtain ⟨k,hk⟩ := exists_nat_gt (2*B/(β/2))
  have hstep : 2*B ≤ β/2*(k:ℝ) := by
    simpa [mul_comm] using ((div_lt_iff₀ (half_pos hβ)).mp hk).le
  have hk' : 0 < k := by
    by_contra! hnz
    have hzero : k = 0 := by omega
    simp [hzero] at hstep
    linarith
  refine ⟨((2:ℝ)^k)^2,one_le_pow₀ (one_le_pow₀ (by norm_num) : 1 ≤ (2:ℝ)^k),?_⟩
  intro o b Z hob hob' hZ hSep
  let q := b-o
  have hq : ‖q‖ ≤ B := by simpa [q,← dist_eq_norm,dist_comm b o] using hob
  have hq' : 1/25 ≤ ‖q‖ := by simpa [q,← dist_eq_norm,dist_comm b o] using hob'
  let Z₀ : Set (E n) := {z | z+o ∈ Z ∧ ‖z‖ ≤ B+1}
  have hZ₀ (z : E n) (hz : z ∈ Z₀) : ‖z‖ ≤ B+1 ∧ 1/25 ≤ ‖z‖ ∧ 1/25 ≤ dist z q := by
    have hh : z+o ∈ Z ∧ ‖z‖ ≤ B+1 := hz
    have h := hZ _ hh.1
    exact ⟨hh.2,by simpa [dist_eq_norm] using h.1,
      by simpa [q,dist_eq_norm,show z-(b-o)=z+o-b by abel] using h.2⟩
  have hSep₀ : ∀ x ∈ Z₀, ∀ y ∈ Z₀, x ≠ y → 1/25 ≤ dist x y := by
    intro x hx y hy hnxy
    have hh := hSep (x+o) hx.1 (y+o) hy.1 (fun he => hnxy (add_right_cancel he))
    simpa [dist_eq_norm] using hh
  obtain ⟨N,_,hP⟩ := packing n (B+1) (1/25) (by norm_num)
  obtain ⟨e⟩ := hP 0 Z₀
    (fun z hz => by simpa [Metric.mem_closedBall,dist_zero_right] using (hZ₀ z hz).1) hSep₀
  let _ : Finite Z₀ := Finite.of_injective e e.injective
  let F := (Set.toFinite Z₀).toFinset
  have hF (x : E n) : x ∈ F ↔ x ∈ Z₀ := Set.Finite.mem_toFinset _
  obtain ⟨v,hv,hvZ⟩ := hClear q F hq hq' (fun z hz => hZ₀ z ((hF z).mp hz))
    (fun x hx y hy => hSep₀ x ((hF x).mp hx) y ((hF y).mp hy))
  have hFar (z w : E n) (hzw : B+1 < ‖z-o‖) (hw : ‖w‖ ≤ B) : ξ ≤ dist z (o+w) := by
    have ht := dist_triangle z (o+w) o
    rw [show dist (o+w) o = ‖w‖ by simp [dist_eq_norm], dist_eq_norm z o] at ht
    linarith
  have hPath (z : E n) (hz : z ∈ Z) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ξ ≤ dist z (o + onSeg 0 v t) ∧ ξ ≤ dist z (o + onSeg v q t) := by
    by_cases hz' : ‖z-o‖ ≤ B+1
    · have hz0 : z-o ∈ Z₀ := ⟨by simpa using hz,hz'⟩
      have hh := hvZ (z-o) ((hF _).mpr hz0) t ht
      have htranslate (w : E n) : dist (z-o) w = dist z (o+w) := by
        simp only [dist_eq_norm]
        congr 1
        abel
      simpa only [htranslate] using hh
    · exact ⟨hFar z _ (lt_of_not_ge hz') (norm_onSeg_le 0 v (by simpa using (le_trans zero_le_one hB)) hv ht),
        hFar z _ (lt_of_not_ge hz') (norm_onSeg_le v q hv hq ht)⟩
  obtain ⟨T,hT,hTb,hOut,hObs⟩ := move_path o v q B β ξ Z k (by linarith) hβ hβ1 hβξ hk' hstep hv hq hPath
  exact ⟨T,hT,by simpa [q,add_comm o] using hTb,hOut,hObs⟩


/-- Simultaneous separated point matching at unit separation. -/
private theorem matching_unit (n : ℕ) (hn : 2 ≤ n) (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (ι : Type) (a b : ι → E n), Sep 1 a → Sep 1 b →
      (∀ i, dist (a i) (b i) ≤ M) →
      ∃ T : E n ≃ₜ E n, BL K univ T ∧ ∀ i, T (a i) = b i := by
  classical
  let B := M+1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨K,hK,hLocal⟩ := local_matching hn B hB
  obtain ⟨N,hColor⟩ := color n B hB
  refine ⟨2*K^N,by have h := one_le_pow₀ hK (n := N); linarith,?_⟩
  intro ι a b ha hb hab
  obtain ⟨c,hcSep,hac,hcb,S,hS,hSc⟩ := shift_sources (n:=n) (by omega) ι a b ha hb
  obtain ⟨l,hl⟩ := hColor ι c hcSep
  let Z (i : ι) : Set (E n) := {z | ∃ j, j ≠ i ∧ (z = c j ∨ z = b j)}
  have hObs (i : ι) (z : E n) (hz : z ∈ Z i) : 1/25 ≤ dist z (c i) ∧ 1/25 ≤ dist z (b i) := by
    obtain ⟨j,hj,rfl | rfl⟩ := hz
    · exact ⟨(by norm_num : (1:ℝ)/25 ≤ 9/10).trans (hcSep j i hj),hcb j i⟩
    · exact ⟨by rw [dist_comm]; exact hcb i j,(by norm_num : (1:ℝ)/25 ≤ 1).trans (hb j i hj)⟩
  have hSepZ (i : ι) (x : E n) (hx : x ∈ Z i) (y : E n) (hy : y ∈ Z i) (hne : x ≠ y) :
      1/25 ≤ dist x y := by
    obtain ⟨j,_,rfl | rfl⟩ := hx <;> obtain ⟨k,_,rfl | rfl⟩ := hy
    · exact (by norm_num : (1:ℝ)/25 ≤ 9/10).trans (hcSep j k (fun e => hne (congrArg c e)))
    · exact hcb j k
    · rw [dist_comm]
      exact hcb k j
    · exact (by norm_num : (1:ℝ)/25 ≤ 1).trans (hb j k (fun e => hne (congrArg b e)))
  have hMove (i : ι) := hLocal (c i) (b i) (Z i)
    (by have h := dist_triangle (c i) (a i) (b i); dsimp [B]; linarith [hac i,hab i])
    (hcb i i) (hObs i) (hSepZ i)
  choose T hT hTb hTOut hTObs using hMove
  have hClass (k : Fin N) : ∃ V : E n ≃ₜ E n, BL K univ V ∧
      (∀ i, l i = k → V (c i) = b i) ∧
      ∀ i, l i ≠ k → V (c i) = c i ∧ V (b i) = b i := by
    let I := {i // l i = k}
    let U (i : I) := Metric.ball (c i.val) (B+1)
    have hDis : Pairwise (fun i j : I => Disjoint (U i) (U j)) := by
      intro i j hne
      apply ball_disjoint_of_ge_sum
      exact (hl i.val j.val (fun e => hne (Subtype.ext e)) (i.property.trans j.property.symm)).le
    obtain ⟨V,hV,hVOn,hVOut⟩ := paste U (fun i => T i.val) K hK
      (fun _ => Metric.isOpen_ball) hDis (fun i => ⟨hT i.val,hTOut i.val⟩)
    refine ⟨V,hV,?_,?_⟩
    · intro i hi
      let j : I := ⟨i,hi⟩
      exact (hVOn j (Metric.mem_ball_self (by linarith))).trans (hTb i)
    · intro i hi
      have hf (x : E n) (hx : x = c i ∨ x = b i) : V x = x := by
        by_cases hu : x ∈ ⋃ j, U j
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hu
          have hne : i ≠ j.val := fun e => hi (by simpa only [e] using j.property)
          exact (hVOn j hj).trans (hTObs j.val ⟨i,hne,hx⟩)
        · exact hVOut hu
      exact ⟨hf _ (Or.inl rfl), hf _ (Or.inr rfl)⟩
  have hCompose (k : ℕ) (hk : k ≤ N) : ∃ V : E n ≃ₜ E n, BL (K^k) univ V ∧
      ∀ i, V (c i) = if (l i).val < k then b i else c i := by
    induction k with
    | zero => exact ⟨Homeomorph.refl _,by simpa using (bl_id (n:=n)),fun _ => by simp⟩
    | succ k ih =>
      obtain ⟨V,hV,hVi⟩ := ih (by omega)
      let j : Fin N := ⟨k,by omega⟩
      obtain ⟨W,hW,hWOn,hWOff⟩ := hClass j
      refine ⟨V.trans W, ?_, ?_⟩
      · rw [pow_succ]
        exact bl_homeo_trans (by positivity) (by positivity) V W hV hW
      · intro i
        change W (V (c i)) = _
        rw [hVi]
        by_cases hEq : l i = j
        · have he : (l i).val = k := congrArg Fin.val hEq
          rw [ite_eq_right (by omega), ite_eq_left (by omega), hWOn i hEq]
        · have he : (l i).val ≠ k := fun e => hEq (Fin.ext e)
          by_cases hlt : (l i).val < k
          · rw [ite_eq_left hlt,ite_eq_left (by omega), (hWOff i hEq).2]
          · rw [ite_eq_right hlt,ite_eq_right (by omega), (hWOff i hEq).1]
  obtain ⟨V,hV,hVi⟩ := hCompose N le_rfl
  refine ⟨S.trans V, bl_homeo_trans (by norm_num) (by positivity) S V hS hV,?_⟩
  intro i
  change V (S (a i)) = b i
  rw [hSc,hVi,ite_eq_left (l i).isLt]

/-- Uniform bounded-displacement matching for two separated configurations. -/
theorem matching (n : ℕ) (hn : 2 ≤ n) : Matching n := by
  intro M hM
  obtain ⟨K,hK,hUnit⟩ := matching_unit n hn M hM
  refine ⟨K,hK,?_⟩
  intro ι a b s hs ha hb hMove
  let C : E n ≃ₜ E n := Homeomorph.smulOfNeZero s hs.ne'
  have hC (x y : E n) : dist (C x) (C y) = s*dist x y := by
    change dist (s • x) (s • y) = _
    rw [dist_smul₀,Real.norm_of_nonneg hs.le]
  have hUnscale (x y : E n) : dist x y = s*dist (C.symm x) (C.symm y) := by
    simpa only [Homeomorph.apply_symm_apply] using hC (C.symm x) (C.symm y)
  have hUa : Sep 1 (fun i => C.symm (a i)) := by
    intro i j hne
    have hd := ha i j hne
    rw [hUnscale] at hd
    exact (le_mul_iff_one_le_right hs).mp hd
  have hUb : Sep 1 (fun i => C.symm (b i)) := by
    intro i j hne
    have hd := hb i j hne
    rw [hUnscale] at hd
    exact (le_mul_iff_one_le_right hs).mp hd
  have hUm (i : ι) : dist (C.symm (a i)) (C.symm (b i)) ≤ M := by
    have h := hMove i
    rw [hUnscale,mul_comm M s] at h
    exact le_of_mul_le_mul_left h hs
  obtain ⟨T,hT,hTb⟩ := hUnit ι _ _ hUa hUb hUm
  refine ⟨(C.symm.trans T).trans C, ?_,?_⟩
  · intro x _ y _
    change dist x y ≤ K*dist (C (T (C.symm x))) (C (T (C.symm y))) ∧
      dist (C (T (C.symm x))) (C (T (C.symm y))) ≤ K*dist x y
    obtain ⟨h₁,h₂⟩ := hT (C.symm x) (mem_univ _) (C.symm y) (mem_univ _)
    rw [hC,hUnscale x y]
    simp only [mul_left_comm K s]
    exact ⟨mul_le_mul_of_nonneg_left h₁ hs.le,mul_le_mul_of_nonneg_left h₂ hs.le⟩
  · intro i
    change C (T (C.symm (a i))) = b i
    rw [hTb,Homeomorph.apply_symm_apply]

end BiLipschitzExtension
end

module

public import BiLipschitzExtension.Product.FilledLift.Normalize

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension
namespace Filled

variable {m k : ℕ}

open Filling (rad)

/-- On the longitudinal ends and beyond, the collar formula is the identity. -/
noncomputable def withEnds (ρ : ℝ) (J : ProdE m k → ProdE m k) (x : ProdE m k) :
    ProdE m k := if rad x.2 ≤ 1-ρ then J x else x

theorem withEnds_agrees {ρ c : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hc : 0 < c) (hc' : c < 1/8)
    {J : ProdE m k → ProdE m k} (hend : EqOn J id (tubeEnds m k ρ))
    {x : ProdE m k} (hx : x ∈ Set.prod (halo m c) (cube k 1)) :
    withEnds ρ J x = J x := by
  unfold withEnds
  split_ifs with h
  · rfl
  · have hz := (Filling.mem_cube zero_lt_one).mp hx.2
    have hh : x.1 ∈ half m := by
      obtain ⟨j,l,v,hv,hxv⟩ := hx.1
      have hp := dyadicScale_pos j
      have hm := abs_lt.mp (hxv (Fin.last m))
      change -(c*dyadicScale j) < height x.1 - height v ∧
        height x.1 - height v < c*dyadicScale j at hm
      exact by
        dsimp [half]
        have hcustom : c < 1 := by linarith
        have hlo : dyadicScale j ≤ height v := hv.1
        nlinarith only [hlo, hm.1, mul_pos (sub_pos.mpr hcustom) hp]
    have hxS : x.2 ∈ shell k (1-ρ) 1 :=
      (Filling.mem_shell (by linarith) zero_lt_one).mpr ⟨lt_of_not_ge h, hz⟩
    exact (hend ⟨⟨hh,hx.2⟩,hxS.2⟩).symm

/-- Input and output coordinates for using a Euclidean cube filling. -/
def input (j : ℤ) (l : Fin m → ℤ) (p : E (m+1+k)) : ProdE m k :=
  denormalize j l (pack.symm p)

theorem norm_input (j : ℤ) (l : Fin m → ℤ) (p : E (m+1+k)) :
    normalize j l (input j l p) = pack.symm p := normalize_denormalize j l _

theorem packed_input (j : ℤ) (l : Fin m → ℤ) (p : E (m+1+k)) :
    pack (normalize j l (input j l p)) = p := by rw [norm_input, ContinuousLinearEquiv.apply_symm_apply]

theorem input_packed (j : ℤ) (l : Fin m → ℤ) (x : ProdE m k) :
    input j l (pack (normalize j l x)) = x := by
  rw [input, ContinuousLinearEquiv.symm_apply_apply, denormalize_normalize]

def tileMap (j : ℤ) (l : Fin m → ℤ) (ρ : ℝ) (J : ProdE m k → ProdE m k)
    (p : E (m+1+k)) : E (m+1+k) :=
  pack (normalize j l (withEnds ρ J (input j l p)))

theorem tileMap_packed (j : ℤ) (l : Fin m → ℤ) (ρ : ℝ) (J : ProdE m k → ProdE m k)
    (x : ProdE m k) : tileMap j l ρ J (pack (normalize j l x)) =
      pack (normalize j l (withEnds ρ J x)) := by rw [tileMap,input_packed]

theorem halo_of_rad {j : ℤ} {l : Fin m → ℤ} {u : E (m+1)} {β c : ℝ}
    (hβ : 0 < β) (hβc : β ≤ c) (hβ₁ : β < 1/4)
    (hL : 1-2*β < rad (normalizeDyadicTile j l u))
    (hR : rad (normalizeDyadicTile j l u) < 1+2*β) : u ∈ halo m c := by
  have he := (Filling.mem_shell (by linarith) (by linarith)).mpr ⟨hL,hR⟩
  obtain ⟨v,hv,hu⟩ := mem_tube_tileFace_of_normalized_collar j l hβ he.1 he.2
  refine ⟨j,l,v,hv,fun q => (hu q).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right hβc (dyadicScale_pos j).le

private theorem pair_of_small_disp {X : Type} [MetricSpace X] {f : X → X} {x y : X}
    (h : dist (f x) x + dist (f y) y ≤ dist x y/2) : Pair 2 f x y := by
  have h₁ := dist_triangle x (f x) y
  have h₂ := dist_triangle (f x) (f y) y
  have h₃ := dist_triangle (f x) x (f y)
  have h₄ := dist_triangle x y (f y)
  rw [dist_comm x (f x)] at h₁
  rw [dist_comm y (f y)] at h₄
  constructor
  · linarith
  · linarith [dist_nonneg (x:=x) (y:=y)]

/-- The filled box will use the same perturbation size and distortion for every tile. -/
theorem tileMap_estimates {j : ℤ} {l : Fin m → ℤ}
    {ρ c β A e d K η : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hc : 0 < c) (hc' : c < 1/8) (hβ : 0 < β) (hβc : β ≤ c) (hβρ : β < ρ)
    (hA : 1 ≤ A) (he : 0 ≤ e) (hK : 1 ≤ K)
    (hη : 0 < η) (hηβ : η ≤ β) (hηd : η ≤ d) (heη : e ≤ η/(48*A))
    {J : ProdE m k → ProdE m k} (hJ : liftEst (Set.prod (halo m c) (cube k 1)) J A e d K)
    (hend : EqOn J id (tubeEnds m k ρ)) :
    BL (max 2 (12*K)) (shell (m+1+k) (1-β) (1+β)) (tileMap j l ρ J) ∧
    Close ((12*A)*e) (shell (m+1+k) (1-β) (1+β)) (tileMap j l ρ J) id := by
  let U := Set.prod (halo m c) (cube k 1)
  let g := tileMap j l ρ J
  let W := shell (m+1+k) (1-β) (1+β)
  let x := input (m:=m) (k:=k) j l
  let R p := rad (normalize j l (x p)).1
  let S p := rad (x p).2
  have hβ' : β < 1/8 := hβc.trans_lt hc'
  have hW {p : E (m+1+k)} (hp : p ∈ W) :
      1-β < max (R p) (S p) ∧ max (R p) (S p) < 1+β := by
    have h := (Filling.mem_shell (by linarith) (by linarith)).mp hp
    have hp' : rad p = max (R p) (S p) := by
      have hR := pack_rad (normalize j l (x p))
      change rad (pack (normalize j l (x p))) = max (R p) (S p) at hR
      rw [show pack (normalize j l (x p)) = p from packed_input j l p] at hR
      exact hR
    rwa [hp'] at h
  have hHt {p : E (m+1+k)} (hp : p ∈ W) :
      dyadicScale j / 2 ≤ height (x p).1 ∧ height (x p).1 ≤ 3*dyadicScale j := by
    apply height_of_normalize j l
    have h₁ := Filling.abs_coord_le_rad (normalize j l (x p)).1 (Fin.last m)
    have h₂ := (le_max_left (R p) (S p)).trans_lt (hW hp).2
    exact h₁.trans (show R p ≤ 3/2 by linarith)
  have hactive {p : E (m+1+k)} (hp : p ∈ W) (hs : S p ≤ 1-ρ) :
      1-β < R p ∧ x p ∈ U := by
    have hR : 1-β < R p := by
      rcases lt_max_iff.mp (hW hp).1 with h | h
      · exact h
      · linarith
    have hRu := (le_max_left (R p) (S p)).trans_lt (hW hp).2
    have hl : 1-2*β < R p := by linarith
    have hr : R p < 1+2*β := by linarith
    exact ⟨hR, ⟨halo_of_rad (j:=j) (l:=l) hβ hβc (by linarith) hl hr,
      (Filling.mem_cube zero_lt_one).mpr (by change S p < 1; linarith)⟩⟩
  have hcong {p : E (m+1+k)} (hp : x p ∈ U) :
      g p = pack (normalize j l (J (x p))) := by
    unfold g tileMap
    rw [withEnds_agrees hρ hρ' hc hc' hend hp]
  have hdNorm (p q : E (m+1+k)) :
      dist (normalize j l (x p)) (normalize j l (x q)) ≤ dist p q := by
    have h := (pack_dist (normalize j l (x p)) (normalize j l (x q))).1
    rw [show pack (normalize j l (x p)) = p from packed_input j l p,
      show pack (normalize j l (x q)) = q from packed_input j l q] at h
    exact h
  have hUnear {p q : E (m+1+k)} (hpa : S p ≤ 1-ρ) (hp : p ∈ W) (hq : q ∈ W)
      (hclose : dist p q < η) : x q ∈ U := by
    have hu (v : E (m+1+k)) (hv : v ∈ W) : R v < 1+β :=
      (le_max_left _ _).trans_lt (hW hv).2
    have hpR := (hactive hp hpa).1
    have hdiff₁ : |R p - R q| ≤ dist p q :=
      (Filling.rad_sub_le (normalize j l (x p)).1 (normalize j l (x q)).1).trans
        ((le_max_left _ _).trans (hdNorm p q))
    have hdiff₂ : |S p - S q| ≤ dist p q :=
      (Filling.rad_sub_le (x p).2 (x q).2).trans ((le_max_right _ _).trans (hdNorm p q))
    have hQ : 1-2*β < R q := by linarith [(abs_le.mp hdiff₁).2]
    have hQs : S q < 1 := by linarith [(abs_le.mp hdiff₂).1]
    have hQR : R q < 1+2*β := by linarith [hu q hq]
    exact ⟨halo_of_rad hβ hβc (by linarith) hQ hQR,
      (Filling.mem_cube zero_lt_one).mpr hQs⟩
  have hdisp : Close ((12*A)*e) W g id := by
    intro p hp
    by_cases hs : S p ≤ 1-ρ
    · have hx := (hactive hp hs).2
      have hsd := hJ.1 _ hx
      have hN := (normalize_compare j l (x p) (x p) (J (x p)) (hHt hp).1 (hHt hp).2).2
      have hP := (pack_dist (normalize j l (x p)) (normalize j l (J (x p)))).2
      rw [packed_input, ← hcong hx] at hP
      change dist (g p) p ≤ _
      rw [dist_comm]
      linarith
    · have hg : g p = p := by
        unfold g tileMap
        rw [withEnds, ite_eq_right hs,packed_input]
      simp [hg]
      positivity
  refine ⟨?_, hdisp⟩
  intro p hp q hq
  by_cases hnear : dist p q < η
  · have hsU : (S p ≤ 1-ρ ∨ S q ≤ 1-ρ) → x p ∈ U ∧ x q ∈ U := by
      intro h
      rcases h with h | h
      · exact ⟨(hactive hp h).2, hUnear h hp hq hnear⟩
      · exact ⟨hUnear h hq hp (by rwa [dist_comm]), (hactive hq h).2⟩
    by_cases ha : S p ≤ 1-ρ ∨ S q ≤ 1-ρ
    · obtain ⟨hpu,hqu⟩ := hsU ha
      have hN := normalize_compare j l (x p) (x p) (x q) (hHt hp).1 (hHt hp).2
      have hJ' := hJ.2 _ hpu _ hqu ((hN.1.trans (hdNorm p q)).trans_lt (hnear.trans_le hηd))
      have hNg := normalize_compare j l (x p) (J (x p)) (J (x q)) (hHt hp).1 (hHt hp).2
      have hP := pack_dist (normalize j l (x p)) (normalize j l (x q))
      have hPg := pack_dist (normalize j l (J (x p))) (normalize j l (J (x q)))
      rw [packed_input, packed_input] at hP
      rw [← hcong hpu, ← hcong hqu] at hPg
      have h₁ : dist p q ≤ 12*K*dist (g p) (g q) := by
        calc
          _ ≤ 2 * dist (normalize j l (x p)) (normalize j l (x q)) := hP.2
          _ ≤ 2*(6*sd (x p) (x p) (x q)) := by linarith [hN.2]
          _ ≤ 2*(6*(K*sd (x p) (J (x p)) (J (x q)))) := by linarith [hJ'.1]
          _ ≤ _ := by
            rw [show 2*(6*(K*sd (x p) (J (x p)) (J (x q)))) =
              (12*K)*sd (x p) (J (x p)) (J (x q)) by ring]
            exact mul_le_mul_of_nonneg_left (hNg.1.trans hPg.1) (by positivity)
      have h₂ : dist (g p) (g q) ≤ 12*K*dist p q := by
        calc
          _ ≤ 2 * dist (normalize j l (J (x p))) (normalize j l (J (x q))) := hPg.2
          _ ≤ 2*(6*sd (x p) (J (x p)) (J (x q))) := by linarith [hNg.2]
          _ ≤ 2*(6*(K*sd (x p) (x p) (x q))) := by linarith [hJ'.2]
          _ ≤ _ := by
            rw [show 2*(6*(K*sd (x p) (x p) (x q))) =
              (12*K)*sd (x p) (x p) (x q) by ring]
            exact mul_le_mul_of_nonneg_left (hN.1.trans hP.1) (by positivity)
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg),
        h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
    · have hp' : g p = p := by
        unfold g tileMap
        rw [withEnds, ite_eq_right (fun h => ha (Or.inl h)),packed_input]
      have hq' : g q = q := by
        unfold g tileMap
        rw [withEnds, ite_eq_right (fun h => ha (Or.inr h)),packed_input]
      change Pair (max 2 (12*K)) g p q
      unfold Pair
      rw [hp', hq']
      have hd := le_mul_of_one_le_left (dist_nonneg (x:=p) (y:=q))
        ((show 1 ≤ (2:ℝ) by norm_num).trans (le_max_left 2 (12*K)))
      exact ⟨hd,hd⟩
  · have he' := (le_div_iff₀ (show 0 < 48*A by positivity)).mp heη
    have h := @pair_of_small_disp _ _ g p q (by
      have hdp := hdisp p hp
      have hdq := hdisp q hq
      change dist (g p) p ≤ _ at hdp
      change dist (g q) q ≤ _ at hdq
      linarith only [he',hdp,hdq,le_of_not_gt hnear])
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩

end Filled
end BiLipschitzExtension
end

module

public import BiLipschitzExtension.Product.FilledLift.BoxEstimate
public import BiLipschitzExtension.Product.FilledLift.Geometry

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

open Filling (rad)
open Filled

/-- Fill the dyadic boxes in normalized Euclidean coordinates, and retain the
lift on the common collars and near the pole. -/
theorem filledLift (m k : ℕ) (hc : Charts m) (hf : Fill (m+1+k))
    (L ρ : ℝ) (hl : 1 ≤ L) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ (b K A e₀ τ : ℝ), 0 < b ∧ 1 ≤ K ∧ 1 ≤ A ∧ 0 < e₀ ∧ 0 < τ ∧
      ∀ (e : ℝ) (h : ProdE m k → ProdE m k), 0 ≤ e → e ≤ e₀ →
        BL L (cylinder m k 1) h → Close e (cylinder m k 1) h id →
        EqOn h id (ends m k ρ) →
        ∃ H : ProdE m k → ProdE m k, MapsTo H (upper m k) (upper m k) ∧
          liftEst (upper m k) H A e b K ∧ EqOn H id (tubeEnds m k τ) ∧
          EqOn (Psi invBall ∘ H) (h ∘ Psi invBall)
            (Set.prod (Metric.ball (pole m) b) (cube k 1)) := by
  classical
  obtain ⟨P,c,d,K,A,eLift,hc0,hc1,hd,hK,hA,heLift,hP,hLift⟩ := lift m k hc L ρ hl hr hr'
  let β := min c ρ/2
  have hβ : 0 < β := div_pos (lt_min hc0 hr) (by norm_num)
  have hβc : β ≤ c := (div_le_self (le_of_lt (lt_min hc0 hr)) (by norm_num)).trans (min_le_left _ _)
  have hβρ : β < ρ := (div_lt_self (lt_min hc0 hr) (by norm_num)).trans_le (min_le_right _ _)
  have hβ' : β < 1/4 := by linarith
  let η := min β d
  have hη : 0 < η := lt_min hβ hd
  let σ := β/100
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσβ : σ < β := by dsimp [σ]; linarith
  have hσ1 : σ < 1/2 := by linarith
  obtain ⟨eBox,B,D,heBox,hB,hD,hFill⟩ := hf β (max 2 (12*K)) hβ hβ'
    ((show 1 ≤ (2:ℝ) by norm_num).trans (le_max_left _ _))
  let A₀ := (12*A)*D
  have hA₀ : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hA) hD
  have hA₀0 : 0 < A₀ := by linarith
  let b := min (σ/8) (min c (d/4))
  have hb : 0 < b := lt_min (by positivity) (lt_min hc0 (by positivity))
  have hbσ : b ≤ σ/8 := min_le_left _ _
  have hbc : b ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hbd : b ≤ d/4 := (min_le_right _ _).trans (min_le_right _ _)
  let e₀ := min eLift (min (η/(48*A)) (min (eBox/(12*A)) (min (σ/(2*A₀)) (d/(8*A₀)))))
  have he₀ : 0 < e₀ := lt_min heLift (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  let K₀ := max (12*B) K
  have hK₀ : 1 ≤ K₀ := hK.trans (le_max_right _ _)
  refine ⟨b,K₀,A₀,e₀,σ,hb,hK₀,hA₀,he₀,hσ,?_⟩
  intro e h he he' hh heh hend
  have ⟨he1,he2,he3,he4,he5⟩ := (by
    simpa only [e₀,le_min_iff] using he' :
      e ≤ eLift ∧ e ≤ η/(48*A) ∧ e ≤ eBox/(12*A) ∧ e ≤ σ/(2*A₀) ∧ e ≤ d/(8*A₀))
  have heσ : A₀*e ≤ σ/2 := by
    have hp := (le_div_iff₀ (show 0 < 2*A₀ by positivity)).mp he4
    linarith
  have hed : A₀*e ≤ d/8 := by
    have hp := (le_div_iff₀ (show 0 < 8*A₀ by positivity)).mp he5
    linarith
  obtain ⟨J,hJ,hJproj,hJend⟩ := hLift e h he he1 hh heh hend
  let U := Set.prod (halo m c) (cube k 1)
  have hbox (q : ℤ × (Fin m → ℤ)) : ∃ G : E (m+1+k) → E (m+1+k),
      BL B (cube (m+1+k) (1+β)) G ∧ Close (A₀*e) (cube (m+1+k) (1+β)) G id ∧
      EqOn G (tileMap q.1 q.2 ρ J) (shell (m+1+k) (1-σ) (1+β)) := by
    obtain ⟨hbl,hcl⟩ := tileMap_estimates (j:=q.1) (l:=q.2) hr hr' hc0 hc1 hβ hβc hβρ
      hA he hK hη (min_le_left _ _) (min_le_right _ _) he2 hJ hJend
    have heB : (12*A)*e ≤ eBox := by
      linarith [(le_div_iff₀ (show 0 < 12*A by positivity)).mp he3]
    obtain ⟨G,hGb,hGc,hGe⟩ := hFill ((12*A)*e) _ (by positivity) heB hbl hcl
    have hconst : D*(12*A*e) = A₀*e := by dsimp [A₀]; ring
    exact ⟨G,hGb,by simpa only [hconst] using hGc,hGe⟩
  let G (q : ℤ × (Fin m → ℤ)) := (hbox q).choose
  let F (q : ℤ × (Fin m → ℤ)) (x : ProdE m k) :=
    input q.1 q.2 (G q (pack (normalize q.1 q.2 x)))
  have hmem {q : ℤ × (Fin m → ℤ)} {x : ProdE m k}
      (hx : x.1 ∈ dyadicTile q.1 q.2) (hz : x.2 ∈ cube k 1) :
      pack (normalize q.1 q.2 x) ∈ cube (m+1+k) (1+β) := by
    apply (Filling.mem_cube (by linarith)).mpr
    rw [pack_rad]
    exact (max_le (tile_rad_le_one hx) ((Filling.mem_cube zero_lt_one).mp hz).le).trans_lt (by linarith)
  have hretain {q : ℤ × (Fin m → ℤ)} {x : ProdE m k}
      (hx : x.1 ∈ dyadicTile q.1 q.2) (hz : x.2 ∈ cube k 1)
      (hR : 1-σ < max (rad (normalize q.1 q.2 x).1) (rad x.2)) :
      F q x = withEnds ρ J x := by
    have hs : pack (normalize q.1 q.2 x) ∈ shell (m+1+k) (1-σ) (1+β) := by
      apply (Filling.mem_shell (by linarith) (by linarith)).mpr
      rw [pack_rad]
      exact ⟨hR,by rw [← pack_rad]; exact (Filling.mem_cube (by linarith)).mp (hmem hx hz)⟩
    have hg := (hbox q).choose_spec.2.2 hs
    change G q _ = _ at hg
    unfold F
    rw [hg,tileMap_packed,input_packed]
  have hretain' {q : ℤ × (Fin m → ℤ)} {x : ProdE m k}
      (hx : x.1 ∈ dyadicTile q.1 q.2) (hz : x.2 ∈ cube k 1)
      (hR : 1-σ < rad (normalize q.1 q.2 x).1) :
      F q x = J x ∧ x ∈ U := by
    have hl' : 1-2*β < rad (normalizeDyadicTile q.1 q.2 x.1) := by
      change 1-σ < rad (normalizeDyadicTile q.1 q.2 x.1) at hR
      linarith
    have hu' : rad (normalizeDyadicTile q.1 q.2 x.1) < 1+2*β :=
      (tile_rad_le_one hx).trans_lt (by linarith)
    have hxU : x ∈ U := ⟨halo_of_rad hβ hβc hβ' hl' hu',hz⟩
    exact ⟨(hretain hx hz (hR.trans_le (le_max_left _ _))).trans
      (withEnds_agrees hr hr' hc0 hc1 hJend hxU),hxU⟩
  have hsame {q r : ℤ × (Fin m → ℤ)} {x : ProdE m k}
      (hx : x.1 ∈ dyadicTile q.1 q.2) (hy : x.1 ∈ dyadicTile r.1 r.2)
      (hz : x.2 ∈ cube k 1) : F q x = F r x := by
    by_cases hqr : q = r
    · rw [hqr]
    · have hdiff : q.1 ≠ r.1 ∨ q.2 ≠ r.2 := by
        by_contra! hv
        exact hqr (Prod.ext hv.1 hv.2)
      obtain ⟨hq,hr⟩ := mem_tileFaces_of_overlap hx hy hdiff
      have hrq : 1-σ < rad (normalize q.1 q.2 x).1 := by
        change 1-σ < rad (normalizeDyadicTile q.1 q.2 x.1)
        rw [rad_of_tileFace hq]
        linarith
      have hrr : 1-σ < rad (normalize r.1 r.2 x).1 := by
        change 1-σ < rad (normalizeDyadicTile r.1 r.2 x.1)
        rw [rad_of_tileFace hr]
        linarith
      exact (hretain' hx hz hrq).1.trans (hretain' hy hz hrr).1.symm
  have tiles (u : E (m+1)) (hu : 0 < height u) :
      ∃ q : ℤ × (Fin m → ℤ), u ∈ dyadicTile q.1 q.2 := by
    obtain ⟨j,l,hj⟩ := exists_mem_dyadicTile hu
    exact ⟨(j,l),hj⟩
  let tile (u : E (m+1)) (hu : 0 < height u) := (tiles u hu).choose
  let H (x : ProdE m k) := if hx : 0 < height x.1 then F (tile x.1 hx) x else x
  have hH {q : ℤ × (Fin m → ℤ)} {x : ProdE m k}
      (hx : x.1 ∈ dyadicTile q.1 q.2) (hz : x.2 ∈ cube k 1) : H x = F q x := by
    have ht := (dyadicScale_pos q.1).trans_le hx.1
    change (if hp : 0 < height x.1 then F (tile x.1 hp) x else x) = _
    rw [dite_eq_left ht]
    exact hsame (tiles x.1 ht).choose_spec hx hz
  have hdisp (x : ProdE m k) (hx : x ∈ upper m k) : sd x x (H x) ≤ A₀*e := by
    let q := tile x.1 hx.1
    have hq : x.1 ∈ dyadicTile q.1 q.2 := (tiles x.1 hx.1).choose_spec
    have hn := hmem hq hx.2
    rw [hH hq hx.2]
    have hC := (hbox q).choose_spec.2.1 _ hn
    have hL := (normalize_compare q.1 q.2 x x (F q x)
      (by linarith [hq.1,dyadicScale_pos q.1]) (by linarith [hq.2.1,dyadicScale_pos q.1])).1
    have hP := (pack_dist (normalize q.1 q.2 x) (normalize q.1 q.2 (F q x))).1
    have hF : pack (normalize q.1 q.2 (F q x)) = G q (pack (normalize q.1 q.2 x)) :=
      packed_input _ _ _
    rw [hF] at hP
    exact hL.trans (hP.trans (by simpa only [id_eq,dist_comm] using hC))
  have hends (x : ProdE m k) (hx : x ∈ upper m k) (hs : 1-σ < rad x.2) : H x = x := by
    let q := tile x.1 hx.1
    have hq : x.1 ∈ dyadicTile q.1 q.2 := (tiles x.1 hx.1).choose_spec
    rw [hH hq hx.2, hretain hq hx.2 (hs.trans_le (le_max_right _ _)), withEnds]
    exact ite_eq_right (by linarith)
  refine ⟨H,?_,⟨hdisp,?_⟩,?_,?_⟩
  · intro x hx
    have ht : 0 < height x.1 := hx.1
    have hdx : dist x.1 (H x).1 ≤ (A₀*e)*height x.1 :=
      (div_le_iff₀ ht).mp ((le_max_left _ _).trans (hdisp x hx))
    have hdz : dist x.2 (H x).2 ≤ A₀*e := (le_max_right _ _).trans (hdisp x hx)
    constructor
    · have hh := (abs_le.mp ((height_dist x.1 (H x).1).trans hdx)).2
      have hh' := mul_le_mul_of_nonneg_right heσ ht.le
      change 0 < height (H x).1
      linarith [mul_pos (show 0 < 1-σ/2 by linarith) ht]
    · by_cases hs : 1-σ < rad x.2
      · rw [hends x hx hs]
        exact hx.2
      · apply (Filling.mem_cube zero_lt_one).mpr
        have hh := (abs_le.mp ((Filling.rad_sub_le x.2 (H x).2).trans hdz)).1
        linarith [le_of_not_gt hs]
  · intro x hx y hy hxy
    let q := tile x.1 hx.1
    let r := tile y.1 hy.1
    have hq : x.1 ∈ dyadicTile q.1 q.2 := (tiles x.1 hx.1).choose_spec
    have hr : y.1 ∈ dyadicTile r.1 r.2 := (tiles y.1 hy.1).choose_spec
    by_cases hqr : q = r
    · have hrq : y.1 ∈ dyadicTile q.1 q.2 := by rwa [hqr]
      rw [hH hq hx.2, hH hrq hy.2]
      have hq₁ : dyadicScale q.1/2 ≤ height x.1 := by linarith [hq.1,dyadicScale_pos q.1]
      have hq₂ : height x.1 ≤ 3*dyadicScale q.1 := by linarith [hq.2.1,dyadicScale_pos q.1]
      let px := normalize q.1 q.2 x
      let py := normalize q.1 q.2 y
      let rx := normalize q.1 q.2 (F q x)
      let ry := normalize q.1 q.2 (F q y)
      have hx' : pack px ∈ cube (m+1+k) (1+β) := hmem hq hx.2
      have hy' : pack py ∈ cube (m+1+k) (1+β) := hmem hrq hy.2
      have hG := (hbox q).choose_spec.1 _ hx' _ hy'
      have hFx : pack rx = G q (pack px) := packed_input _ _ _
      have hFy : pack ry = G q (pack py) := packed_input _ _ _
      change Pair B (G q) (pack px) (pack py) at hG
      unfold Pair at hG
      rw [← hFx,← hFy] at hG
      have hN : sd x x y ≤ dist px py ∧ dist px py ≤ 6*sd x x y :=
        normalize_compare _ _ _ _ _ hq₁ hq₂
      have hN' : sd x (F q x) (F q y) ≤ dist rx ry ∧ dist rx ry ≤ 6*sd x (F q x) (F q y) :=
        normalize_compare _ _ _ _ _ hq₁ hq₂
      have h₁ : sd x x y ≤ (12*B)*sd x (F q x) (F q y) := by
        calc
          _ ≤ dist (pack px) (pack py) := hN.1.trans (pack_dist px py).1
          _ ≤ B * dist (pack rx) (pack ry) := hG.1
          _ ≤ B*(2*dist rx ry) := mul_le_mul_of_nonneg_left (pack_dist rx ry).2 (by linarith)
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_left hN'.2 (show 0 ≤ 2*B by linarith)
            linarith only [hh]
      have h₂ : sd x (F q x) (F q y) ≤ (12*B)*sd x x y := by
        calc
          _ ≤ dist (pack rx) (pack ry) := hN'.1.trans (pack_dist rx ry).1
          _ ≤ B * dist (pack px) (pack py) := hG.2
          _ ≤ B*(2*dist px py) := mul_le_mul_of_nonneg_left (pack_dist px py).2 (by linarith)
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_left hN.2 (show 0 ≤ 2*B by linarith)
            linarith only [hh]
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold sd; positivity)),
        h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold sd; positivity))⟩
    · have hdiff : q.1 ≠ r.1 ∨ q.2 ≠ r.2 := by
        by_contra! hv
        exact hqr (Prod.ext hv.1 hv.2)
      obtain ⟨ht₁,ht₂⟩ := transverse_near hb (by linarith) hq hr hxy
      have hsc₁ : (4*b)*dyadicScale q.1 ≤ σ/2*dyadicScale q.1 :=
        mul_le_mul_of_nonneg_right (by linarith) (dyadicScale_pos q.1).le
      have hsc₂ : (4*b)*dyadicScale r.1 ≤ σ/2*dyadicScale r.1 :=
        mul_le_mul_of_nonneg_right (by linarith) (dyadicScale_pos r.1).le
      obtain ⟨hxR,hyR⟩ := near_twoTiles hq hr hdiff (ht₁.trans_le hsc₁) (ht₂.trans_le hsc₂)
      obtain ⟨hFx,hxU⟩ := hretain' hq hx.2 hxR
      obtain ⟨hFy,hyU⟩ := hretain' hr hy.2 hyR
      rw [hH hq hx.2, hH hr hy.2,hFx,hFy]
      obtain ⟨h₁,h₂⟩ := hJ.2 x hxU y hyU (hxy.trans_le (by linarith))
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold sd; positivity)),
        h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold sd; positivity))⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hx.2
    exact hends x hx.1 (hi.trans_le (Filling.abs_coord_le_rad _ _))
  · intro x hx
    have hpole : height (pole m) = 1 := by simp [height,pole]
    have hdist := Metric.mem_ball.mp hx.1
    have hht := abs_le.mp (height_dist x.1 (pole m))
    rw [hpole] at hht
    have ht : 0 < height x.1 := by linarith [hht.1,hbσ,hσ1]
    let q := tile x.1 ht
    have hq : x.1 ∈ dyadicTile q.1 q.2 := (tiles x.1 ht).choose_spec
    have hsc : dist x.1 (pole m) < σ/2*dyadicScale q.1 := by
      have hsize : 1/4 ≤ dyadicScale q.1 := by linarith [hq.2.1,hht.1,hbσ,hσ1]
      exact hdist.trans_le (hbσ.trans (by
        nlinarith only [mul_le_mul_of_nonneg_left hsize (show 0 ≤ σ/2 by positivity)]))
    have hrx := near_tileFrontier (pole_on_tileFrontier (j:=q.1) (l:=q.2)) hsc
    obtain ⟨hFx,hxU⟩ := hretain' hq hx.2 hrx
    have hout : H x = J x := (hH hq hx.2).trans hFx
    have hdJ := (le_max_left _ _).trans (hJ.1 x hxU)
    have hdistJ : dist (J x).1 x.1 ≤ (A*e)*height x.1 := by
      rw [dist_comm]
      exact (div_le_iff₀ ht).mp hdJ
    have hAE : A*e ≤ A₀*e := by
      have h₁ : A ≤ A₀ := by
        have h₂ := mul_le_mul_of_nonneg_left hD (show 0 ≤ 12*A by positivity)
        dsimp [A₀]; linarith
      exact mul_le_mul_of_nonneg_right h₁ he
    have hJP : (J x).1 ∈ Metric.ball (pole m) d := by
      apply Metric.mem_ball.mpr
      have hsmall : dist (J x).1 x.1 ≤ d/4 := by
        have h₁ := mul_le_mul_of_nonneg_right (hAE.trans hed) ht.le
        have h₂ := mul_le_mul_of_nonneg_left (show height x.1 ≤ 2 by linarith [hht.2,hbσ,hσ1])
          (show 0 ≤ d/8 by positivity)
        linarith only [hdistJ,h₁,h₂]
      linarith [dist_triangle (J x).1 x.1 (pole m)]
    have hPx : P x.1 = invBall x.1 := hP (Metric.ball_subset_ball (by linarith) hx.1)
    have hPJ : P (J x).1 = invBall (J x).1 := hP hJP
    have hEq := hJproj hxU
    change (P (J x).1,(J x).2) = h (P x.1,x.2) at hEq
    change (invBall (H x).1,(H x).2) = h (invBall x.1,x.2)
    rw [hout,← hPx,← hPJ,hEq]

end BiLipschitzExtension
end

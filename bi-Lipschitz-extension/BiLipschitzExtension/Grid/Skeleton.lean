module

public import BiLipschitzExtension.Grid.Faces
public import BiLipschitzExtension.Grid.Gluing

@[expose] public section

noncomputable section

open Set

namespace BiLipschitzExtension

/-- The boundary of a face of dimension k+1 belongs to the k-skeleton. -/
theorem face_boundary_subset_skel {n k : ℕ} (F : Face n) (hF : F.axes.card = k+1) :
    F.boundary ⊆ skel n k := by
  classical
  rintro x ⟨hx, i, hi, he⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, x i = (v : ℝ) := by
    rcases he with h | h
    · exact ⟨F.base i, h⟩
    · exact ⟨F.base i + 1, by simpa only [Int.cast_add, Int.cast_one] using h⟩
  let G : Face n := ⟨fun j => if j = i then v else F.base j, F.axes.erase i⟩
  refine ⟨G, ?_, ?_⟩
  · simp only [G, Finset.card_erase_of_mem hi, hF, Nat.add_sub_cancel]
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [G] using hv
    · simpa [G, hj] using hx j

theorem face_boundary_eq_empty_of_card_zero {n : ℕ} (F : Face n) (hF : F.axes.card = 0) :
    F.boundary = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_, i, hi, _⟩
  have h := Finset.card_pos.mpr ⟨i, hi⟩
  omega

private abbrev FacesAt (n k : ℕ) := {F : Face n // F.axes.card = k}

private theorem tube_skel_iUnion (n k : ℕ) (b : ℝ) :
    tube b (skel n k) = ⋃ F : FacesAt n k, tube b F.val.carrier := by
  ext x
  constructor
  · rintro ⟨y, ⟨F, hF, hy⟩, hxy⟩
    exact mem_iUnion.mpr ⟨⟨F, hF⟩, y, hy, hxy⟩
  · intro hx
    obtain ⟨F, ⟨y, hy, hxy⟩⟩ := mem_iUnion.mp hx
    exact ⟨y, ⟨F.val, F.property, hy⟩, hxy⟩

private theorem close_chart_domains {n k : ℕ} {b : ℝ} (hb : b + b < 1/4)
    (F G : FacesAt n k) (hFG : F ≠ G) {x y : E n}
    (hx : x ∈ tube b F.val.carrier) (hy : y ∈ tube b G.val.carrier) (hxy : dist x y < b) :
    x ∈ tube (b+b) F.val.boundary ∧ y ∈ tube (b+b) G.val.boundary := by
  have hF : F.val ≠ G.val := fun h => hFG (Subtype.ext h)
  have hcard : F.val.axes.card = G.val.axes.card := F.property.trans G.property.symm
  have hw : b ≤ b+b := by linarith [dist_nonneg (x := x) (y := y)]
  have hxF := tube_mono hw (Subset.refl _) hx
  have hyG := tube_mono hw (Subset.refl _) hy
  exact ⟨(close_faces F.val G.val hF hcard hb hxF (tube_thicken hxy hy)).1,
    (close_faces F.val G.val hF hcard hb (tube_thicken (by simpa only [dist_comm] using hxy) hx) hyG).2⟩

private def faceOrigin {n : ℕ} (F : Face n) : E n :=
  WithLp.toLp 2 (fun i => (F.base i : ℝ))

private theorem unit_tube_subset_ball {n : ℕ} (F : Face n) :
    tube 1 F.carrier ⊆ Metric.closedBall (faceOrigin F) (2*(n:ℝ)+1) := by
  rintro x ⟨y, hy, hxy⟩
  have hcoord (i : Fin n) : ‖(x-faceOrigin F) i‖ ≤ 2 := by
    have hy' : (F.base i : ℝ) ≤ y i ∧ y i ≤ (F.base i : ℝ)+1 := by
      have h := hy i
      split_ifs at h with hz
      · exact h
      · rw [h]
        constructor <;> linarith
    have hx := abs_lt.mp (show |x i - y i| < 1 from hxy i)
    change ‖x i - (F.base i : ℝ)‖ ≤ 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hy'.1, hy'.2, hx.1, hx.2]
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · have hs : (∑ i : Fin n, ‖(x-faceOrigin F) i‖ ^ 2) ≤ ∑ _i : Fin n, (4:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [hcoord i, norm_nonneg ((x-faceOrigin F) i)]
    have hsum : (∑ _i : Fin n, (4:ℝ)) = (n:ℝ) * 4 := by simp
    rw [hsum] at hs
    nlinarith only [hs, sq_nonneg (n:ℝ)]

private theorem models_near_faces {n : ℕ} (hM : Models n) (H e : ℝ) (hH : 1 ≤ H) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, ∀ θ : E n → E n, 0 ≤ d → d ≤ δ → Coarse H d θ →
      ∃ G : Face n → (E n ≃ₜ E n), (∀ F, BL H univ (G F)) ∧
        ∀ F, Close e (tube 1 F.carrier) (G F) θ := by
  obtain ⟨δ, hδ, h⟩ := hM H (2*(n:ℝ)+1) e hH (by positivity) he
  refine ⟨δ, hδ, ?_⟩
  intro d θ hd hdδ hθ
  have h' (F : Face n) := h d θ hd hdδ hθ (faceOrigin F)
  choose G hG hc using h'
  exact ⟨G, hG, fun F x hx => hc F x (unit_tube_subset_ball F hx)⟩

private theorem far_budget {H A b d e : ℝ} (hH : 1 ≤ H) (hA : 1 ≤ A)
    (hd : d ≤ b/(4*H)) (he : e ≤ b/(8*H*A)) :
    d+2*(A*e) ≤ b/(2*H) := by
  have hH0 : 0 < H := by linarith
  have hA0 : 0 < A := by linarith
  have h := (le_div_iff₀ (show 0 < 8*H*A by positivity)).mp he
  have h' : 2*(A*e) ≤ b/(4*H) := by
    apply (le_div_iff₀ (show 0 < 4*H by positivity)).mpr
    convert h using 1
    ring
  have heq : b/(4*H)+b/(4*H) = b/(2*H) := by field_simp; ring
  linarith only [h', hd, heq]

private theorem onSkeleton_zero {n : ℕ} (hM : Models n) : OnSkeleton n 0 := by
  intro H hH
  let b : ℝ := 1/16
  have hH0 : 0 < H := by linarith
  have hb : 0 < b := by norm_num [b]
  refine ⟨b, 1, max (2*H) (max 1 H), b/(8*H), hb, by norm_num [b], le_rfl, ?_,
    by positivity, ?_⟩
  · refine le_trans (show (1:ℝ) ≤ 2*H by linarith) (le_max_left _ _)
  intro e he heb
  obtain ⟨δ, hδ, hModels⟩ := models_near_faces hM H e hH he
  refine ⟨min δ (b/(4*H)), lt_min hδ (by positivity), ?_⟩
  intro d θ hd hdmin hθ
  obtain ⟨G, hG, hc⟩ := hModels d θ hd (hdmin.trans (min_le_left _ _)) hθ
  let U (i : FacesAt n 0) := tube b i.val.carrier
  let W (_ : FacesAt n 0) : Set (E n) := ∅
  have hFar : d+2*e ≤ b/(2*H) := by
    simpa only [one_mul, mul_one] using far_budget hH (le_refl (1:ℝ))
      (hdmin.trans (min_le_right _ _)) (by simpa only [mul_one] using heb)
  have hOverlap : ∀ i j : FacesAt n 0, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, dist x y < b →
      x ∈ W i ∧ y ∈ W j := by
    intro i j hij x hx y hy hxy
    have hc' := (close_chart_domains (by norm_num [b]) i j hij hx hy hxy).1
    rw [face_boundary_eq_empty_of_card_zero i.val i.property] at hc'
    exact (by obtain ⟨z, hz, _⟩ := hc'; exact (notMem_empty z hz).elim)
  obtain ⟨g,hg,hgc,_⟩ := glueCharts U W ∅ H d e b 1 H hH le_rfl hH
    (fun _ => Subset.rfl) hOverlap hb hFar θ (fun _ => 0) hθ
    (by intro x hx; exact (notMem_empty x hx).elim)
    (fun i => G i.val) (fun i x _ y _ => hG i.val x (mem_univ _) y (mem_univ _))
    (fun _ x hx => (notMem_empty x hx).elim)
    (fun i x hx => hc i.val x (tube_mono (by norm_num [b]) (Subset.refl _) hx))
  rw [tube_skel_iUnion]
  exact ⟨g, hg, by simpa only [one_mul] using hgc⟩

private theorem bl_comp_from_on {n : ℕ} {U : Set (E n)} {J K : ℝ} {f g : E n → E n}
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hF : BL J U f) (hG : BL K univ g) : BL (J*K) U (g ∘ f) := by
  intro x hx y hy
  obtain ⟨h₁, h₂⟩ := hF x hx y hy
  obtain ⟨h₃, h₄⟩ := hG (f x) (mem_univ _) (f y) (mem_univ _)
  constructor
  · change dist x y ≤ J*K*dist (g (f x)) (g (f y))
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₃ hJ)
  · change dist (g (f x)) (g (f y)) ≤ J*K*dist x y
    rw [mul_comm J K, mul_assoc]
    exact h₄.trans (mul_le_mul_of_nonneg_left h₂ hK)

private theorem onSkeleton_succ {n k : ℕ} (hM : Models n) (hBC : BoundaryCorrection n)
    (hPrev : OnSkeleton n k) : OnSkeleton n (k+1) := by
  intro H hH
  have hH0 : 0 < H := by linarith
  obtain ⟨b₀,A₀,J₀,e₀,hb₀,hb₀',hA₀,hJ₀,he₀,hPrev'⟩ := hPrev H hH
  have hJH : 1 ≤ J₀*H := one_le_mul_of_one_le_of_one_le hJ₀ hH
  obtain ⟨c,ε,K,C,hc,hcb,hε,hK,hC,hCorrect⟩ := hBC (J₀*H) b₀ hJH hb₀
  let b : ℝ := min (1/16) (c/4)
  let M : ℝ := H*(A₀+1)
  let A : ℝ := 1+H*(C*M)
  let J : ℝ := max (2*H) (max J₀ (K*H))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb' : b ≤ 1/16 := min_le_left _ _
  have hbc : b+b ≤ c := by linarith only [min_le_right (1/16 : ℝ) (c/4), hc]
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hA : 1 ≤ A := by
    have h : 0 ≤ H*(C*M) := by positivity
    dsimp only [A]
    linarith only [h]
  have hKJ : 1 ≤ K*H := one_le_mul_of_one_le_of_one_le hK hH
  have hJ : 1 ≤ J := le_trans (by linarith : (1:ℝ) ≤ 2*H) (le_max_left _ _)
  let eMax := min e₀ (min (ε/M) (b/(8*H*A)))
  have heMax : 0 < eMax := lt_min he₀ (lt_min (by positivity) (by positivity))
  refine ⟨b,A,J,eMax,hb,by linarith only [hb'],hA,hJ,heMax,?_⟩
  intro e he heMax'
  have hePrev : e ≤ e₀ := heMax'.trans (min_le_left _ _)
  have heCorrect : M*e ≤ ε := by
    rw [mul_comm]
    apply (le_div_iff₀ hMpos).mp
    exact (heMax'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have heFar : e ≤ b/(8*H*A) :=
    (heMax'.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨δ₀, hδ₀, hPrev''⟩ := hPrev' e he hePrev
  obtain ⟨δ₁, hδ₁, hModels⟩ := models_near_faces hM H e hH he
  let δ := min δ₀ (min δ₁ (b/(4*H)))
  refine ⟨δ, lt_min hδ₀ (lt_min hδ₁ (by positivity)), ?_⟩
  intro d θ hd hdδ hθ
  obtain ⟨F₀,hF₀,hF₀c⟩ := hPrev'' d θ hd (hdδ.trans (min_le_left _ _)) hθ
  obtain ⟨G,hG,hGc⟩ := hModels d θ hd
    ((hdδ.trans (min_le_right _ _)).trans (min_le_left _ _)) hθ
  let I := FacesAt n (k+1)
  let R (i : I) : E n → E n := (G i.val).symm ∘ F₀
  have hB (i : I) : tube b₀ i.val.boundary ⊆ tube b₀ (skel n k) :=
    tube_mono le_rfl (face_boundary_subset_skel i.val i.property)
  have hR (i : I) : BL (J₀*H) (tube b₀ i.val.boundary) (R i) := by
    apply bl_comp_from_on (by linarith) hH0.le
      (fun x hx y hy => hF₀ x (hB i hx) y (hB i hy)) (bl_symm (G i.val) (hG i.val))
  have hRc (i : I) : Close (M*e) (tube b₀ i.val.boundary) (R i) id := by
    intro x hx
    have hxF := hB i hx
    have hxG : x ∈ tube 1 i.val.carrier :=
      tube_mono (by linarith only [hb₀'])
        (show i.val.boundary ⊆ i.val.carrier from fun _ h => h.1) hx
    have hDist : dist (F₀ x) (G i.val x) ≤ (A₀+1)*e := by
      have h := dist_triangle (F₀ x) (θ x) (G i.val x)
      have ht₁ := hF₀c x hxF
      have ht₂ := hGc i.val x hxG
      change dist (F₀ x) (θ x) ≤ A₀*e at ht₁
      change dist (G i.val x) (θ x) ≤ e at ht₂
      rw [dist_comm (θ x)] at h
      linarith only [h, ht₁, ht₂]
    change dist ((G i.val).symm (F₀ x)) x ≤ M*e
    have h := (bl_symm (G i.val) (hG i.val) (F₀ x) (mem_univ _)
        (G i.val x) (mem_univ _)).2
    rw [Homeomorph.symm_apply_apply] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hDist hH0.le).trans_eq (by dsimp [M]; ring))
  have hNew (i : I) := hCorrect i.val (M*e) (R i) (by positivity) heCorrect (hR i) (hRc i)
  choose V hV hVc hVA using hNew
  let U (i : I) := tube b i.val.carrier
  let W (i : I) := tube (b+b) i.val.boundary
  let N (i : I) : E n → E n := (G i.val) ∘ (V i)
  have hW (i : I) : W i ⊆ tube b₀ (skel n k) :=
    (tube_mono (hbc.trans hcb) (Subset.refl _)).trans (hB i)
  have hEq (i : I) : EqOn (N i) F₀ (W i) := by
    intro x hx
    have hxc : x ∈ tube c i.val.boundary := tube_mono hbc (Subset.refl _) hx
    change G i.val (V i x) = F₀ x
    rw [hVA i hxc]
    exact (G i.val).apply_symm_apply (F₀ x)
  have hNN (i : I) : BL (K*H) (U i) (N i) := by
    apply bl_comp_from_on (by linarith) hH0.le
      (fun x _ y _ => hV i x (mem_univ _) y (mem_univ _)) (hG i.val)
  have hNclose (i : I) : Close (A*e) (U i) (N i) θ := by
    intro x hx
    have hVx := hVc i x (mem_univ _)
    have hGx := hGc i.val x (tube_mono (by linarith only [hb']) (Subset.refl _) hx)
    have htriangle := dist_triangle (G i.val (V i x)) (G i.val x) (θ x)
    have hGbl := (hG i.val (V i x) (mem_univ _) x (mem_univ _)).2
    change dist (V i x) x ≤ C*(M*e) at hVx
    change dist (G i.val x) (θ x) ≤ e at hGx
    change dist (G i.val (V i x)) (θ x) ≤ A*e
    have hmul := mul_le_mul_of_nonneg_left hVx hH0.le
    dsimp only [A]
    linarith only [htriangle, hGbl, hGx, hmul]
  have hFar : d+2*(A*e) ≤ b/(2*H) :=
    far_budget hH hA ((hdδ.trans (min_le_right _ _)).trans (min_le_right _ _)) heFar
  obtain ⟨g,hg,hgc,_⟩ := glueCharts U W (tube b₀ (skel n k)) H d (A*e) b J₀ (K*H)
    hH hJ₀ hKJ hW
    (fun i j hij x hx y hy hxy => close_chart_domains (by linarith only [hb']) i j hij hx hy hxy)
    hb hFar θ F₀ hθ hF₀ N hNN hEq hNclose
  rw [tube_skel_iUnion]
  exact ⟨g,hg,hgc⟩

/-- Every skeleton admits a uniform small-offset approximation from local
models and one boundary correction lemma. -/
theorem onSkeleton_of_models_boundary {n : ℕ} (hM : Models n) (hBC : BoundaryCorrection n)
    (k : ℕ) : OnSkeleton n k := by
  induction k with
  | zero => exact onSkeleton_zero hM
  | succ k ih => exact onSkeleton_succ hM hBC ih

end BiLipschitzExtension

end

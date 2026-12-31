module

public import BiLipschitzExtension.Grid.Gluing
public import BiLipschitzExtension.Geometry.Paste

@[expose] public section

noncomputable section

open Set

namespace BiLipschitzExtension

private theorem bl_comp_from_on_boundary {n : ℕ} {U : Set (E n)} {J K : ℝ} {f g : E n → E n}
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


/-- The union of subfaces of the boundary of F with dimension below k. -/
def boundaryLayer {n : ℕ} (F : Face n) (k : ℕ) : Set (E n) :=
  {x | ∃ G : Face n, G.axes.card < k ∧ G.carrier ⊆ F.boundary ∧ x ∈ G.carrier}

theorem boundaryLayer_subset_boundary {n : ℕ} (F : Face n) (k : ℕ) :
    boundaryLayer F k ⊆ F.boundary := by
  rintro x ⟨G, _, hG, hx⟩
  exact hG hx

theorem boundaryLayer_zero {n : ℕ} (F : Face n) : boundaryLayer F 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨G, hG, _, _⟩
  omega

theorem boundaryLayer_top {n : ℕ} (F : Face n) : boundaryLayer F n = F.boundary := by
  classical
  apply Subset.antisymm (boundaryLayer_subset_boundary F n)
  rintro x ⟨hx, i, hi, he⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℤ, x i = (v:ℝ) ∧
      ((v:ℝ) = (F.base i:ℝ) ∨ (v:ℝ) = (F.base i:ℝ)+1) := by
    rcases he with h | h
    · exact ⟨F.base i, h, Or.inl rfl⟩
    · exact ⟨F.base i+1, by simpa only [Int.cast_add, Int.cast_one] using h,
        Or.inr (by norm_cast)⟩
  let G : Face n := ⟨fun j => if j = i then v else F.base j, F.axes.erase i⟩
  have hcard := F.axes.card_le_univ
  rw [Fintype.card_fin] at hcard
  have hpos := Finset.card_pos.mpr ⟨i,hi⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · change (F.axes.erase i).card < n
    rw [Finset.card_erase_of_mem hi]
    omega
  · intro y hy
    have hyi : y i = (v:ℝ) := by simpa [G] using hy i
    refine ⟨?_, i, hi, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left hi, hyi]
        rcases hv' with h | h <;> rw [h] <;> constructor <;> linarith
      · simpa [G,hj] using hy j
    · rwa [hyi]
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [G] using hv
    · simpa [G,hj] using hx j

/-- A geometric stage of the finite boundary correction. The input is
already the identity on a tube about the lower-dimensional subfaces. -/
def BoundaryLayerStep (n k : ℕ) : Prop :=
  ∀ L η γ : ℝ, 1 ≤ L → 0 < η → 0 < γ → γ ≤ η →
    ∃ b δ K C : ℝ, 0 < b ∧ b ≤ γ ∧ 0 < δ ∧ 1 ≤ K ∧ 1 ≤ C ∧
      ∀ (F : Face n) (e : ℝ) (h : E n → E n), 0 ≤ e → e ≤ δ →
        BL L (tube η F.boundary) h →
        Close e (tube η F.boundary) h id →
        EqOn h id (tube γ (boundaryLayer F k)) →
        ∃ V : E n ≃ₜ E n, BL K univ V ∧ Close (C*e) univ V id ∧
          EqOn V h (tube b (boundaryLayer F (k+1)))

private def CorrectToLayer (n k : ℕ) : Prop :=
  ∀ L η : ℝ, 1 ≤ L → 0 < η →
    ∃ b δ K C : ℝ, 0 < b ∧ b ≤ η ∧ 0 < δ ∧ 1 ≤ K ∧ 1 ≤ C ∧
      ∀ (F : Face n) (e : ℝ) (h : E n → E n), 0 ≤ e → e ≤ δ →
        BL L (tube η F.boundary) h →
        Close e (tube η F.boundary) h id →
        ∃ V : E n ≃ₜ E n, BL K univ V ∧ Close (C*e) univ V id ∧
          EqOn V h (tube b (boundaryLayer F k))

private theorem correctToLayer_zero (n : ℕ) : CorrectToLayer n 0 := by
  intro L η _ hη
  refine ⟨η,1,1,1,hη,le_rfl,zero_lt_one,le_rfl,le_rfl,?_⟩
  intro F e h he _ _ _
  refine ⟨Homeomorph.refl _, ?_, ?_, ?_⟩
  · intro x _ y _
    simp [Pair]
  · intro x _
    simpa using he
  · rw [boundaryLayer_zero]
    rintro x ⟨y, hy, _⟩
    exact (notMem_empty y hy).elim

private theorem correctToLayer_succ {n k : ℕ} (hPrev : CorrectToLayer n k)
    (hStep : BoundaryLayerStep n k) : CorrectToLayer n (k+1) := by
  intro L η hL hη
  obtain ⟨γ,δ₀,K₀,C₀,hγ,hγη,hδ₀,hK₀,hC₀,hP⟩ := hPrev L η hL hη
  obtain ⟨b,δ₁,K₁,C₁,hb,hbγ,hδ₁,hK₁,hC₁,hN⟩ :=
    hStep (L*K₀) η γ (one_le_mul_of_one_le_of_one_le hL hK₀) hη hγ hγη
  let δ := min δ₀ (δ₁/(1+C₀))
  have hpos : 0 < 1+C₀ := by linarith
  have hCb : 1 ≤ C₀+C₁*(1+C₀) := by
    have h : 0 ≤ C₁*(1+C₀) := by positivity
    linarith only [h,hC₀]
  refine ⟨b,δ,K₁*K₀,C₀+C₁*(1+C₀),hb,hbγ.trans hγη,lt_min hδ₀ (by positivity),
    one_le_mul_of_one_le_of_one_le hK₁ hK₀,hCb,?_⟩
  intro F e h he heδ hh hh'
  obtain ⟨V₀,hV₀,hV₀c,hV₀a⟩ := hP F e h he (heδ.trans (min_le_left _ _)) hh hh'
  let r := V₀.symm ∘ h
  have hR : BL (L*K₀) (tube η F.boundary) r :=
    bl_comp_from_on_boundary (by linarith) (by linarith) hh (bl_symm V₀ hV₀)
  have hRfix : EqOn r id (tube γ (boundaryLayer F k)) := by
    intro x hx
    change V₀.symm (h x) = x
    rw [← hV₀a hx, V₀.symm_apply_apply]
  have hRclose : Close ((1+C₀)*e) (tube η F.boundary) r id := by
    intro x hx
    have h₁ := hh' x hx
    have h₂ := hV₀c (V₀.symm (h x)) (mem_univ _)
    change dist (h x) x ≤ e at h₁
    change dist (V₀ (V₀.symm (h x))) (V₀.symm (h x)) ≤ C₀*e at h₂
    rw [V₀.apply_symm_apply, dist_comm] at h₂
    have ht := dist_triangle (V₀.symm (h x)) (h x) x
    change dist (V₀.symm (h x)) x ≤ (1+C₀)*e
    linarith only [h₁,h₂,ht]
  have hE : (1+C₀)*e ≤ δ₁ := by
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp (heδ.trans (min_le_right _ _))
  obtain ⟨V₁,hV₁,hV₁c,hV₁a⟩ := hN F ((1+C₀)*e) r (by positivity) hE hR hRclose hRfix
  refine ⟨V₁.trans V₀, ?_, ?_, ?_⟩
  · change BL (K₁*K₀) univ ((V₀ : E n → E n) ∘ (V₁ : E n → E n))
    exact bl_comp (by linarith) (by linarith) hV₁ hV₀
  · intro x _
    change dist (V₀ (V₁ x)) x ≤ (C₀+C₁*(1+C₀))*e
    have h₁ := hV₀c (V₁ x) (mem_univ _)
    have h₂ := hV₁c x (mem_univ _)
    have h₃ := dist_triangle (V₀ (V₁ x)) (V₁ x) x
    change dist (V₀ (V₁ x)) (V₁ x) ≤ C₀*e at h₁
    change dist (V₁ x) x ≤ C₁*((1+C₀)*e) at h₂
    linarith only [h₁,h₂,h₃]
  · intro x hx
    change V₀ (V₁ x) = h x
    rw [hV₁a hx]
    exact V₀.apply_symm_apply (h x)

/-- The finite correction follows by correcting one dimension at a time.
The uniform Lipschitz and displacement budgets are chosen before the input
map. The geometric stage is the only input to this recurrence. -/
theorem boundaryCorrection_of_layerSteps (n : ℕ) (h : ∀ k < n, BoundaryLayerStep n k) :
    BoundaryCorrection n := by
  have hC (k : ℕ) (hk : k ≤ n) : CorrectToLayer n k := by
    induction k with
    | zero => exact correctToLayer_zero n
    | succ k ih =>
      exact correctToLayer_succ (ih (Nat.le_of_succ_le hk)) (h k (Nat.lt_of_succ_le hk))
  intro L η hL hη
  obtain ⟨b,δ,K,C,hb,hbη,hδ,hK,hC,h'⟩ := hC n le_rfl L η hL hη
  refine ⟨b,δ,K,C,hb,hbη,hδ,hK,hC,?_⟩
  intro F e f he heδ hf hc
  simpa only [boundaryLayer_top] using h' F e f he heδ hf hc

/-- Normalize a chart and extend the residual on its inner product.
The map on the chart ends must already be the identity. -/
private theorem correction_in_product {n m k : ℕ} (L B ρ : ℝ) (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hP : ProductCorrection m k) :
    ∃ α δ K C : ℝ, 0 < α ∧ α < 1 ∧ 0 < δ ∧ 1 ≤ K ∧ 1 ≤ C ∧
      ∀ (a : E n ≃ₜ ProdE m k), BL B univ a →
      ∀ (e : ℝ) (h : E n → E n), 0 ≤ e → e ≤ δ →
        BL L (a ⁻¹' cylinder m k 1) h →
        Close e (a ⁻¹' cylinder m k 1) h id →
        EqOn h id (a ⁻¹' ends m k ρ) →
        ∃ V : E n ≃ₜ E n, BL K univ V ∧ Close (C*e) univ V id ∧
          EqOn V id (a ⁻¹' cylinder m k 1)ᶜ ∧ EqOn V h (a ⁻¹' cylinder m k α) := by
  have h₁ : 1 ≤ B*L := one_le_mul_of_one_le_of_one_le hB hL
  have h₂ : 1 ≤ (B*L)*B := one_le_mul_of_one_le_of_one_le h₁ hB
  have hB0 : 0 < B := by linarith
  obtain ⟨α,δ,K,C,hα,hα',hδ,hK,hC,h⟩ := hP ((B*L)*B) ρ h₂ hρ hρ'
  refine ⟨α,δ/B,(B*K)*B,B*(C*B),hα,hα',by positivity,?_,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hK) hB
  · exact one_le_mul_of_one_le_of_one_le hB (one_le_mul_of_one_le_of_one_le hC hB)
  intro a ha e f he heδ hF hFc hFix
  let g := (a : E n → ProdE m k) ∘ f ∘ (a.symm : ProdE m k → E n)
  have hS (x : ProdE m k) (hx : x ∈ cylinder m k 1) :
      a.symm x ∈ a ⁻¹' cylinder m k 1 := by simpa using hx
  have hAS := bl_symm a ha
  have hBLg : BL ((B*L)*B) (cylinder m k 1) g := by
    intro x hx y hy
    obtain ⟨h₁,h₂⟩ := hAS x (mem_univ _) y (mem_univ _)
    obtain ⟨h₃,h₄⟩ := hF (a.symm x) (hS x hx) (a.symm y) (hS y hy)
    obtain ⟨h₅,h₆⟩ := ha (f (a.symm x)) (mem_univ _) (f (a.symm y)) (mem_univ _)
    constructor
    · calc
        dist x y ≤ B * dist (a.symm x) (a.symm y) := h₁
        _ ≤ B * (L * dist (f (a.symm x)) (f (a.symm y))) := mul_le_mul_of_nonneg_left h₃ hB0.le
        _ ≤ B * (L * (B * dist (g x) (g y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅ (by linarith)) hB0.le
        _ = B*L*B*dist (g x) (g y) := by ring
    · calc
        dist (g x) (g y) ≤ B * dist (f (a.symm x)) (f (a.symm y)) := h₆
        _ ≤ B * (L * dist (a.symm x) (a.symm y)) := mul_le_mul_of_nonneg_left h₄ hB0.le
        _ ≤ B * (L * (B * dist x y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by linarith)) hB0.le
        _ = B*L*B*dist x y := by ring
  have hCg : Close (B*e) (cylinder m k 1) g id := by
    intro x hx
    have h' := (ha (f (a.symm x)) (mem_univ _) (a.symm x) (mem_univ _)).2
    rw [a.apply_symm_apply] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (hFc _ (hS x hx)) hB0.le)
  have hEg : EqOn g id (ends m k ρ) := by
    intro x hx
    have hy : a.symm x ∈ a ⁻¹' ends m k ρ := by simpa using hx
    change a (f (a.symm x)) = x
    rw [hFix hy]
    exact a.apply_symm_apply x
  have he' : B*e ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hB0).mp heδ
  obtain ⟨W,hW,hWc,hW₀,hWa⟩ := h (B*e) g (by positivity) he' hBLg hCg hEg
  let V := (a.trans W).trans a.symm
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · have hAW : BL (B*K) univ ((W : ProdE m k → ProdE m k) ∘ (a : E n → ProdE m k)) :=
      bl_comp hB0.le (by linarith) ha hW
    change BL ((B*K)*B) univ ((a.symm : ProdE m k → E n) ∘
      ((W : ProdE m k → ProdE m k) ∘ (a : E n → ProdE m k)))
    exact bl_comp (by positivity) hB0.le hAW hAS
  · intro x _
    have hd := (hAS (W (a x)) (mem_univ _) (a x) (mem_univ _)).2
    rw [a.symm_apply_apply] at hd
    have hc := hWc (a x) (mem_univ _)
    change dist (W (a x)) (a x) ≤ C*(B*e) at hc
    change dist (a.symm (W (a x))) x ≤ B*(C*B)*e
    exact hd.trans ((mul_le_mul_of_nonneg_left hc hB0.le).trans_eq (by ring))
  · intro x hx
    change a.symm (W (a x)) = x
    rw [hW₀ hx]
    exact a.symm_apply_apply x
  · intro x hx
    change a.symm (W (a x)) = f x
    rw [hWa hx]
    dsimp [g]
    rw [a.symm_apply_apply, a.symm_apply_apply]

/-- The geometric data needed to correct all faces in a fixed layer.
The chart family can depend on the target face, while distortion and tube
sizes must be uniform. -/
def BoundaryLayerGeometry (n m k : ℕ) : Prop :=
  ∀ η γ : ℝ, 0 < η → 0 < γ → γ ≤ η →
    ∃ B ρ : ℝ, 1 ≤ B ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ α : ℝ, 0 < α → α < 1 →
        ∃ b : ℝ, 0 < b ∧ b ≤ γ ∧
          ∀ F : Face n, ∃ (ι : Type) (a : ι → (E n ≃ₜ ProdE m k)),
            let U := fun i : ι => a i ⁻¹' cylinder m k 1
            let W := fun i : ι => a i ⁻¹' cylinder m k α
            let O := tube γ (boundaryLayer F k)
            (∀ i, BL B univ (a i)) ∧
              (∀ i, IsOpen (U i)) ∧
              Pairwise (fun i j => Disjoint (U i) (U j)) ∧
              (∀ i, U i ⊆ tube η F.boundary) ∧
              (∀ i, a i ⁻¹' ends m k ρ ⊆ O) ∧
              tube b (boundaryLayer F (k+1)) ⊆ (⋃ i, W i) ∪ (O \ ⋃ i, U i)

/-- Disjoint chart corrections of a residual prove a uniform correction
for a whole boundary layer. -/
theorem boundaryLayerStep_of_geometry {n m k : ℕ} (hP : ProductCorrection m k)
    (hGeom : BoundaryLayerGeometry n m k) : BoundaryLayerStep n k := by
  intro L η γ hL hη hγ hγη
  obtain ⟨B,ρ,hB,hρ,hρ',hG⟩ := hGeom η γ hη hγ hγη
  obtain ⟨α,δ,K,C,hα,hα',hδ,hK,hC,hChart⟩ := correction_in_product L B ρ hL hB hρ hρ' hP
  obtain ⟨b,hb,hbγ,hGeo⟩ := hG α hα hα'
  refine ⟨b,δ,K,C,hb,hbγ,hδ,hK,hC,?_⟩
  intro F e h he heδ hBL hClose hFix
  obtain ⟨ι,a,ha,hUopen,hSep,hUin,hEnd,hCover⟩ := hGeo F
  let U (i : ι) := a i ⁻¹' cylinder m k 1
  let W (i : ι) := a i ⁻¹' cylinder m k α
  have hC' (i : ι) := hChart (a i) (ha i) e h he heδ
    (fun x hx y hy => hBL x (hUin i hx) y (hUin i hy))
    (fun x hx => hClose x (hUin i hx)) (hFix.mono (hEnd i))
  choose T hT hTc hT₀ hTa using hC'
  obtain ⟨V,hV,hVeq,hV₀⟩ := paste U T K hK hUopen hSep (fun i => ⟨hT i, hT₀ i⟩)
  refine ⟨V,hV,?_ ,?_⟩
  · intro x _
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [hVeq i hi]
      exact hTc i x (mem_univ _)
    · rw [hV₀ hx, dist_self]
      positivity
  · intro x hx
    rcases hCover hx with h₁ | h₂
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h₁
      have hi' : x ∈ U i := ⟨Metric.ball_subset_ball hα'.le hi.1, hi.2⟩
      exact (hVeq i hi').trans (hTa i hi)
    · exact (hV₀ h₂.2).trans (hFix h₂.1).symm

private def facePoint {n : ℕ} (F : Face n) (t : Fin n → ℝ) : E n :=
  WithLp.toLp 2 (fun i => F.base i + (if i ∈ F.axes then t i else 0))

private theorem facePoint_mem {n : ℕ} (F : Face n) (t : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : facePoint F t ∈ F.carrier := by
  intro i
  by_cases hi : i ∈ F.axes
  · simp only [ite_eq_left hi, facePoint, PiLp.toLp_apply]
    exact ⟨by linarith only [(ht i).1], by linarith only [(ht i).2]⟩
  · simp [facePoint,hi]

private theorem subface_axis {n : ℕ} {F G : Face n} (h : G.carrier ⊆ F.carrier)
    {i : Fin n} (hi : i ∈ G.axes) : i ∈ F.axes := by
  by_contra hFi
  have h0 := h (facePoint_mem G (fun _ => 0) (by simp))
  have h1 := h (facePoint_mem G (fun _ => 1) (by simp))
  have ha : (G.base i : ℝ) = (F.base i : ℝ) := by
    simpa [facePoint, hFi] using h0 i
  have hb : (G.base i : ℝ)+1 = (F.base i : ℝ) := by
    simpa [facePoint, hi, hFi] using h1 i
  linarith only [ha, hb]

private theorem subface_base_of_axis_or_fixed {n : ℕ} {F G : Face n}
    (h : G.carrier ⊆ F.carrier) (i : Fin n) (hi : i ∈ G.axes ∨ i ∉ F.axes) :
    G.base i = F.base i := by
  have h0 := h (facePoint_mem G (fun _ => 0) (by simp))
  rcases hi with hi | hi
  · have hFi := subface_axis h hi
    have h1 := h (facePoint_mem G (fun _ => 1) (by simp))
    have ha : (F.base i : ℝ) ≤ (G.base i : ℝ) := by
      have hz := h0 i
      simp [facePoint,hFi] at hz
      exact_mod_cast hz.1
    have hb : (G.base i : ℝ) + 1 ≤ (F.base i : ℝ) + 1 := by
      have hz := h1 i
      simp [facePoint,hi,hFi] at hz
      have he : (G.base i : ℝ) ≤ (F.base i : ℝ) := by exact_mod_cast hz.2
      linarith only [he]
    have hEq : (G.base i : ℝ) = (F.base i : ℝ) := by linarith only [ha,hb]
    exact_mod_cast hEq
  · have hz := h0 i
    simp [facePoint,hi] at hz
    exact_mod_cast hz

private theorem subface_base_endpoint {n : ℕ} {F G : Face n}
    (h : G.carrier ⊆ F.carrier) (i : Fin n) (hi : i ∈ F.axes) :
    G.base i = F.base i ∨ G.base i = F.base i+1 := by
  have h0 := h (facePoint_mem G (fun _ => 0) (by simp))
  have hz := h0 i
  simp [facePoint,hi] at hz
  have ha : F.base i ≤ G.base i := by exact_mod_cast hz.1
  have hb : G.base i ≤ F.base i+1 := by exact_mod_cast hz.2
  omega

/-- Squared transverse distance to the plane of a lattice face. -/
private def transverseSq {n : ℕ} (G : Face n) (x : E n) : ℝ :=
  ∑ i ∈ G.axesᶜ, (x i - (G.base i : ℝ))^2

private def faceProduct {n : ℕ} (G : Face n) (d s : ℝ) : Set (E n) :=
  {x | transverseSq G x < s^2 ∧ ∀ i ∈ G.axes, (G.base i : ℝ)+d < x i ∧ x i < (G.base i : ℝ)+1-d}

private theorem faceProduct_transverse {n : ℕ} {G : Face n} {d s : ℝ} (hs : 0 < s)
    {x : E n} (hx : x ∈ faceProduct G d s) {i : Fin n} (hi : i ∉ G.axes) :
    |x i - (G.base i : ℝ)| < s := by
  have h₁ := Finset.single_le_sum (s := G.axesᶜ)
    (f := fun j => (x j - (G.base j : ℝ))^2) (fun j _ => sq_nonneg _) (Finset.mem_compl.mpr hi)
  have h₂ := h₁.trans_lt hx.1
  exact abs_lt.mpr ⟨by nlinarith only [h₂, hs, sq_nonneg (x i - (G.base i : ℝ) + s)],
    by nlinarith only [h₂, hs, sq_nonneg (x i - (G.base i : ℝ) - s)]⟩

private theorem faceProduct_subset_tube {n : ℕ} (G : Face n) {d s : ℝ}
    (hd : 0 ≤ d) (hs : 0 < s) : faceProduct G d s ⊆ tube s G.carrier := by
  classical
  intro x hx
  let y : E n := WithLp.toLp 2 (fun i => if i ∈ G.axes then x i else G.base i)
  refine ⟨y, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ G.axes
    · obtain ⟨hl,hr⟩ := hx.2 i hi
      simp only [y, ite_eq_left hi]
      exact ⟨by linarith only [hd,hl], by linarith only [hd,hr]⟩
    · simp [y,hi]
  · intro i
    change |x i-y i| < s
    by_cases hi : i ∈ G.axes
    · simpa [y,hi] using hs
    · simpa [y,hi] using faceProduct_transverse hs hx hi

private theorem away_from_other_subface {n : ℕ} {F G H : Face n}
    (hG : G.carrier ⊆ F.carrier) (hH : H.carrier ⊆ F.carrier)
    (hne : H ≠ G) (hcard : G.axes.card ≤ H.axes.card) {b d s : ℝ}
    (hbd : b ≤ d) (hbs : b+s ≤ 1) (hs : 0 < s)
    {x : E n} (hx : x ∈ tube b G.carrier) : x ∉ faceProduct H d s := by
  intro hp
  obtain ⟨y,hy,hxy⟩ := hx
  by_cases he : H.axes = G.axes
  · obtain ⟨i, hi⟩ : ∃ i, H.base i ≠ G.base i := by
      by_contra! h
      exact hne (by
        have hbase := funext h
        cases H
        cases G
        cases hbase
        cases he
        rfl)
    have hiH : i ∉ H.axes := by
      intro him
      exact hi ((subface_base_of_axis_or_fixed hH i (Or.inl him)).trans
        (subface_base_of_axis_or_fixed hG i (Or.inl (he ▸ him))).symm)
    have hiG : i ∉ G.axes := he ▸ hiH
    have hY : y i = (G.base i : ℝ) := by simpa only [ite_eq_right hiG] using hy i
    have h₁ := faceProduct_transverse hs hp hiH
    have h₂ : |x i - (G.base i : ℝ)| < b := hY ▸ (hxy i)
    have hne' : |(H.base i : ℝ) - (G.base i : ℝ)| < 1 := by
      have h₁' := abs_lt.mp h₁
      have h₂' := abs_lt.mp h₂
      apply abs_lt.mpr
      constructor <;> linarith only [h₁'.1,h₁'.2,h₂'.1,h₂'.2,hbs]
    have hz : |H.base i - G.base i| < (1:ℤ) := by exact_mod_cast hne'
    have hz' := abs_lt.mp hz
    apply hi
    omega
  · obtain ⟨i, hiH, hiG⟩ : ∃ i, i ∈ H.axes ∧ i ∉ G.axes := by
      by_contra! h
      exact he (Finset.eq_of_subset_of_card_le (fun i hi => h i hi) hcard)
    have hiF := subface_axis hH hiH
    have hbase := subface_base_of_axis_or_fixed hH i (Or.inl hiH)
    have hY : y i = (G.base i : ℝ) := by simpa only [ite_eq_right hiG] using hy i
    have h₂ : |x i - (G.base i : ℝ)| < b := hY ▸ (hxy i)
    have h₂' := abs_lt.mp h₂
    have h₁ := hp.2 i hiH
    rcases subface_base_endpoint hG i hiF with h | h
    · rw [hbase] at h₁
      rw [h] at h₂'
      linarith only [h₁.1,h₂'.2,hbd]
    · rw [hbase] at h₁
      rw [h, Int.cast_add, Int.cast_one] at h₂'
      linarith only [h₁.2,h₂'.1,hbd]

/-- Fix one varying coordinate of a face at an endpoint. -/
private def endpointSubface {n : ℕ} (G : Face n) (i : Fin n) (v : ℤ) : Face n :=
  ⟨fun j => if j = i then v else G.base j, G.axes.erase i⟩

private theorem endpointSubface_subset {n : ℕ} (G : Face n) {i : Fin n} (hi : i ∈ G.axes)
    {v : ℤ} (hv : v = G.base i ∨ v = G.base i+1) :
    (endpointSubface G i v).carrier ⊆ G.carrier := by
  classical
  intro x hx j
  by_cases hj : j = i
  · subst j
    have he : x i = (v:ℝ) := by simpa [endpointSubface] using hx i
    rw [ite_eq_left hi, he]
    rcases hv with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith
  · simpa [endpointSubface,hj] using hx j

private theorem endpoint_of_close {n k : ℕ} {F G : Face n} (hG : G.carrier ⊆ F.boundary)
    (hcard : G.axes.card = k) {i : Fin n} (hi : i ∈ G.axes) {v : ℤ}
    (hv : v = G.base i ∨ v = G.base i+1) {x y : E n} {b γ : ℝ}
    (hy : y ∈ G.carrier) (hxy : x-y ∈ cube n b) (hbγ : b ≤ γ)
    (hxi : |x i - (v:ℝ)| < γ) : x ∈ tube γ (boundaryLayer F k) := by
  classical
  let z : E n := WithLp.toLp 2 (fun j => if j = i then v else y j)
  refine ⟨z, ⟨endpointSubface G i v, ?_, (endpointSubface_subset G hi hv).trans hG, ?_⟩, ?_⟩
  · change (G.axes.erase i).card < k
    have hp := Finset.card_pos.mpr ⟨i,hi⟩
    rw [Finset.card_erase_of_mem hi]
    omega
  · intro j
    by_cases hj : j = i
    · simp [endpointSubface,z,hj]
    · simpa [endpointSubface,z,hj] using hy j
  · intro j
    change |x j - z j| < γ
    by_cases hj : j = i
    · simpa [z,hj] using hxi
    · exact (by simpa [z,hj] using hxy j : |x j-z j| < b).trans_le hbγ

private theorem transverseSq_near_face {n : ℕ} {G : Face n} {b s : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hbs : b ≤ s/(2*((n:ℝ)+1)))
    {x : E n} (hx : x ∈ tube b G.carrier) : transverseSq G x < s^2 := by
  obtain ⟨y,hy,hxy⟩ := hx
  have hs' : (∑ i ∈ G.axesᶜ, (x i - (G.base i : ℝ))^2) ≤ ∑ _i ∈ G.axesᶜ, b^2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hY : y i = (G.base i : ℝ) := by
      simpa only [ite_eq_right (Finset.mem_compl.mp hi)] using hy i
    have h' : |x i - y i| < b := hxy i
    have hh : |x i - (G.base i : ℝ)| < b := by simpa only [← hY] using h'
    have hp := abs_lt.mp hh
    nlinarith only [hp.1,hp.2,hb,
      mul_nonneg (sub_nonneg.mpr hp.2.le) (show 0 ≤ b+(x i-(G.base i:ℝ)) by linarith only [hp.1])]
  have hcard : (G.axesᶜ.card : ℝ) ≤ (n:ℝ) := by
    have h := G.axesᶜ.card_le_univ
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hlarge : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
  have hB : b*((n:ℝ)+1) ≤ s/2 := by
    have hh := (le_div_iff₀ (show (0:ℝ) < 2*((n:ℝ)+1) by positivity)).mp hbs
    linarith only [hh]
  have hsq : (b*((n:ℝ)+1))^2 ≤ (s/2)^2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ s/2 + b*((n:ℝ)+1) by positivity)
    nlinarith only [hmul]
  have hsum' := mul_le_mul_of_nonneg_right (hcard.trans hlarge) (sq_nonneg b)
  unfold transverseSq
  simp only [Finset.sum_const, nsmul_eq_mul] at hs'
  nlinarith only [hs',hsq,hsum',sq_pos_of_pos hs]

private abbrev LayerFaces {n : ℕ} (F : Face n) (k : ℕ) :=
  {G : Face n // G.axes.card = k ∧ G.carrier ⊆ F.boundary}

private theorem faceProduct_disjoint {n k : ℕ} (F : Face n) {d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hsd : s ≤ d) (hsSmall : s+s ≤ 1) :
    Pairwise (fun i j : LayerFaces F k => Disjoint (faceProduct i.val d s) (faceProduct j.val d s)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  have hGa : i.val.carrier ⊆ F.carrier := fun _ h => (i.property.2 h).1
  have hHa : j.val.carrier ⊆ F.carrier := fun _ h => (j.property.2 h).1
  have hin := faceProduct_subset_tube i.val hd.le hs hi
  exact away_from_other_subface hGa hHa (fun h => hij (Subtype.ext h.symm))
    (i.property.1.trans j.property.1.symm).le hsd hsSmall hs hin hj

private theorem layer_cover_by_faceProducts {n k : ℕ} (F : Face n) {b γ d s α : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (hbd : b ≤ d) (hbs : b+s ≤ 1) (hdγ : d+b < γ)
    (hbα : b ≤ (α*s)/(2*((n:ℝ)+1))) :
    tube b (boundaryLayer F (k+1)) ⊆
      (⋃ i : LayerFaces F k, faceProduct i.val d (α*s)) ∪
      (tube γ (boundaryLayer F k) \ ⋃ i : LayerFaces F k, faceProduct i.val d s) := by
  rintro x ⟨y,⟨G,hGk,hG,hy⟩,hxy⟩
  have hGF : G.carrier ⊆ F.carrier := fun _ h => (hG h).1
  have hx : x ∈ tube b G.carrier := ⟨y,hy,hxy⟩
  have hbγ : b ≤ γ := by linarith only [hd,hdγ]
  by_cases hEq : G.axes.card = k
  · let j : LayerFaces F k := ⟨G,hEq,hG⟩
    by_cases hLong : ∀ i ∈ G.axes, (G.base i : ℝ)+d < x i ∧ x i < (G.base i : ℝ)+1-d
    · left
      exact mem_iUnion.mpr ⟨j, transverseSq_near_face hb (mul_pos hα hs) hbα hx, hLong⟩
    · right
      have hOutside : x ∉ ⋃ i : LayerFaces F k, faceProduct i.val d s := by
        intro hh
        obtain ⟨i,hi⟩ := mem_iUnion.mp hh
        by_cases hEq' : i.val = G
        · rw [hEq'] at hi
          exact hLong hi.2
        · have hHF : i.val.carrier ⊆ F.carrier := fun _ h => (i.property.2 h).1
          exact away_from_other_subface hGF hHF hEq' (hEq.trans i.property.1.symm).le
            hbd hbs hs hx hi
      refine ⟨?_, hOutside⟩
      push Not at hLong
      obtain ⟨i,hi,hbad⟩ := hLong
      have hyi : (G.base i : ℝ) ≤ y i ∧ y i ≤ (G.base i : ℝ)+1 := by
        simpa only [ite_eq_left hi] using hy i
      have hxyi := abs_lt.mp (show |x i-y i| < b from hxy i)
      by_cases hLo : (G.base i : ℝ)+d < x i
      · have ha := hbad hLo
        apply endpoint_of_close hG hEq hi (v := G.base i+1) (Or.inr rfl) hy hxy hbγ
        push_cast
        apply abs_lt.mpr
        constructor <;> linarith only [ha,hyi.2,hxyi.2,hdγ,hb,hd]
      · have ha := le_of_not_gt hLo
        apply endpoint_of_close hG hEq hi (v := G.base i) (Or.inl rfl) hy hxy hbγ
        apply abs_lt.mpr
        constructor <;> linarith only [ha,hyi.1,hxyi.1,hdγ,hb,hd]
  · right
    have hlt : G.axes.card < k := by omega
    refine ⟨⟨y,⟨G,hlt,hG,hy⟩,cube_mono hbγ hxy⟩,?_⟩
    intro hx'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    have hHF : i.val.carrier ⊆ F.carrier := fun _ h => (i.property.2 h).1
    have hiG : i.val ≠ G := by
      intro h
      exact hEq (h ▸ i.property.1)
    exact away_from_other_subface hGF hHF hiG (hlt.le.trans_eq i.property.1.symm) hbd hbs hs hx hi

private theorem old_layer_contains_product_ends {n k : ℕ} {F G : Face n}
    (hG : G.carrier ⊆ F.boundary) (hk : G.axes.card = k) {d s γ : ℝ}
    (hd : 0 < d) (_hd' : d < 1/2) (hs : 0 < s) (hsγ : s ≤ γ) (hdγ : 2*d < γ)
    {x : E n} (hx : x ∈ faceProduct G d s) {i : Fin n} (hi : i ∈ G.axes)
    (hFar : (1-d)*(1/2-d) < |x i - ((G.base i : ℝ)+1/2)|) :
    x ∈ tube γ (boundaryLayer F k) := by
  obtain ⟨y,hy,hxy⟩ := faceProduct_subset_tube G hd.le hs hx
  obtain ⟨h₁,h₂⟩ := hx.2 i hi
  have hh : (1-d)*(1/2-d) ≥ 1/2 - 2*d := by nlinarith only [hd,sq_nonneg d]
  rcases le_or_gt ((G.base i : ℝ)+1/2) (x i) with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hFar
    apply endpoint_of_close hG hk hi (v := G.base i+1) (Or.inr rfl) hy hxy hsγ
    push_cast
    apply abs_lt.mpr
    constructor <;> linarith only [hFar,hh,h₂,hdγ,hd]
  · rw [abs_of_neg (sub_neg.mpr hu)] at hFar
    apply endpoint_of_close hG hk hi (v := G.base i) (Or.inl rfl) hy hxy hsγ
    apply abs_lt.mpr
    constructor <;> linarith only [hFar,hh,h₁,hdγ,hd]

private theorem exists_face_index_split {n m k : ℕ} (G : Face n) (hk : G.axes.card = k)
    (hn : (m+1)+k = n) :
    ∃ e : Fin (m+1) ⊕ Fin k ≃ Fin n,
      (∀ i, e (Sum.inl i) ∉ G.axes) ∧ (∀ i, e (Sum.inr i) ∈ G.axes) := by
  classical
  let p (i : Fin n) := i ∈ G.axes
  let hL : Fintype.card {i : Fin n // ¬ p i} = m+1 := by
    have hh : Fintype.card {i : Fin n // ¬ p i} = G.axesᶜ.card := by
      rw [← Fintype.card_coe (G.axesᶜ)]
      apply Fintype.card_congr
      refine Equiv.subtypeEquivRight ?_
      intro i
      exact (Finset.mem_compl).symm
    rw [hh,Finset.card_compl, Fintype.card_fin,hk,← hn,Nat.add_sub_cancel]
  let hR : Fintype.card {i : Fin n // p i} = k := (Fintype.card_coe G.axes).trans hk
  let eL := (Fintype.equivFinOfCardEq hL).symm
  let eR := (Fintype.equivFinOfCardEq hR).symm
  let e : Fin (m+1) ⊕ Fin k ≃ Fin n :=
    ((Equiv.sumCongr eL eR).trans (Equiv.sumComm _ _)).trans (Equiv.sumCompl p)
  refine ⟨e, ?_, ?_⟩
  · intro i
    simpa [e] using (eL i).property
  · intro i
    simp [e, p]

private def splitE {n m k : ℕ} (e : Fin (m+1) ⊕ Fin k ≃ Fin n) :
    E n ≃L[ℝ] ProdE m k :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).toContinuousLinearEquiv.trans
    EuclideanSpace.sumEquivProd

private theorem splitE_apply_left {n m k : ℕ} (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (x : E n) (i : Fin (m+1)) : (splitE e x).1 i = x (e (Sum.inl i)) := rfl

private theorem splitE_apply_right {n m k : ℕ} (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (x : E n) (i : Fin k) : (splitE e x).2 i = x (e (Sum.inr i)) := rfl

private theorem splitE_squares {n m k : ℕ} (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (x : E n) : ‖(splitE e x).1‖^2 + ‖(splitE e x).2‖^2 = ‖x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, splitE_apply_left, splitE_apply_right]
  rw [← Fintype.sum_sum_type (f := fun i => (x (e i))^2)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem splitE_bounds {n m k : ℕ} (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (x : E n) : ‖splitE e x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 2*‖splitE e x‖ := by
  have he := splitE_squares e x
  change max ‖(splitE e x).1‖ ‖(splitE e x).2‖ ≤ ‖x‖ ∧
    ‖x‖ ≤ 2*max ‖(splitE e x).1‖ ‖(splitE e x).2‖
  rcases le_total ‖(splitE e x).1‖ ‖(splitE e x).2‖ with h | h
  · rw [max_eq_right h]
    have hh : 0 ≤ (‖(splitE e x).2‖ - ‖(splitE e x).1‖) *
        (‖(splitE e x).2‖ + ‖(splitE e x).1‖) := mul_nonneg (sub_nonneg.mpr h) (by positivity)
    constructor
    · nlinarith only [he, norm_nonneg x, norm_nonneg (splitE e x).2, sq_nonneg ‖(splitE e x).1‖,
        mul_nonneg (norm_nonneg x) (norm_nonneg (splitE e x).2)]
    · nlinarith only [he, hh, norm_nonneg x, norm_nonneg (splitE e x).2, sq_nonneg ‖(splitE e x).2‖,
        mul_nonneg (norm_nonneg x) (norm_nonneg (splitE e x).2)]
  · rw [max_eq_left h]
    have hh : 0 ≤ (‖(splitE e x).1‖ - ‖(splitE e x).2‖) *
        (‖(splitE e x).1‖ + ‖(splitE e x).2‖) := mul_nonneg (sub_nonneg.mpr h) (by positivity)
    constructor
    · nlinarith only [he, norm_nonneg x, norm_nonneg (splitE e x).1, sq_nonneg ‖(splitE e x).2‖,
        mul_nonneg (norm_nonneg x) (norm_nonneg (splitE e x).1)]
    · nlinarith only [he, hh, norm_nonneg x, norm_nonneg (splitE e x).1, sq_nonneg ‖(splitE e x).1‖,
        mul_nonneg (norm_nonneg x) (norm_nonneg (splitE e x).1)]

private def faceCenter {n : ℕ} (G : Face n) : E n := facePoint G (fun _ => 1/2)

private def faceChart {n m k : ℕ} (G : Face n) (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (d s : ℝ) (hd : d < 1/2) (hs : 0 < s) : E n ≃ₜ ProdE m k :=
  ((Homeomorph.addLeft (-faceCenter G)).trans (splitE e).toHomeomorph).trans
    ((Homeomorph.smul (Units.mk0 s hs.ne')⁻¹).prodCongr
      (Homeomorph.smul (Units.mk0 ((1/2:ℝ)-d) (by linarith))⁻¹))

private theorem faceChart_apply {n m k : ℕ} (G : Face n) (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    {d s : ℝ} (hd : d < 1/2) (hs : 0 < s) (x : E n) :
    faceChart G e d s hd hs x =
      (s⁻¹ • (splitE e (x-faceCenter G)).1, (1/2-d)⁻¹ • (splitE e (x-faceCenter G)).2) := by
  change (s⁻¹ • (splitE e (-faceCenter G + x)).1,
      (1/2-d)⁻¹ • (splitE e (-faceCenter G + x)).2) = _
  rw [neg_add_eq_sub]

private theorem faceChart_left_coord {n m k : ℕ} (G : Face n) (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (he : ∀ i, e (Sum.inl i) ∉ G.axes) {d s : ℝ} (hd : d < 1/2) (hs : 0 < s) (x : E n)
    (i : Fin (m+1)) :
    (faceChart G e d s hd hs x).1 i = (x (e (Sum.inl i)) - G.base (e (Sum.inl i)))/s := by
  rw [faceChart_apply, PiLp.smul_apply, splitE_apply_left]
  simp [PiLp.sub_apply, faceCenter, facePoint, he i, div_eq_inv_mul]

private theorem faceChart_right_coord {n m k : ℕ} (G : Face n) (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (he : ∀ i, e (Sum.inr i) ∈ G.axes) {d s : ℝ} (hd : d < 1/2) (hs : 0 < s) (x : E n)
    (i : Fin k) :
    (faceChart G e d s hd hs x).2 i =
      (x (e (Sum.inr i)) - ((G.base (e (Sum.inr i)) : ℝ) + 1/2))/(1/2-d) := by
  rw [faceChart_apply, PiLp.smul_apply, splitE_apply_right]
  simp [PiLp.sub_apply, faceCenter, facePoint, he i, div_eq_inv_mul]

private def fixedIndexEquiv {n m k : ℕ} (G : Face n) (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (hL : ∀ i, e (Sum.inl i) ∉ G.axes) (hR : ∀ i, e (Sum.inr i) ∈ G.axes) :
    Fin (m+1) ≃ ↥G.axesᶜ :=
  Equiv.ofBijective (fun i => ⟨e (Sum.inl i), Finset.mem_compl.mpr (hL i)⟩)
    ⟨fun _ _ h => Sum.inl.inj (e.injective (congrArg Subtype.val h)), fun j => by
      obtain ⟨i | i, hi⟩ := e.surjective j.val
      · exact ⟨i,Subtype.ext hi⟩
      · exact ((Finset.mem_compl.mp j.property) (hi ▸ hR i)).elim⟩

private theorem varyingIndex_surj {n m k : ℕ} (G : Face n) (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (hL : ∀ i, e (Sum.inl i) ∉ G.axes) {i : Fin n} (hi : i ∈ G.axes) :
    ∃ q, e (Sum.inr q) = i := by
  obtain ⟨j | j, hj⟩ := e.surjective i
  · exact (hL j (hj.symm ▸ hi)).elim
  · exact ⟨j,hj⟩

private theorem chart_transverseSq {n m k : ℕ} (G : Face n) (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (hL : ∀ i, e (Sum.inl i) ∉ G.axes) (hR : ∀ i, e (Sum.inr i) ∈ G.axes)
    {d s : ℝ} (hd : d < 1/2) (hs : 0 < s) (x : E n) :
    ‖(faceChart G e d s hd hs x).1‖^2 = transverseSq G x / s^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [faceChart_left_coord G e hL hd hs, div_pow]
  rw [← Finset.sum_div, transverseSq]
  congr 1
  let E' := fixedIndexEquiv G e hL hR
  calc
    _ = ∑ i : ↥G.axesᶜ, (x i.val - (G.base i.val : ℝ))^2 :=
      Fintype.sum_equiv E' _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort (G.axesᶜ) (fun i => (x i - (G.base i : ℝ))^2)

private theorem chart_varying_unit {n m k : ℕ} (G : Face n) (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (hL : ∀ i, e (Sum.inl i) ∉ G.axes) (hR : ∀ i, e (Sum.inr i) ∈ G.axes)
    {d s : ℝ} (hd : d < 1/2) (hs : 0 < s) (x : E n) :
    (faceChart G e d s hd hs x).2 ∈ cube k 1 ↔
      ∀ i ∈ G.axes, (G.base i : ℝ)+d < x i ∧ x i < (G.base i : ℝ)+1-d := by
  have hpos : 0 < 1/2-d := by linarith
  have hs' (i : Fin k) : |(faceChart G e d s hd hs x).2 i| < 1 ↔
      (G.base (e (Sum.inr i)) : ℝ)+d < x (e (Sum.inr i)) ∧
        x (e (Sum.inr i)) < (G.base (e (Sum.inr i)) : ℝ)+1-d := by
    rw [faceChart_right_coord G e hR hd hs, abs_div, abs_of_pos hpos,
      div_lt_iff₀ hpos, one_mul, abs_lt]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith only [ha,hb]
  constructor
  · intro h i hi
    obtain ⟨q, rfl⟩ := varyingIndex_surj G e hL hi
    exact (hs' q).mp (h q)
  · intro h i
    exact (hs' i).mpr (h _ (hR i))

private theorem chart_preimage_cylinder {n m k : ℕ} (G : Face n)
    (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    (hL : ∀ i, e (Sum.inl i) ∉ G.axes) (hR : ∀ i, e (Sum.inr i) ∈ G.axes)
    {d s : ℝ} (hd : d < 1/2) (hs : 0 < s) {α : ℝ} (hα : 0 < α) :
    faceChart G e d s hd hs ⁻¹' cylinder m k α = faceProduct G d (α*s) := by
  ext x
  change ((faceChart G e d s hd hs x).1 ∈ Metric.ball 0 α ∧
    (faceChart G e d s hd hs x).2 ∈ cube k 1) ↔ _
  rw [chart_varying_unit G e hL hR hd hs, Metric.mem_ball, dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg _) hα.le, chart_transverseSq G e hL hR hd hs,
    div_lt_iff₀ (sq_pos_of_pos hs), ← mul_pow]
  rfl

private theorem chart_BLand {n m k : ℕ} (G : Face n)
    (e : Fin (m+1) ⊕ Fin k ≃ Fin n)
    {d s : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (hs : 0 < s) (hs' : s ≤ 1) :
    BL (max 2 (max s⁻¹ (1/2-d)⁻¹)) univ (faceChart G e d s hd' hs) := by
  intro x _ y _
  have hl0 : 0 < 1/2-d := by linarith
  let a := faceChart G e d s hd' hs
  let r : ProdE m k := splitE e (x-y)
  let B : ℝ := max 2 (max s⁻¹ (1/2-d)⁻¹)
  have hN : dist (a x) (a y) = max (s⁻¹*‖r.1‖) ((1/2-d)⁻¹*‖r.2‖) := by
    dsimp only [a]
    rw [faceChart_apply, faceChart_apply, Prod.dist_eq]
    simp only [dist_eq_norm, ← smul_sub, ← Prod.fst_sub, ← Prod.snd_sub, ← map_sub,
      sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), abs_of_pos (inv_pos.mpr hl0), r]
  have hB₁ : s⁻¹ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂ : (1/2-d)⁻¹ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB₃ : 2 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := by linarith only [hB₃]
  have h₁ : 1 ≤ s⁻¹ := by rw [le_inv_comm₀ zero_lt_one hs]; simpa using hs'
  have h₂ : 1 ≤ (1/2-d)⁻¹ := by rw [le_inv_comm₀ zero_lt_one hl0]; simp; linarith
  obtain ⟨hlo,hup⟩ := splitE_bounds e (x-y)
  change ‖r‖ ≤ ‖x-y‖ at hlo
  change ‖x-y‖ ≤ 2*‖r‖ at hup
  change dist x y ≤ B * dist (a x) (a y) ∧ dist (a x) (a y) ≤ B * dist x y
  rw [hN, dist_eq_norm]
  constructor
  · have hm : ‖r‖ ≤ max (s⁻¹*‖r.1‖) ((1/2-d)⁻¹*‖r.2‖) := by
      rw [Prod.norm_def]
      exact max_le_max (by simpa using mul_le_mul_of_nonneg_right h₁ (norm_nonneg r.1))
        (by simpa using mul_le_mul_of_nonneg_right h₂ (norm_nonneg r.2))
    exact (hup.trans (mul_le_mul_of_nonneg_left hm (by norm_num))).trans
      (mul_le_mul_of_nonneg_right hB₃ (by positivity))
  · apply max_le
    · have hc : ‖r.1‖ ≤ ‖r‖ := le_max_left _ _
      exact (mul_le_mul hB₁ hc (norm_nonneg _) hB0).trans (mul_le_mul_of_nonneg_left hlo hB0)
    · have hc : ‖r.2‖ ≤ ‖r‖ := le_max_right _ _
      exact (mul_le_mul hB₂ hc (norm_nonneg _) hB0).trans (mul_le_mul_of_nonneg_left hlo hB0)

private theorem cylinder_isOpen (m k : ℕ) (a : ℝ) : IsOpen (cylinder m k a) := by
  change IsOpen (_ ×ˢ _)
  apply Metric.isOpen_ball.prod
  have hCube : cube k 1 = ⋂ i : Fin k, {x : E k | |x i| < 1} := by
    ext x
    simp [cube]
  rw [hCube]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).abs) continuous_const

/-- The coordinate decomposition and tube estimates for the boundary
of a unit lattice face provide the product charts for every layer. -/
theorem boundaryLayerGeometry_of_dimension (n m k : ℕ) (hn : m+1+k = n) :
    BoundaryLayerGeometry n m k := by
  classical
  intro η γ hη hγ hγη
  let d : ℝ := min (γ/16) (1/32)
  let s : ℝ := d/4
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₁ : d ≤ γ/16 := min_le_left _ _
  have hd₂ : d ≤ 1/32 := min_le_right _ _
  have hd' : d < 1/2 := by linarith only [hd₂]
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s ≤ 1 := by dsimp [s]; linarith only [hd₂]
  have hsd : s ≤ d := by dsimp [s]; linarith only [hd]
  have hsγ : s ≤ γ := by linarith only [hsd,hd₁,hγ]
  have hdγ : 2*d < γ := by linarith only [hd₁,hγ]
  let B := max (2:ℝ) (max s⁻¹ (1/2-d)⁻¹)
  refine ⟨B,d,(by dsimp [B]; linarith [le_max_left (2:ℝ) (max s⁻¹ (1/2-d)⁻¹)]),hd,
    by linarith only [hd'],?_⟩
  intro α hα hα'
  let b := min (d/4) ((α*s)/(2*((n:ℝ)+1)))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbD : b ≤ d/4 := min_le_left _ _
  have hbα : b ≤ (α*s)/(2*((n:ℝ)+1)) := min_le_right _ _
  have hbd : b ≤ d := by linarith only [hbD,hd]
  have hbγ : b ≤ γ := by linarith only [hbd,hdγ,hd]
  refine ⟨b,hb,hbγ,?_⟩
  intro F
  let I := LayerFaces F k
  have hIndex (i : I) := exists_face_index_split i.val i.property.1 hn
  choose e hL hR using hIndex
  let a (i : I) := faceChart i.val (e i) d s hd' hs
  have hU (i : I) : a i ⁻¹' cylinder m k 1 = faceProduct i.val d s := by
    simpa only [one_mul] using chart_preimage_cylinder i.val (e i) (hL i) (hR i) hd' hs zero_lt_one
  have hW (i : I) : a i ⁻¹' cylinder m k α = faceProduct i.val d (α*s) :=
    chart_preimage_cylinder i.val (e i) (hL i) (hR i) hd' hs hα
  have hIn (i : I) : a i ⁻¹' cylinder m k 1 ⊆ tube η F.boundary := by
    rw [hU]
    exact (faceProduct_subset_tube i.val hd.le hs).trans (tube_mono (hsγ.trans hγη) i.property.2)
  have hEnds (i : I) : a i ⁻¹' ends m k d ⊆ tube γ (boundaryLayer F k) := by
    rintro x ⟨hx,q,hq⟩
    have hx' : x ∈ faceProduct i.val d s := hU i ▸ hx
    have hq' : 1-d < |(faceChart i.val (e i) d s hd' hs x).2 q| := hq
    rw [faceChart_right_coord i.val (e i) (hR i) hd' hs, abs_div, abs_of_pos (by linarith : 0 < 1/2-d),
      lt_div_iff₀ (by linarith : 0 < 1/2-d)] at hq'
    exact old_layer_contains_product_ends i.property.2 i.property.1 hd hd' hs hsγ hdγ hx' (hR i q) hq'
  refine ⟨I,a,(fun i => chart_BLand i.val (e i) hd.le hd' hs hs'),
    (fun i => (cylinder_isOpen m k 1).preimage (a i).continuous_toFun),
    ?_, hIn, hEnds, ?_⟩
  · simp_rw [hU]
    exact faceProduct_disjoint F hd hs hsd (by dsimp [s]; linarith only [hd₂])
  · simp_rw [hU,hW]
    exact layer_cover_by_faceProducts F hb hd hs hα hbd
      (by dsimp [s]; linarith only [hbD,hd₂])
      (by linarith only [hbD,hdγ,hd]) hbα

/-- The product correction theorem supplies a uniform correction near the
boundary of every lattice face, using finitely many dimension layers. -/
theorem boundaryCorrection_of_products (n : ℕ)
    (hP : ∀ m k : ℕ, m+1+k = n → ProductCorrection m k) : BoundaryCorrection n := by
  apply boundaryCorrection_of_layerSteps n
  intro k hk
  have hdim : (n-k-1)+1+k = n := by omega
  exact boundaryLayerStep_of_geometry (hP _ _ hdim) (boundaryLayerGeometry_of_dimension _ _ _ hdim)

end BiLipschitzExtension

end

module

public import BiLipschitzExtension.Compact.Models
public import BiLipschitzExtension.Collar.Dilation

@[expose] public section
noncomputable section
open Set Filter
namespace BiLipschitzExtension

theorem cube_mono {n : ℕ} {a b : ℝ} (h : a ≤ b) : cube n a ⊆ cube n b :=
  fun _ hx i => (hx i).trans_le h

theorem tube_mono {n : ℕ} {A B : Set (E n)} {a b : ℝ}
    (h : a ≤ b) (hAB : A ⊆ B) : tube a A ⊆ tube b B :=
  fun _ ⟨y,hy,hu⟩ => ⟨y,hAB hy,cube_mono h hu⟩

theorem cube_add {n : ℕ} {a b : ℝ} {u v : E n}
    (hu : u ∈ cube n a) (hv : v ∈ cube n b) : u+v ∈ cube n (a+b) := by
  intro i
  rw [PiLp.add_apply]
  exact (abs_add_le _ _).trans_lt (add_lt_add (hu i) (hv i))

theorem cube_of_dist {n : ℕ} {a : ℝ} {x y : E n} (h : dist x y < a) : x-y ∈ cube n a := by
  intro i
  have hi := PiLp.norm_apply_le (p:=2) (x-y) i
  rw [dist_eq_norm] at h
  exact hi.trans_lt h

theorem tube_thicken {n : ℕ} {A : Set (E n)} {a b : ℝ} {x y : E n}
    (hxy : dist x y < a) (hy : y ∈ tube b A) : x ∈ tube (a+b) A := by
  obtain ⟨z,hz,hyz⟩ := hy
  refine ⟨z,hz,?_⟩
  simpa only [sub_add_sub_cancel] using cube_add (cube_of_dist hxy) hyz

theorem coarse_pair_of_close {n : ℕ} {H d e : ℝ} (hH : 1 ≤ H)
    {θ F : E n → E n} (hθ : Coarse H d θ) {x y : E n}
    (hx : dist (F x) (θ x) ≤ e) (hy : dist (F y) (θ y) ≤ e)
    (hfar : d + 2*e ≤ dist x y/(2*H)) : Pair (2*H) F x y := by
  have hH0 : 0 < H := by linarith
  have h1 := dist_triangle (F x) (θ x) (F y)
  have h2 := dist_triangle (θ x) (θ y) (F y)
  rw [dist_comm (θ y) (F y)] at h2
  have h3 := dist_triangle (θ x) (F x) (θ y)
  rw [dist_comm (θ x) (F x)] at h3
  have h4 := dist_triangle (F x) (F y) (θ y)
  obtain ⟨hl,hu⟩ := hθ x y
  have hinv : dist x y / (2*H) ≤ H * dist x y := by
    apply (div_le_iff₀ (by positivity : 0 < 2*H)).mpr
    calc
      _ = 1 * dist x y := by ring
      _ ≤ (H * (2*H)) * dist x y :=
        mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg
      _ = _ := by ring
  have hL : dist x y / (2*H) ≤ dist (F x) (F y) := by
    have he : dist x y/H = 2*(dist x y/(2*H)) := by field_simp
    linarith
  exact ⟨(div_le_iff₀ (by positivity : 0 < 2*H)).mp hL |>.trans_eq (mul_comm _ _), by linarith⟩

/-- The chart selection and both close-pair and far-pair parts of a
skeleton gluing step. Face geometry enters only through the stated overlap
and containment estimates. -/
theorem glueCharts {n : ℕ} {ι : Type} (U W : ι → Set (E n)) (O : Set (E n))
    (H d e b L K : ℝ) (hH : 1 ≤ H) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (Win : ∀ i, W i ⊆ O)
    (hover : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, dist x y < b →
      x ∈ W i ∧ y ∈ W j)
    (hpos : 0 < b) (hfar : d+2*e ≤ b/(2*H)) (θ F : E n → E n)
    (hθ : Coarse H d θ) (hF : BL L O F)
    (G : ι → E n → E n) (hG : ∀ i, BL K (U i) (G i))
    (hag : ∀ i, EqOn (G i) F (W i))
    (hclose : ∀ i, Close e (U i) (G i) θ) :
    ∃ g : E n → E n, BL (max (2*H) (max L K)) (⋃ i, U i) g ∧
      Close e (⋃ i, U i) g θ ∧ ∀ i, EqOn g (G i) (U i) := by
  classical
  let V := fun (x : E n) => if h : ∃ i, x ∈ U i then G h.choose x else 0
  have hV : ∀ i, EqOn V (G i) (U i) := by
    intro i x hx
    have he : ∃ i, x ∈ U i := ⟨i,hx⟩
    simp only [V,dite_eq_left he]
    by_cases hidx : he.choose = i
    · rw [hidx]
    · obtain ⟨h1,h2⟩ := hover he.choose i hidx x he.choose_spec x hx (by simpa)
      rw [hag _ h1, hag _ h2]
  have hc : Close e (⋃ i, U i) V θ := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [hV i hi]
    exact hclose i x hi
  have hm : ∀ {C : ℝ}, C ≤ max (2*H) (max L K) → ∀ {x y}, Pair C V x y →
      Pair (max (2*H) (max L K)) V x y := by
    rintro C hh x y ⟨h1,h2⟩
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hh dist_nonneg),
      h2.trans (mul_le_mul_of_nonneg_right hh dist_nonneg)⟩
  refine ⟨V,?_,hc,hV⟩
  intro x hx y hy
  by_cases hxy : dist x y < b
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    by_cases heq : i = j
    · subst j
      apply hm ((le_max_right L K).trans (le_max_right _ _))
      unfold Pair
      rw [hV i hi,hV i hj]
      exact hG _ x hi y hj
    · obtain ⟨h1,h2⟩ := hover i j heq x hi y hj hxy
      apply hm ((le_max_left L K).trans (le_max_right _ _))
      unfold Pair
      rw [hV i hi,hV j hj,hag i h1,hag j h2]
      exact hF x (Win i h1) y (Win j h2)
  · apply hm (le_max_left _ _)
    exact coarse_pair_of_close hH hθ (hc _ hx) (hc _ hy)
      (hfar.trans (div_le_div_of_nonneg_right (le_of_not_gt hxy) (by positivity)))

end BiLipschitzExtension
end

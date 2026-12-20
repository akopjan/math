module

public import Masks
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace BoxPiercing

/-- The elementary numerical estimate for half of the groups failing. -/
theorem half_failure_bound (A b h C : ℕ) (hh : 0 < h)
    (hC : C ≤ 2^h) (hb : 32*b ≤ A) :
    4*(C * (2*h).choose h * (b^h * A^(2*h-h))) ≤ A^(2*h) := by
  have h₂ : 4*2^h*2^(2*h) ≤ 32^h := by
    calc
      _ = 4*(8:ℕ)^h := by rw [pow_mul]; norm_num; rw [Nat.mul_assoc,←mul_pow]; norm_num
      _ ≤ _ := by
        calc
          _ ≤ 4^h*8^h := Nat.mul_le_mul_right _ (by
            simpa using Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) hh)
          _ = _ := by rw [←mul_pow]; norm_num
  calc
    _ ≤ 4*(2^h * 2^(2*h) * (b^h * A^(2*h-h))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hC (Nat.choose_le_two_pow _ _)))
    _ = (4*2^h*2^(2*h))*b^h*A^h := by
      rw [show 2*h-h = h by omega]; ring
    _ ≤ 32^h*b^h*A^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)
    _ = (32*b)^h*A^h := by rw [mul_pow]
    _ ≤ A^h*A^h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
    _ = _ := by rw [←pow_add,show h+h=2*h by omega]

theorem rare_event_bound (O b q C N E : ℕ) (hO : O = q*b)
    (hnum : 4*C*2^N ≤ q^E) :
    4*(C*N.choose E*(b^E*O^(N-E))) ≤ O^N := by
  by_cases hE : E ≤ N
  · calc
      _ ≤ 4*(C*2^N*(b^E*O^(N-E))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)))
      _ = (4*C*2^N)*b^E*O^(N-E) := by ring
      _ ≤ q^E*b^E*O^(N-E) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnum)
      _ = O^N := by rw [←mul_pow,←hO,←pow_add,Nat.add_sub_of_le hE]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.mul_zero,Nat.zero_mul,Nat.mul_zero]
    exact Nat.zero_le _

/-- If an event costs a factor 2 in cardinality per sampled vertex,
then D larger than the number of coordinates suffices for all corners. -/
theorem sampling_numerical (O b N D d : ℕ) (hO : 0 < O)
    (hb : 2*N*b ≤ O) (hd : d < D) :
    2^d * N.choose D * (b^D * O^(N-D)) < O^N := by
  by_cases hD : D ≤ N
  · have hh : 0 < D := by omega
    by_cases hz : N*b = 0
    · have hz' : N^D*b^D = 0 := by rw [←mul_pow,hz,zero_pow (by omega)]
      calc
        _ ≤ 2^d*N^D*(b^D*O^(N-D)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
        _ = 0 := by rw [show 2^d*N^D*(b^D*O^(N-D)) = 2^d*(N^D*b^D)*O^(N-D) by ring,hz']; simp
        _ < _ := pow_pos hO _
    · calc
        _ ≤ 2^d*N^D*(b^D*O^(N-D)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
        _ = 2^d*(N*b)^D*O^(N-D) := by rw [mul_pow]; ring
        _ < 2^D*(N*b)^D*O^(N-D) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
            (Nat.pow_lt_pow_right (by decide) hd) (pow_pos (Nat.pos_of_ne_zero hz) _)) (pow_pos hO _)
        _ = (2*N*b)^D*O^(N-D) := by rw [mul_pow,mul_pow]; ring
        _ ≤ O^D*O^(N-D) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
        _ = _ := by rw [←pow_add,Nat.add_sub_of_le hD]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.mul_zero,Nat.zero_mul]
    exact pow_pos hO _

/-- A global matching has a success count of at least one part in 256
of the sample space when q² = 16r. -/
theorem global_count_numerical (a i q r : ℕ) (ha : 3 ≤ a) (hi : 4 ≤ i)
    (hq : q^2 = 16*r) :
    let O := 2^a*q^i
    let b := 2^a*q^(i-4)*r*r
    O = 256*b ∧
    b + r*r*(2^a*q^(i-4)) ≤ r*(2^(a-3)*q^(i-2)) ∧
    32*(O-b)^2048 ≤ O^2048 := by
  dsimp only
  have h₁ : 2^a = 8*2^(a-3) := by
    conv_lhs => rw [show a = 3+(a-3) by omega,pow_add]
    norm_num
  have h₂ : q^i = (16*r)^2*q^(i-4) := by
    conv_lhs => rw [show i = 4+(i-4) by omega,pow_add]
    rw [show q^4 = (q^2)^2 by rw [←pow_mul],hq]
  have h₃ : q^(i-2) = (16*r)*q^(i-4) := by
    conv_lhs => rw [show i-2 = 2+(i-4) by omega,pow_add]
    rw [hq]
  have hO : 2^a*q^i = 256*(2^a*q^(i-4)*r*r) := by rw [h₂]; ring
  refine ⟨hO,?_,?_⟩
  · rw [h₁,h₃]
    ring_nf
    exact le_rfl
  · let b := 2^a*q^(i-4)*r*r
    rw [hO]
    change 32*(256*b-b)^2048 ≤ (256*b)^2048
    rw [show 256*b-b = 255*b by omega]
    calc
      _ = (32*255^2048)*b^2048 := by rw [mul_pow]; ring
      _ ≤ 256^2048*b^2048 := Nat.mul_le_mul_right _ (by set_option exponentiation.threshold 4096 in norm_num)
      _ = _ := (mul_pow 256 b 2048).symm

/-- The corresponding private-block success count is one eighth. -/
theorem private_count_numerical (i : ℕ) (hi : 3 ≤ i) :
    32*(2^i - 2^(i-3))^64 ≤ (2^i)^64 := by
  have h : 2^i = 8*2^(i-3) := by
    conv_lhs => rw [show i = 3+(i-3) by omega,pow_add]
    norm_num
  let b := 2^(i-3)
  rw [h]
  change 32*(8*b-b)^64 ≤ (8*b)^64
  rw [show 8*b-b=7*b by omega,mul_pow,mul_pow,←mul_assoc]
  apply Nat.mul_le_mul_right
  norm_num

end BoxPiercing

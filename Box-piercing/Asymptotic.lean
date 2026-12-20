module

public import Extension
public import Growth
public import Slicing

@[expose] public section
namespace BoxPiercing

open Filter Topology

theorem eventual_square_compare (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ z : ℕ in atTop, a*((z:ℝ)+1)^2 ≤ b*(z:ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_ge (3*a/(b-a))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with z hz hz1
  have hz' : 3*a/(b-a) ≤ (z:ℝ) := hN.trans (by exact_mod_cast hz)
  have h := (div_le_iff₀ (sub_pos.mpr hab)).mp hz'
  have hz1' : (1:ℝ) ≤ z := by exact_mod_cast hz1
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (z:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hz1' ha]

/-- The lower half of the Challenge for every k, in every sufficiently
large dimension. -/
theorem piercing_boxes_lower_of_progression
    (hprogress : ∀ (p M : ℕ), 0 < p → 0 < M →
      ∃ c e H : ℕ, 0 < e ∧ 0 < H ∧ c = M*e ∧
      ∀ᶠ z : ℕ in atTop,
        let h := H*z
        let n := 2^(c*h^2)
        let d := 2^((c+5*e)*h^2)
        ∃ F : Set (Set (Fin d → ℝ)), F.Finite ∧
          (∀ B ∈ F, ∃ a b : Fin d → ℝ, a ≤ b ∧ B = Set.Icc a b) ∧
          (∀ G : Set (Set (Fin d → ℝ)), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ 2^(p-1)) ∧
          ∀ P : Finset (Fin d → ℝ), (∀ B ∈ F, ∃ x ∈ P, x ∈ B) →
            n^p ≤ P.card*d)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    let r : ℝ := Nat.log2 k
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      let X := Fin d → ℝ
      let admissible (F : Set (Set X)) :=
        F.Finite ∧
        (∀ B ∈ F, ∃ a b : X, a ≤ b ∧ B = Set.Icc a b) ∧
        (∀ G : Set (Set X), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ k)
      let pierces (P : Finset X) (F : Set (Set X)) :=
        ∀ B ∈ F, ∃ x ∈ P, x ∈ B
      ∃ F, admissible F ∧ ∀ P, pierces P F → (d : ℝ) ^ (r - ε) ≤ (P.card : ℝ) := by
  classical
  let r := Nat.log2 k
  let p := r+1
  by_cases hnonpos : (r:ℝ) ≤ ε
  · exact ⟨1,fun d hd => piercing_boxes_lower_nonpos k d hk hd ε hnonpos⟩
  have hpos : 0 < (r:ℝ)-ε := sub_pos.mpr (lt_of_not_ge hnonpos)
  obtain ⟨M,hM⟩ := exists_nat_gt (5*(p:ℝ)/ε)
  have hMp : 0 < M := by
    have h : 0 ≤ 5*(p:ℝ)/ε := by positivity
    exact_mod_cast h.trans_lt hM
  obtain ⟨c,e,H,he,hH,hce,hFam⟩ := hprogress p M (by omega) hMp
  let a := ((c+5*e : ℕ):ℝ)*((r:ℝ)-ε)
  let b := (p:ℝ)*c-((c+5*e : ℕ):ℝ)
  have ha : 0 ≤ a := by positivity
  have hab : a < b := by
    have hz := (div_lt_iff₀ hε).mp hM
    have he' : 0 < (e:ℝ) := by exact_mod_cast he
    have hce' : (c:ℝ) = M*(e:ℝ) := by exact_mod_cast hce
    have hp' : (p:ℝ) = (r:ℝ)+1 := by dsimp [p]; push_cast; rfl
    dsimp [a,b]
    push_cast
    nlinarith [mul_lt_mul_of_pos_right hz he',mul_pos he' hε]
  have hboth := hFam.and (eventual_square_compare a b ha hab)
  obtain ⟨z0,hz0⟩ := eventually_atTop.mp hboth
  let Dseq (z : ℕ) := 2^((c+5*e)*(H*z)^2)
  have hseq (z : ℕ) : z < Dseq z := by
    have hpow : z ≤ (c+5*e)*(H*z)^2 := by
      have hH' : z ≤ H*z := Nat.le_mul_of_pos_left _ hH
      have hC : 0 < c+5*e := by omega
      have hzsq : z ≤ z^2 := by nlinarith
      exact (hzsq.trans (Nat.pow_le_pow_left hH' _)).trans (Nat.le_mul_of_pos_left _ hC)
    exact (show z < 2^z from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) hpow)
  refine ⟨Dseq z0,?_⟩
  intro d hd
  let z := Nat.findGreatest (fun z => Dseq z ≤ d) d
  have h0d : z0 ≤ d := (hseq z0).le.trans hd
  have hz : z0 ≤ z := Nat.le_findGreatest (P := fun z => Dseq z ≤ d) h0d hd
  have hd₁ : Dseq z ≤ d := Nat.findGreatest_spec (P := fun z => Dseq z ≤ d) h0d hd
  have hd₂ : d < Dseq (z+1) := by
    by_contra! h
    have hzd : z+1 ≤ d := (hseq (z+1)).le.trans h
    have hh : z+1 ≤ z := Nat.le_findGreatest (P := fun z => Dseq z ≤ d) hzd h
    omega
  obtain ⟨hFz,hcmp⟩ := hz0 z hz
  let h := H*z
  let d0 := Dseq z
  let N := (2^(c*h^2))^p
  change ∃ F : Set (Set (Fin d0 → ℝ)), F.Finite ∧
    (∀ B ∈ F, ∃ a b : Fin d0 → ℝ, a ≤ b ∧ B = Set.Icc a b) ∧
    (∀ G : Set (Set (Fin d0 → ℝ)), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ 2^(p-1)) ∧
    ∀ P : Finset (Fin d0 → ℝ), (∀ B ∈ F, ∃ x ∈ P, x ∈ B) → N ≤ P.card*d0 at hFz
  obtain ⟨F,hF,hbox,hpack,hpierce⟩ := hFz
  obtain ⟨F',hF',hbox',hpack',hpierce'⟩ := extend_family (Fin.castLEEmb hd₁)
    (2^(p-1)) N d0 F hF hbox hpack hpierce
  refine ⟨F',⟨hF',hbox',fun G hG hdis => (hpack' G hG hdis).trans ?_⟩,?_⟩
  · have hr : p-1 = Nat.log2 k := by simp [p,r]
    rw [hr]
    exact Nat.log2_self_le (by omega)
  · intro P hP
    have hcard := hpierce' P hP
    have hcard' : (N:ℝ) ≤ (P.card:ℝ)*(d0:ℝ) := by exact_mod_cast hcard
    have hupper : (d:ℝ)^((r:ℝ)-ε) ≤ ((Dseq (z+1):ℕ):ℝ)^((r:ℝ)-ε) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd₂.le) hpos.le
    have hcmp' : ((c+5*e:ℕ):ℝ)*(H:ℝ)^2*((z:ℝ)+1)^2*((r:ℝ)-ε) ≤
        ((p:ℝ)*c-((c+5*e:ℕ):ℝ))*(H:ℝ)^2*(z:ℝ)^2 := by
      have hh := mul_le_mul_of_nonneg_right hcmp (sq_nonneg (H:ℝ))
      dsimp [a,b] at hh
      nlinarith
    have hkey : ((Dseq (z+1):ℕ):ℝ)^((r:ℝ)-ε)*(d0:ℝ) ≤ (N:ℝ) := by
      dsimp [Dseq,d0,N,h]
      push_cast
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [←Real.rpow_natCast,←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      rw [←Real.rpow_natCast (2:ℝ) (c*(H*z)^2),←Real.rpow_natCast (2^((c*(H*z)^2 : ℕ):ℝ) : ℝ) p,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast at hcmp' ⊢
      ring_nf at hcmp' ⊢
      linarith only [hcmp']
    have hd0 : 0 < (d0:ℝ) := by dsimp [d0,Dseq]; positivity
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right hupper hd0.le).trans (hkey.trans hcard')) hd0

end BoxPiercing

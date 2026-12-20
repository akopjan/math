module

public import EventCounts
public import Witnesses

@[expose] public section
namespace BoxPiercing

/-- If every good group has a successful row, then the total number of
successful rows is at least the number of good groups. -/
theorem group_success_lower {N G : Type*} [Fintype N] [Fintype G]
    [DecidableEq N] [DecidableEq G] (P : N × G → Prop) [∀ x, Decidable (P x)] :
    (Finset.univ.filter (fun n : N => ∃ g : G, P (n,g))).card ≤
      (Finset.univ.filter P).card := by
  classical
  have hsub : Finset.univ.filter (fun n : N => ∃ g : G, P (n,g)) ⊆
      (Finset.univ.filter P).image Prod.fst := by
    intro n hn
    obtain ⟨g,hg⟩ := (Finset.mem_filter.mp hn).2
    exact Finset.mem_image.mpr ⟨(n,g),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Existence of private rows for all triples of distinct slots. The
numerical hypothesis is the ordinary finite union bound over triples. -/
theorem private_rows {I : Type*} [Fintype I] [DecidableEq I]
    (g n D : ℕ)
    (hnum : (Fintype.card I)^3 * n.choose D *
      (((2^Fintype.card I - 2^(Fintype.card I-3))^g)^D *
        ((2^Fintype.card I)^g)^(n-D)) < ((2^Fintype.card I)^g)^n) :
    ∃ f : Fin n × Fin g → I → Bool,
      ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
        n-D ≤ (Finset.univ.filter (fun z => f z i = false ∧ f z j = true ∧ f z k = true)).card := by
  classical
  let J := I × I × I
  let Ω := I → Bool
  let low (a : J) : Finset Ω :=
    if a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2 then
      Finset.univ.filter (fun x => x a.1 = false ∧ x a.2.1 = true ∧ x a.2.2 = true)
    else Finset.univ
  have hl (a : J) : 2^(Fintype.card I-3) ≤ (low a).card := by
    by_cases ha : a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2
    · let s : Finset I := {a.1,a.2.1,a.2.2}
      let v (i : I) : Bool := if i = a.1 then false else true
      have hc : s.card = 3 := by simp [s,ha.1,ha.2.1,ha.2.2]
      have hset : Finset.univ.filter (fun x : Ω => ∀ i ∈ s, x i = v i) ⊆ low a := by
        intro x hx
        have h := (Finset.mem_filter.mp hx).2
        simp only [low,if_pos ha,Finset.mem_filter,Finset.mem_univ,true_and]
        refine ⟨?_,?_,?_⟩
        · simpa [v] using h a.1 (by simp [s])
        · simpa [v,Ne.symm ha.1] using h a.2.1 (by simp [s])
        · simpa [v,Ne.symm ha.2.1] using h a.2.2 (by simp [s])
      have h := prescribed_event_card s v
      rw [hc,Fintype.card_bool] at h
      exact h.symm.le.trans (Finset.card_le_card hset)
    · simp [low,ha,Ω]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  let bl := (2^Fintype.card I - 2^(Fintype.card I-3))^g
  have hlow (a : J) : (Fintype.card Ω - (low a).card)^g ≤ bl := by
    have hΩ : Fintype.card Ω = 2^Fintype.card I := by simp [Ω]
    rw [hΩ]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (hl a) _) _
  obtain ⟨f,hf,_⟩ := grouped_sampling low (K := Empty) (fun k => k.elim)
    g n D bl hlow (fun k => k.elim) (by simpa [J,Ω,bl,pow_succ,Nat.mul_assoc] using hnum)
  refine ⟨fun z => f z.1 z.2,?_⟩
  intro i j k hij hik hjk
  have hb := hf (i,j,k)
  simp only [low,if_pos (show i ≠ j ∧ i ≠ k ∧ j ≠ k from ⟨hij,hik,hjk⟩),
    Finset.mem_filter,Finset.mem_univ,true_and] at hb
  let P (z : Fin n × Fin g) := f z.1 z.2 i = false ∧ f z.1 z.2 j = true ∧ f z.1 z.2 k = true
  have hgood : (Finset.univ.filter (fun i : Fin n => ∃ l : Fin g, P (i,l))).card +
      (Finset.univ.filter (fun i : Fin n => ∀ l : Fin g, ¬ P (i,l))).card = n := by
    simpa only [not_exists,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => ∃ l : Fin g, P (i,l)))
  have hb' : (Finset.univ.filter (fun i : Fin n => ∀ l : Fin g, ¬ P (i,l))).card < D := by
    simpa only [P] using hb
  have hsub : Finset.univ.filter (fun i : Fin n => ∃ l : Fin g, P (i,l)) ⊆
      (Finset.univ.filter (fun z : Fin n × Fin g => P z)).image Prod.fst := by
    intro i hi
    obtain ⟨l,hl⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨(i,l),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩
  have h := (show n-D ≤ (Finset.univ.filter (fun i : Fin n => ∃ l : Fin g, P (i,l))).card by omega).trans
    ((Finset.card_le_card hsub).trans Finset.card_image_le)
  simpa only [P] using h

/-- A global row activates classes with Boolean bits and slots with a
q-ary symbol. A slot occurs in the mask when its class is active and its
symbol equals zero. -/
abbrev GlobalRow (I K : Type*) (q : ℕ) := (K → Bool) × (I → Fin q)

def GlobalOcc {I K : Type*} {q : ℕ} (z0 : Fin q) (cl : I → K)
    (x : GlobalRow I K q) (i : I) : Prop :=
  x.1 (cl i) = true ∧ x.2 i = z0

def GlobalHit {I K : Type*} {q : ℕ} (z0 : Fin q) (cl : I → K)
    (a : K) (M : Finset (I × I)) (x : GlobalRow I K q) : Prop :=
  x.1 a = false ∧ ∃ b ∈ M, GlobalOcc z0 cl x b.1 ∧ GlobalOcc z0 cl x b.2

/-- A single pair in a matching has a success probability at least
1/(8q²), and two disjoint pairs have joint probability at most 1/q⁴.
The bound is expressed in terms of integer sample counts. -/
theorem global_hit_card {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K] {q : ℕ} (z0 : Fin q) (cl : I → K)
    (a : K) (M : Finset (I × I))
    (hpair : ∀ b ∈ M, b.1 ≠ b.2 ∧ cl b.1 ≠ a ∧ cl b.2 ≠ a)
    (hdis : ∀ b ∈ M, ∀ c ∈ M, b ≠ c → Disjoint ({b.1,b.2} : Finset I) {c.1,c.2})
    (G : Finset (GlobalRow I K q)) (hG : ∀ x, GlobalHit z0 cl a M x → x ∈ G) :
    M.card * (2^(Fintype.card K-3)*q^(Fintype.card I-2)) ≤
      G.card +
        M.card*M.card*(2^Fintype.card K*q^(Fintype.card I-4)) := by
  classical
  let Ω := GlobalRow I K q
  let event (b : I × I) : Finset Ω := Finset.univ.filter (fun x =>
    x.1 a = false ∧ GlobalOcc z0 cl x b.1 ∧ GlobalOcc z0 cl x b.2)
  have hl (b : I × I) (hb : b ∈ M) :
      2^(Fintype.card K-3)*q^(Fintype.card I-2) ≤ (event b).card := by
    obtain ⟨hne,hc₁,hc₂⟩ := hpair b hb
    let S : Finset K := {a,cl b.1,cl b.2}
    let F : Finset I := {b.1,b.2}
    let value (i : K) := if i = a then false else true
    let e₁ := Finset.univ.filter (fun f : K → Bool => ∀ i ∈ S, f i = value i)
    let e₂ := Finset.univ.filter (fun f : I → Fin q => ∀ i ∈ F, f i = z0)
    have hS : S.card ≤ 3 := by
      have h := Finset.card_insert_le a ({cl b.1,cl b.2} : Finset K)
      have h' := Finset.card_insert_le (cl b.1) ({cl b.2} : Finset K)
      simp only [Finset.card_singleton] at h'
      change S.card ≤ _ at h
      omega
    have hF : F.card = 2 := by simp [F,hne]
    have h₁ : 2^(Fintype.card K-3) ≤ e₁.card := by
      have h := prescribed_event_card S value
      change e₁.card = _ at h
      rw [Fintype.card_bool] at h
      rw [h]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hS _)
    have h₂ : e₂.card = q^(Fintype.card I-2) := by
      simpa [e₂,hF] using prescribed_event_card F (fun _ => z0)
    have hsub : e₁ ×ˢ e₂ ⊆ event b := by
      rintro ⟨c,f⟩ hx
      obtain ⟨hc,hf⟩ := Finset.mem_product.mp hx
      have h₁ := (Finset.mem_filter.mp hc).2
      have h₂ := (Finset.mem_filter.mp hf).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [GlobalOcc]
      exact ⟨by simpa [value] using h₁ a (by simp [S]),
        ⟨by simpa [value,hc₁] using h₁ (cl b.1) (by simp [S]),h₂ b.1 (by simp [F])⟩,
        ⟨by simpa [value,hc₂] using h₁ (cl b.2) (by simp [S]),h₂ b.2 (by simp [F])⟩⟩
    calc
      _ ≤ e₁.card*e₂.card := Nat.mul_le_mul h₁ (by rw [h₂])
      _ = (e₁ ×ˢ e₂).card := by rw [Finset.card_product]
      _ ≤ _ := Finset.card_le_card hsub
  have hu (b : I × I) (hb : b ∈ M) (c : I × I) (hc : c ∈ M) (hne : b ≠ c) :
      (event b ∩ event c).card ≤ 2^Fintype.card K*q^(Fintype.card I-4) := by
    let F := ({b.1,b.2} : Finset I) ∪ {c.1,c.2}
    have hF : F.card = 4 := by
      rw [Finset.card_union_of_disjoint (hdis b hb c hc hne)]
      simp [(hpair b hb).1,(hpair c hc).1]
    let e := Finset.univ.filter (fun f : I → Fin q => ∀ i ∈ F, f i = z0)
    have he : e.card = q^(Fintype.card I-4) := by
      simpa [e,hF] using prescribed_event_card F (fun _ => z0)
    have hsub : event b ∩ event c ⊆ (Finset.univ : Finset (K → Bool)) ×ˢ e := by
      rintro ⟨z,f⟩ hx
      obtain ⟨hb',hc'⟩ := Finset.mem_inter.mp hx
      obtain ⟨_,hb₁,hb₂⟩ := (Finset.mem_filter.mp hb').2
      obtain ⟨_,hc₁,hc₂⟩ := (Finset.mem_filter.mp hc').2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      intro i hi
      simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with (rfl | rfl) | (rfl | rfl)
      · exact hb₁.2
      · exact hb₂.2
      · exact hc₁.2
      · exact hc₂.2
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product,Finset.card_univ,he,Fintype.card_fun,Fintype.card_bool])
  have h := lower_union_card M event _ _ hl hu
  have hEq : M.biUnion event = Finset.univ.filter (GlobalHit z0 cl a M) := by
    ext x
    simp only [Finset.mem_biUnion,event,Finset.mem_filter,Finset.mem_univ,true_and,GlobalHit]
    constructor
    · rintro ⟨b,hb,hx,hy,hz⟩
      exact ⟨hx,b,hb,hy,hz⟩
    · rintro ⟨hx,b,hb,hy,hz⟩
      exact ⟨b,hb,hx,hy,hz⟩
  have hsub : M.biUnion event ⊆ G := by
    intro x hx
    rw [hEq] at hx
    exact hG x (Finset.mem_filter.mp hx).2
  exact h.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)

attribute [local instance] Classical.propDecidable
/-- Shared rows satisfying every matching-coverage requirement and every
individual mask-size requirement simultaneously. -/
theorem global_rows {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K] {q : ℕ} (z0 : Fin q) (cl : I → K)
    (r g n D E b : ℕ)
    (hb : b + r*r*(2^Fintype.card K*q^(Fintype.card I-4)) ≤
      r*(2^(Fintype.card K-3)*q^(Fintype.card I-2)))
    (hnum : let O := 2^Fintype.card K * q^Fintype.card I
      Fintype.card K * (Fintype.card I^2)^r * (n.choose D *
        (((O-b)^g)^D * (O^g)^(n-D))) +
      Fintype.card I * ((n*g).choose E *
        ((2^Fintype.card K*q^(Fintype.card I-1))^E * O^(n*g-E))) < O^(n*g)) :
    ∃ f : Fin n × Fin g → GlobalRow I K q,
      (∀ i, (Finset.univ.filter (fun z => GlobalOcc z0 cl (f z) i)).card < E) ∧
      (∀ a (M : Finset (I × I)), M.card = r →
        (∀ b ∈ M, b.1 ≠ b.2 ∧ cl b.1 ≠ a ∧ cl b.2 ≠ a) →
        (∀ b ∈ M, ∀ c ∈ M, b ≠ c → Disjoint ({b.1,b.2} : Finset I) {c.1,c.2}) →
        n-D ≤ (Finset.univ.filter (fun z => GlobalHit z0 cl a M (f z))).card) := by
  classical
  let Ω := GlobalRow I K q
  let O := 2^Fintype.card K * q^Fintype.card I
  let J := K × (Fin r → I × I)
  let M (j : J) := Finset.univ.image j.2
  let valid (j : J) := (M j).card = r ∧
    (∀ b ∈ M j, b.1 ≠ b.2 ∧ cl b.1 ≠ j.1 ∧ cl b.2 ≠ j.1) ∧
    (∀ b ∈ M j, ∀ c ∈ M j, b ≠ c → Disjoint ({b.1,b.2} : Finset I) {c.1,c.2})
  let low (j : J) : Finset Ω := if valid j then
    Finset.univ.filter (GlobalHit z0 cl j.1 (M j)) else Finset.univ
  let high (i : I) : Finset Ω := Finset.univ.filter (fun x => GlobalOcc z0 cl x i)
  have hO : Fintype.card Ω = O := by simp [Ω,GlobalRow,O]
  have hlow (j : J) : (Fintype.card Ω - (low j).card)^g ≤ (O-b)^g := by
    by_cases hj : valid j
    · have h := global_hit_card z0 cl j.1 (M j) hj.2.1 hj.2.2 (low j)
        (fun x hx => by
          unfold low
          rw [if_pos hj]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
      rw [hj.1] at h
      have h' : b ≤ (low j).card := by omega
      rw [hO]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left h' _) _
    · simpa [low,hj,hO] using Nat.pow_le_pow_left (Nat.zero_le (O-b)) g
  have hhigh (i : I) : (high i).card ≤ 2^Fintype.card K*q^(Fintype.card I-1) := by
    let s : Finset (I → Fin q) := Finset.univ.filter (fun f => ∀ j ∈ ({i} : Finset I), f j = z0)
    have hs : s.card = q^(Fintype.card I-1) := by
      simpa [s] using prescribed_event_card ({i} : Finset I) (fun _ => z0)
    have hsub : high i ⊆ (Finset.univ : Finset (K → Bool)) ×ˢ s := by
      rintro ⟨x,y⟩ h
      have hh := (Finset.mem_filter.mp h).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hh.2⟩⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product,Finset.card_univ,hs,Fintype.card_fun,Fintype.card_bool])
  obtain ⟨f,hL,hH⟩ := mixed_sampling low high g n D E ((O-b)^g)
      (2^Fintype.card K*q^(Fintype.card I-1)) hlow hhigh (by
        simpa [J,hO,pow_two] using hnum)
  refine ⟨f,?_,?_⟩
  · intro i
    simpa [high] using hH i
  · intro a s hs hp hd
    let e : Fin r ≃ s := (finCongr (by simpa using hs.symm)).trans (Fintype.equivFin s).symm 
    let j : J := (a,fun i => e i)
    have hm : M j = s := by
      ext x
      simp only [M,Finset.mem_image,Finset.mem_univ,true_and,j]
      constructor
      · rintro ⟨i,rfl⟩
        exact (e i).property
      · intro hx
        exact ⟨e.symm ⟨x,hx⟩,by simp⟩
    have hv : valid j := by
      change (M j).card = r ∧ _
      simpa only [valid,hm,j] using And.intro hs (And.intro hp hd)
    have hbad := hL j
    have hbad' : (Finset.univ.filter (fun i : Fin n =>
        ∀ l : Fin g, ¬ GlobalHit z0 cl a s (f (i,l)))).card < D := by
      simpa [low,hv,hm,j] using hbad
    let P (z : Fin n × Fin g) := GlobalHit z0 cl a s (f z)
    have hgood : (Finset.univ.filter (fun i : Fin n => ∃ l : Fin g, P (i,l))).card +
        (Finset.univ.filter (fun i : Fin n => ∀ l : Fin g, ¬ P (i,l))).card = n := by
      simpa only [not_exists,Finset.card_univ,Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i => ∃ l : Fin g, P (i,l)))
    have hsub : Finset.univ.filter (fun i : Fin n => ∃ l : Fin g, P (i,l)) ⊆
        (Finset.univ.filter (fun z : Fin n × Fin g => P z)).image Prod.fst := by
      intro i hi
      obtain ⟨l,hl⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨(i,l),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩
    have hb' : (Finset.univ.filter (fun i : Fin n => ∀ l : Fin g, ¬ P (i,l))).card < D := by
      simpa only [P] using hbad'
    have h := (show n-D ≤ (Finset.univ.filter (fun i : Fin n => ∃ l : Fin g, P (i,l))).card by omega).trans
      ((Finset.card_le_card hsub).trans Finset.card_image_le)
    simpa only [P] using h

end BoxPiercing

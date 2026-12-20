module

public import FiniteFamily
public import LocalCounting

@[expose] public section
namespace BoxPiercing

/-- Pad the symbols in a finite mask to a common finite length, without
requiring the encoded label to carry the other auxiliary symbols. -/
noncomputable def maskedLabel {I U Q : Type*} [Nonempty Q] (C : I → Finset U)
    (m : ℕ) (hm : ∀ i, (C i).card ≤ m) (i : I) (x : U → Q) : Fin m → Q := by
  classical
  let e : C i ↪ Fin m := (Fintype.equivFin (C i)).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hm i))
  exact fun j => if h : ∃ u : C i, e u = j then x (Classical.choose h : C i) else Classical.choice inferInstance

theorem maskedLabel_eq_iff {I U Q : Type*} [Nonempty Q] (C : I → Finset U)
    (m : ℕ) (hm : ∀ i, (C i).card ≤ m) (i : I) (x y : U → Q) :
    maskedLabel C m hm i x = maskedLabel C m hm i y ↔ ∀ u ∈ C i, x u = y u := by
  classical
  unfold maskedLabel
  dsimp only
  let e : C i ↪ Fin m := (Fintype.equivFin (C i)).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hm i))
  change (fun j => if h : ∃ u : C i, e u = j then x (Classical.choose h : C i)
      else Classical.choice inferInstance) =
    (fun j => if h : ∃ u : C i, e u = j then y (Classical.choose h : C i)
      else Classical.choice inferInstance) ↔ _
  constructor
  · intro h u hu
    have he := congrFun h (e ⟨u,hu⟩)
    have h₁ : ∃ v : C i, e v = e ⟨u,hu⟩ := ⟨⟨u,hu⟩,rfl⟩
    rw [dif_pos h₁,dif_pos h₁] at he
    have hh := e.injective (Classical.choose_spec h₁)
    simpa only [hh] using he
  · intro h
    funext j
    by_cases hj : ∃ u : C i, e u = j
    · rw [dif_pos hj,dif_pos hj]
      exact h _ (Classical.choose hj).property
    · rw [dif_neg hj,dif_neg hj]

/-- The local compatibility relation for a fixed primary label.
The tests in this slot see only the auxiliary string and its own sign. -/
def SlotCompatible {I A U H : Type*} (C : I → Set U)
    (T : I → I → I → Prop) (corner : TestCoordinate I A U H → Bool)
    (label : I → (U → H → Bool) → A) (i : I) (x : U → H → Bool) (b : Bool) : Prop :=
  ∀ mask, Hits C T i mask → Eligible x b mask → corner (i,label i x,mask) = b

theorem slot_compatible_witness {I A U H : Type*} (C : I → Set U)
    (T : I → I → I → Prop) (corner : TestCoordinate I A U H → Bool)
    (label : I → (U → H → Bool) → A)
    (i : I) (x y : U → H → Bool) (b : Bool)
    (hx : SlotCompatible C T corner label i x b)
    (hy : SlotCompatible C T corner label i y (!b))
    (he : label i x = label i y) :
    ∃ j k, T i j k ∧ ∀ u ∈ C j ∩ C k, x u = y u := by
  classical
  by_contra! h
  have hd : ∀ j k, T i j k → ∃ u ∈ C j ∩ C k, ∃ z, x u z ≠ y u z := by
    intro j k hj
    obtain ⟨u,hu,hne⟩ := h j k hj
    obtain ⟨z,hz⟩ : ∃ z, x u z ≠ y u z := by
      by_contra! hh
      exact hne (funext hh)
    exact ⟨u,hu,z,hz⟩
  let lab : I → Bool → A := fun i v => label i (if v then y else x)
  let X : Bool → U → H → Bool := fun v => if v then y else x
  let sign : I → Bool → Bool := fun _ v => if v then !b else b
  have hh : lab i false = lab i true ∧ sign i false ≠ sign i true ∧
      ∀ j k, T i j k → ∃ u ∈ C j ∩ C k, ∃ z, X false u z ≠ X true u z := by
    refine ⟨by simpa [lab],by cases b <;> decide,?_⟩
    simpa [X] using hd
  obtain ⟨a,mask,z,h₁,h₂⟩ := (encoded_conflict_at_iff C T lab X sign false true i).mpr hh
  unfold encodedWord at h₁ h₂
  split at h₁ <;> try contradiction
  rename_i h₁'
  split at h₂ <;> try contradiction
  rename_i h₂'
  have hEq₁ : b = z := by simpa [sign] using h₁
  have hEq₂ : !b = !z := by simpa [sign] using h₂
  have he₁ := hx mask h₁'.2.1 (by simpa [X,sign] using h₁'.2.2)
  have he₂ := hy mask h₂'.2.1 (by simpa [X,sign] using h₂'.2.2)
  rw [he] at he₁
  have hbad := he₁.symm.trans he₂
  cases b <;> contradiction

set_option maxHeartbeats 1000000 in
/-- Conditional finite construction. Once the mask certificate hypothesis and
the numerical inequality hold, the independent sampling argument gives an
actual family of boxes with both estimates. -/
theorem sampled_family
    {V K U H A : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype U] [DecidableEq U] [Fintype H] [Nonempty H]
    [Fintype A] [DecidableEq A]
    (p t B m D : ℕ) (hp : 0 < p) (ht : 0 < t) (hB : B ≤ Fintype.card U)
    (C : K × Fin t → Finset U) (hm : ∀ i, (C i).card ≤ m)
    (T : (K × Fin t) → (K × Fin t) → (K × Fin t) → Prop)
    (primary : (K × Fin t) → V → A)
    (orient : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → T i j k ∨ T j i k ∨ T k i j)
    (hsep : ∀ a b (J : Finset (K × Fin t)), p ≤ J.card →
      (∀ i ∈ J, primary i a = primary i b) → a = b)
    (hsepAll : ∀ a b, (∀ i, primary i a = primary i b) → a = b)
    (u₀ : U) (h₀ : ∀ i j k, T i j k → u₀ ∈ C j ∩ C k)
    (hregion : ∀ (f : K → Fin t) (j k : K → K × Fin t),
      (∀ a, T (a,f a) (j a) (k a)) →
      ∃ S : Finset K, ∃ W : Finset U, B ≤ W.card ∧
        (∀ a ∈ S, Disjoint W (C (a,f a))) ∧
        (∀ u ∈ W, ∃ a ∈ S, u ∈ C (j a) ∩ C (k a)))
    (hnum : let NQ := 2^Fintype.card H
      let NI := Fintype.card (K × Fin t)
      let NC := NI * (Fintype.card A * NQ^m) * (1+2*Fintype.card H)^Fintype.card U
      let NΩ := NQ^Fintype.card U * 2^NI
      let bound := NQ^Fintype.card U * (Fintype.card K * 2^(NI-t)) +
          2^NI * ((t*NI^2)^Fintype.card K * NQ^(Fintype.card U-B))
      2^NC * (Fintype.card V).choose D *
        (bound^D * NΩ^(Fintype.card V-D)) < NΩ^Fintype.card V) :
    let Y := TestCoordinate (K × Fin t) (A × (Fin m → H → Bool)) U H → ℝ
    ∃ F : Set (Set Y), F.Finite ∧
      (∀ B ∈ F, ∃ a b : Y, a ≤ b ∧ B = Set.Icc a b) ∧
      (∀ G : Set (Set Y), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ 2^(p-1)) ∧
      ∀ P : Finset Y, (∀ B ∈ F, ∃ x ∈ P, x ∈ B) → Fintype.card V ≤ P.card * D := by
  classical
  dsimp only at *
  let NQ := 2^Fintype.card H
  let NI := Fintype.card (K × Fin t)
  let NC := NI * (Fintype.card A * NQ^m) * (1+2*Fintype.card H)^Fintype.card U
  let NΩ := NQ^Fintype.card U * 2^NI
  let bound := NQ^Fintype.card U * (Fintype.card K * 2^(NI-t)) +
          2^NI * ((t*NI^2)^Fintype.card K * NQ^(Fintype.card U-B))
  let I := K × Fin t
  let Q := H → Bool
  let Ω := (U → Q) × (I → Bool)
  let L := A × (Fin m → Q)
  let Coord := TestCoordinate I L U H
  let lab (v : V) (i : I) (x : U → Q) : L := (primary i v, maskedLabel C m hm i x)
  let good (corner : Coord → Bool) (v : V) : Finset Ω :=
    Finset.univ.filter (fun z => ∀ i, SlotCompatible (fun i => ↑(C i)) T corner (lab v) i z.1 (z.2 i))
  have hgood (corner : Coord → Bool) (v : V) : (good corner v).card ≤ bound := by
    have hloc : ∀ i x y b, SlotCompatible (fun i => ↑(C i)) T corner (lab v) i x b →
        SlotCompatible (fun i => ↑(C i)) T corner (lab v) i y (!b) →
        (∀ u ∈ C i, x u = y u) → ∃ j k, T i j k ∧ ∀ u ∈ C j ∩ C k, x u = y u := by
      intro i x y b hx hy hxy
      have he : lab v i x = lab v i y := by
        exact congrArg (fun z => (primary i v,z)) ((maskedLabel_eq_iff C m hm i x y).mpr hxy)
      simpa using slot_compatible_witness _ T corner (lab v) i x y b hx hy he
    have hh := local_compatibility_count t B hB ht C T _ hloc hregion (good corner v)
      (fun z hz => (Finset.mem_filter.mp hz).2)
    simpa [bound,NQ,NI,Q] using hh
  have hNC : Fintype.card Coord = NC := by
    simp [Coord,NC,NI,NQ,L,Q,I,testCoordinate_card,Fintype.card_fun,Nat.mul_assoc,Nat.mul_comm,Nat.add_comm]
    ring
  have hNΩ : Fintype.card Ω = NΩ := by
    simp [Ω,Q,I,NΩ,NQ,NI,Fintype.card_fun]
  have hh : Fintype.card (Coord → Bool) * (Fintype.card V).choose D *
      (bound^D * (Fintype.card Ω)^(Fintype.card V-D)) < (Fintype.card Ω)^Fintype.card V := by
    rw [Fintype.card_fun,Fintype.card_bool,hNC,hNΩ]
    exact hnum
  obtain ⟨f,hf⟩ := simultaneous_depth good bound D hgood hh
  let lab' (i : I) (v : V) := lab v i (f v).1
  let X (v : V) := (f v).1
  let sign (i : I) (v : V) := (f v).2 i
  have hsep' (v w : V) (J : Finset I) (hJ : p ≤ J.card)
      (he : ∀ i ∈ J, lab' i v = lab' i w) : v = w :=
    hsep v w J hJ (fun i hi => congrArg Prod.fst (he i hi))
  have hC (i : I) (v w : V) (he : lab' i v = lab' i w) : ∀ u ∈ C i, X v u = X w u :=
    (maskedLabel_eq_iff C m hm i _ _).mp (congrArg Prod.snd he)
  have hinj : Function.Injective (encodedWord (fun i => (↑(C i) : Set U)) T lab' X sign) := by
    apply encodedWord_injective _ _ _ _ _ u₀ (Classical.choice inferInstance) (fun i j k h => by simpa using h₀ i j k h)
    intro v w he
    exact hsepAll v w (fun i => congrArg Prod.fst (he i))
  have hdepth (corner : Coord → Bool) :
      (Finset.univ.filter (fun v : V => ∀ c b,
        encodedWord (fun i => (↑(C i) : Set U)) T lab' X sign v c = some b →
          corner c = b)).card ≤ D := by
    have hsub : Finset.univ.filter (fun v : V => ∀ c b,
        encodedWord (fun i => (↑(C i) : Set U)) T lab' X sign v c = some b →
          corner c = b) ⊆ Finset.univ.filter (fun v => f v ∈ good corner v) := by
      intro v hv
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      intro i mask hhit helig
      apply (Finset.mem_filter.mp hv).2 (i,lab' i v,mask) (sign i v)
      simp [encodedWord,hhit,helig,lab',X,sign]
    exact (Finset.card_le_card hsub).trans (Nat.le_of_lt (hf corner))
  letI : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  exact encoded_family_bound _ T X lab' sign p hp orient hC hsep' hinj D (fun corner =>
    ⟨Finset.univ.filter (fun v : V => ∀ c b,
      encodedWord (fun i => (↑(C i) : Set U)) T lab' X sign v c = some b →
        corner c = b),fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,hdepth corner⟩)

end BoxPiercing

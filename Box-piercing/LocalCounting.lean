module

public import Counting
public import Witnesses

@[expose] public section
namespace BoxPiercing

/-- A sign is possible for a specified restriction when some extension of
that restriction is locally compatible. -/
def Possible {U Q : Type*} {C : Finset U}
    (Local : (U → Q) → Bool → Prop) (x : C → Q) (b : Bool) : Prop :=
  ∃ y : U → Q, Local y b ∧ ∀ u : C, y u = x u

noncomputable def representative {U Q : Type*} [Nonempty Q] {C : Finset U}
    (Local : (U → Q) → Bool → Prop) (x : C → Q) (b : Bool) : U → Q := by
  classical
  exact if h : Possible Local x b then Classical.choose h else fun _ => Classical.choice inferInstance

theorem representative_spec {U Q : Type*} [Nonempty Q] {C : Finset U}
    (Local : (U → Q) → Bool → Prop) (x : C → Q) (b : Bool)
    (h : Possible Local x b) :
    Local (representative Local x b) b ∧ ∀ u : C, representative Local x b u = x u := by
  classical
  unfold representative
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Product-fiber counting. -/
theorem card_fibers_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (P : A → B → Prop) [∀ a b, Decidable (P a b)] (m : ℕ)
    (h : ∀ a, (Finset.univ.filter (P a)).card ≤ m) :
    (Finset.univ.filter (fun x : A × B => P x.1 x.2)).card ≤ Fintype.card A*m := by
  classical
  let event (a : A) := (Finset.univ.filter (P a)).image (fun b => (a,b))
  have hsub : Finset.univ.filter (fun x : A × B => P x.1 x.2) ⊆ Finset.univ.biUnion event := by
    rintro ⟨a,b⟩ hab
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hab).2⟩,rfl⟩⟩
  exact (Finset.card_le_card hsub).trans (by
    simpa using (Finset.card_biUnion_le_card_mul (Finset.univ : Finset A) event m
      (fun a _ => Finset.card_image_le.trans (h a))))

set_option maxHeartbeats 500000 in
/-- The finite depth counting argument. Each type has t copies. Either
one entire type has determined signs, or there is a prediction certificate
consisting of one tested triple per type. The latter fixes B symbols of x
in terms of the other symbols and the signs. -/
theorem local_compatibility_count {U Q K : Type*} [Fintype U] [Fintype Q] [Nonempty Q]
    [Fintype K] [DecidableEq U] [DecidableEq Q] [DecidableEq K]
    (t B : ℕ) (hB : B ≤ Fintype.card U) (ht : 0 < t)
    (C : K × Fin t → Finset U)
    (T : (K × Fin t) → (K × Fin t) → (K × Fin t) → Prop)
    (Local : (K × Fin t) → (U → Q) → Bool → Prop)
    (hlocal : ∀ i x y b, Local i x b → Local i y (!b) →
      (∀ u ∈ C i, x u = y u) →
      ∃ j k, T i j k ∧ ∀ u ∈ C j ∩ C k, x u = y u)
    (hregion : ∀ (f : K → Fin t) (j k : K → K × Fin t),
      (∀ a, T (a,f a) (j a) (k a)) →
      ∃ S : Finset K, ∃ W : Finset U, B ≤ W.card ∧
        (∀ a ∈ S, Disjoint W (C (a,f a))) ∧
        (∀ u ∈ W, ∃ a ∈ S, u ∈ C (j a) ∩ C (k a)))
    (G : Finset ((U → Q) × (K × Fin t → Bool)))
    (hG : ∀ z ∈ G, ∀ i, Local i z.1 (z.2 i)) :
    G.card ≤
        Fintype.card Q ^ Fintype.card U *
          (Fintype.card K * 2^(Fintype.card (K × Fin t)-t)) +
        2^Fintype.card (K × Fin t) *
          ((t * Fintype.card (K × Fin t)^2)^Fintype.card K *
            Fintype.card Q^(Fintype.card U-B)) := by
  classical
  let I := K × Fin t
  let flex (i : I) (x : U → Q) :=
    Possible (Local i) (fun u : C i => x u) false ∧
    Possible (Local i) (fun u : C i => x u) true
  let good (x : U → Q) (s : I → Bool) := ∀ i, Local i x (s i)
  let frozen (x : U → Q) := ∃ a : K, ∀ c : Fin t, ¬ flex (a,c) x
  have hsplit :
      ∀ x s, good x s → frozen x ∨ ∀ a : K, ∃ c : Fin t, flex (a,c) x := by
    intro x s _
    by_cases h : frozen x
    · exact Or.inl h
    · right
      simpa only [frozen, not_exists, not_forall, not_not] using h
  -- Frozen assignments: for some a the t sign choices are forced.
  have hFrozen (x : U → Q) :
      (Finset.univ.filter (fun s : I → Bool => good x s ∧ frozen x)).card ≤
        Fintype.card K * 2^(Fintype.card I-t) := by
    let event (a : K) := Finset.univ.filter (fun s : I → Bool =>
      good x s ∧ ∀ c : Fin t, ¬ flex (a,c) x)
    have hsub : Finset.univ.filter (fun s => good x s ∧ frozen x) ⊆ Finset.univ.biUnion event := by
      intro s hs
      obtain ⟨hs₁,a,ha⟩ := (Finset.mem_filter.mp hs).2
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hs₁,ha⟩⟩
    have he (a : K) : (event a).card ≤ 2^(Fintype.card I-t) := by
      let D := (Finset.univ : Finset (Fin t)).image (fun c => (a,c))
      have hInj : Function.Injective (fun c : Fin t => (a,c)) := fun _ _ h => congrArg Prod.snd h
      have hc : D.card = t := by simp [D,Finset.card_image_of_injective _ hInj]
      have hinj : Function.Injective (fun s : {s : I → Bool //
          good x s ∧ ∀ c : Fin t, ¬ flex (a,c) x} =>
          fun i : (Finset.univ \ D : Finset I) => s.val i) := by
        intro s s' h
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ D
        · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hi
          by_contra hne
          have h₁ : Possible (Local (a,c)) (fun u : C (a,c) => x u) (s.val (a,c)) :=
            ⟨x,s.property.1 _,fun _ => rfl⟩
          have h₂ : Possible (Local (a,c)) (fun u : C (a,c) => x u) (s'.val (a,c)) :=
            ⟨x,s'.property.1 _,fun _ => rfl⟩
          apply s.property.2 c
          cases hs : s.val (a,c) <;> cases hs' : s'.val (a,c)
          · exact False.elim (hne (hs.trans hs'.symm))
          · exact ⟨hs ▸ h₁, hs' ▸ h₂⟩
          · exact ⟨hs' ▸ h₂, hs ▸ h₁⟩
          · exact False.elim (hne (hs.trans hs'.symm))
        · exact congrFun h ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
      have h := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fun,Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        hc,Finset.card_univ,Fintype.card_bool] at h
      have hEq : Fintype.card {s : I → Bool // good x s ∧ ∀ c : Fin t, ¬ flex (a,c) x} =
        (event a).card := Fintype.card_of_subtype _ (by simp [event])
      rwa [hEq] at h
    exact (Finset.card_le_card hsub).trans (by
      simpa using Finset.card_biUnion_le_card_mul (Finset.univ : Finset K)
        event (2^(Fintype.card I-t)) (fun a _ => he a))
  -- Flexible assignments: fix the signs, then count auxiliary strings.
  let Cert := K → Fin t × I × I
  let validCert (e : Cert) := ∀ a, T (a,(e a).1) (e a).2.1 (e a).2.2
  have hsel (e : Cert) (he : validCert e) :
      ∃ S : Finset K, ∃ W : Finset U, B ≤ W.card ∧
        (∀ a ∈ S, Disjoint W (C (a,(e a).1))) ∧
        (∀ u ∈ W, ∃ a ∈ S, u ∈ C (e a).2.1 ∩ C (e a).2.2) :=
    hregion (fun a => (e a).1) (fun a => (e a).2.1) (fun a => (e a).2.2) he
  let S (e : Cert) : Finset K := if h : validCert e then Classical.choose (hsel e h) else ∅
  let W (e : Cert) : Finset U := if h : validCert e then
    Classical.choose (Classical.choose_spec (hsel e h)) else Finset.univ
  have hSW (e : Cert) (he : validCert e) : B ≤ (W e).card ∧
        (∀ a ∈ S e, Disjoint (W e) (C (a,(e a).1))) ∧
        (∀ u ∈ W e, ∃ a ∈ S e, u ∈ C (e a).2.1 ∩ C (e a).2.2) := by
    simpa only [S,W,dif_pos he] using Classical.choose_spec (Classical.choose_spec (hsel e he))
  have hW (e : Cert) : B ≤ (W e).card := by
    by_cases he : validCert e
    · exact (hSW e he).1
    · simpa [W,he] using hB
  let valid (s : I → Bool) (e : Cert) (x : U → Q) :=
    validCert e ∧ ∀ a, ∀ u ∈ C (e a).2.1 ∩ C (e a).2.2,
      x u = representative (Local (a,(e a).1)) (fun v : C (a,(e a).1) => x v) (!(s (a,(e a).1))) u
  have hdet (s : I → Bool) (e : Cert) :
      Function.Injective (fun x : {x : U → Q // valid s e x} =>
        fun u : (Finset.univ \ W e : Finset U) => x.val u) := by
    intro x y h
    apply Subtype.ext
    funext u
    by_cases hu : u ∈ W e
    · obtain ⟨a,ha,hu'⟩ := (hSW e x.property.1).2.2 u hu
      have hp : (fun v : C (a,(e a).1) => x.val v) =
          (fun v : C (a,(e a).1) => y.val v) := by
        funext v
        exact congrFun h ⟨v.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hv => (Finset.disjoint_left.mp ((hSW e x.property.1).2.1 a ha)) hv v.property⟩⟩
      exact (x.property.2 a u hu').trans (by rw [hp]; exact (y.property.2 a u hu').symm)
    · exact congrFun h ⟨u,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩⟩
  have hcert (s : I → Bool) (x : U → Q) (hg : good x s)
      (hf : ∀ a : K, ∃ c : Fin t, flex (a,c) x) : ∃ e, valid s e x := by
    choose f hf using hf
    have H (a : K) :
        ∃ j k, T (a,f a) j k ∧ ∀ u ∈ C j ∩ C k,
          x u = representative (Local (a,f a)) (fun v : C (a,f a) => x v) (!(s (a,f a))) u := by
      have hposs : Possible (Local (a,f a)) (fun v : C (a,f a) => x v) (!(s (a,f a))) := by
        cases hs : s (a,f a)
        · exact (hf a).2
        · exact (hf a).1
      have hr := representative_spec _ _ _ hposs
      exact hlocal _ _ _ _ (hg _) hr.1 (fun u hu => (hr.2 ⟨u,hu⟩).symm)
    choose j k hT hpred using H
    exact ⟨fun a => (f a,j a,k a),hT,hpred⟩
  have hFlex (s : I → Bool) :
      (Finset.univ.filter (fun x : U → Q => good x s ∧ ¬ frozen x)).card ≤
      Fintype.card Cert * Fintype.card Q^(Fintype.card U-B) := by
    apply certificate_union_bound (valid s) W B hW (hdet s)
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    exact hcert s x hh.1 ((hsplit x s hh.1).resolve_left hh.2)
  -- Combine the two cardinal bounds, swapping the order of the factors.
  let F := Finset.univ.filter (fun z : (U → Q) × (I → Bool) => good z.1 z.2 ∧ frozen z.1)
  let E := Finset.univ.filter (fun z : (I → Bool) × (U → Q) => good z.2 z.1 ∧ ¬ frozen z.2)
  have hF := card_fibers_le (fun x s => good x s ∧ frozen x) _ hFrozen
  have hE := card_fibers_le (fun s x => good x s ∧ ¬ frozen x) _ hFlex
  have hsub : Finset.univ.filter (fun z : (U → Q) × (I → Bool) => good z.1 z.2) ⊆
      F ∪ E.image Prod.swap := by
    rintro ⟨x,s⟩ hxs
    have hs := (Finset.mem_filter.mp hxs).2
    by_cases hx : frozen x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s,x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hx⟩,rfl⟩)
  have htot : (Finset.univ.filter (fun z : (U → Q) × (I → Bool) => good z.1 z.2)).card ≤
      Fintype.card (U → Q) * (Fintype.card K * 2^(Fintype.card I-t)) +
        Fintype.card (I → Bool) * (Fintype.card Cert * Fintype.card Q^(Fintype.card U-B)) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hF (Finset.card_image_le.trans hE)))
  have hCert : Fintype.card Cert = (t * Fintype.card I^2)^Fintype.card K := by
    change Fintype.card (K → Fin t × I × I) = _
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,pow_two]
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,hCert] at htot
  have hGsub : G ⊆ Finset.univ.filter (fun z : (U → Q) × (I → Bool) => good z.1 z.2) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG z hz⟩
  exact (Finset.card_le_card hGsub).trans htot

end BoxPiercing

module

public import MultiMap

@[expose] public section

/-! New states from a compatible family of new exterior maps on all
unprocessed faces, possibly with a temporary axis. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Differential conditions on a family of new exterior maps. -/
structure SkeletonState.DiffOK (st : SkeletonState X N) (axis : Option (Finset (PL.𝔼 X.m)))
    (V : X.K.faces → PL.𝔼 n → PL.𝔼 N) (η : ℝ) : Prop where
  smooth : ∀ σ : X.K.faces, σ.val ∉ st.S →
    ContDiffOn ℝ 2 (V σ) (regularExterior X axis σ (st.extDom σ))
  imm : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x ∈ immExterior X axis σ (st.extDom σ),
    Function.Injective (fderiv ℝ (V σ) x)
  contact : ∀ σ : X.K.faces, σ.val ∉ st.S →
    ∀ y ∈ st.adm σ (V σ), y ∈ regularExterior X axis σ (st.extDom σ) →
    ∀ I : Finset (Fin st.numMarks), I.Nonempty →
    (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (V σ) (st.marks i) y = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
      LinearMap.range L.toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
      (∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (st.marks i).p-y → W u = (st.marks i).q-V σ y) →
      DiffContactCond η (fderiv ℝ (V σ) y) L W
  fan_inj : ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
    ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
    X.chart σ x ∈ st.adm σ (V σ) → X.chart θ x ∈ st.adm θ (V θ) →
    X.chart σ x ∈ regularExterior X axis σ (st.extDom σ) →
    X.chart θ x ∈ regularExterior X axis θ (st.extDom θ) →
    ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      fderiv ℝ (V σ) (X.chart σ x) ((X.chart σ).linear u) =
        fderiv ℝ (V θ) (X.chart θ x) ((X.chart θ).linear v) → u = v
  fan_bound : ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
    ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
    X.chart σ x ∈ st.adm σ (V σ) → X.chart θ x ∈ st.adm θ (V θ) →
    X.chart σ x ∈ regularExterior X axis σ (st.extDom σ) →
    X.chart θ x ∈ regularExterior X axis θ (st.extDom θ) →
    ∀ (I : Finset (Fin st.numMarks)), I.Nonempty →
    (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ (st.marks i).p ∈ simplex θ.val ∧
      contactDefect X σ (V σ) (st.marks i) (X.chart σ x) = 0 ∧
      contactDefect X θ (V θ) (st.marks i) (X.chart θ x) = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m),
      LinearMap.range L = Submodule.span ℝ {v | ∃ i ∈ I, v = (st.marks i).p - x} →
      (∀ z, ‖(X.chart σ).linear (L z)‖ = ‖z‖) →
      (∀ z, ‖(X.chart θ).linear (L z)‖ = ‖z‖) →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      (∀ z, inner ℝ ((X.chart σ).linear (L z)) ((X.chart σ).linear u) = 0) →
      (∀ z, inner ℝ ((X.chart θ).linear (L z)) ((X.chart θ).linear v) = 0) →
      let D := fun z : PL.𝔼 r => fderiv ℝ (V σ) (X.chart σ x) ((X.chart σ).linear (L z))
      let w := fderiv ℝ (V σ) (X.chart σ x) ((X.chart σ).linear u) -
        fderiv ℝ (V θ) (X.chart θ x) ((X.chart θ).linear v)
      ∀ z s, |inner ℝ (D z) w| ≤ Real.sqrt (‖z‖ ^ 2 - ‖D z‖ ^ 2) * (η * ‖w - D s‖)

namespace SkeletonState.LateFamily
variable {st : SkeletonState X N} {V : X.K.faces → PL.𝔼 n → PL.𝔼 N}

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Commit a late family of new exterior maps. -/
theorem commit (H : st.LateFamily V) (axis : Option (Finset (PL.𝔼 X.m))) (η : ℝ) (hη : 0 < η)
    (D : st.DiffOK axis V η) (P : C(X,PL.𝔼 N))
    (hPs : ∀ σ : X.K.faces, ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
      dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val))
    (hPold : ∀ x : X, (∃ ω ∈ st.S, x.val ∈ simplex ω) → P x = st.P x)
    (hPrep : ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x : X, x.val ∈ simplex σ.val →
      ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (V σ), J.point = X.chart σ x.val ∧
          J.y ∈ st.extDom σ ∧ J.image = P x ∧
          (0 < J.weight none ∧ J.y ∈ st.adm σ (V σ) ∧ (∀ ω ∈ st.S, x.val ∉ simplex ω) ∨
            J.weight none = 0 ∧ ∃ ω ∈ st.S, x.val ∈ simplex ω))
    (hloc : IsLocallyInjective P) :
    ∃ st' : SkeletonState X N axis, st'.S = st.S ∧ st'.P = P ∧
      st'.maxActiveMarks = st.maxActiveMarks ∧ st'.η₀ = η ∧ st'.extDom = st.extDom ∧
      st'.extMap = V ∧ (∀ σ : X.K.faces, σ.val ∉ st.S → st'.extAdm σ = st.adm σ (V σ)) ∧
      ∀ p q, (∃ i, (st'.marks i).p = p ∧ (st'.marks i).q = q) ↔
        ∃ i, (st.marks i).p = p ∧ (st.marks i).q = q := by
  let A : X.K.faces → Set (PL.𝔼 n) := fun σ => if σ.val ∈ st.S then ∅ else st.adm σ (V σ)
  have hA (σ : X.K.faces) (h : σ.val ∉ st.S) : A σ = st.adm σ (V σ) := if_neg h
  have hA' (σ : X.K.faces) (h : σ.val ∈ st.S) : A σ = ∅ := if_pos h
  have hact (σ : X.K.faces) (hσ : σ.val ∉ st.S) (y) (hy : y ∈ st.adm σ (V σ)) :
      ∃ z ∈ st.extAdm σ,
      (Finset.univ.filter fun i : Fin st.numMarks =>
        (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (V σ) (st.marks i) y = 0) ⊆
      (Finset.univ.filter fun i : Fin st.numMarks =>
        (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) z = 0) := by
    obtain ⟨z,hz,h⟩ := H.active σ hσ y hy
    refine ⟨z,hz,fun i hi => ?_⟩
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _,hi.2.1,h i hi.2.1 hi.2.2⟩
  let st' : SkeletonState X N axis :=
    { S := st.S
      S_sub := st.S_sub
      S_down := st.S_down
      P := P
      P_short := hPs
      S_hyperplanes := st.S_hyperplanes
      S_isom := fun θ hθ s => by
        intro C hC
        obtain ⟨B,hB,hBeq⟩ := st.S_isom θ hθ s hC
        exact ⟨B,hB,fun x hx => (hPold x ⟨θ.val,hθ,hx.1⟩).trans (hBeq x hx)⟩
      numMarks := st.numMarks
      marks := st.marks
      marks_in_S := st.marks_in_S
      marks_eq_P := fun i => by
        rw [hPold _ (st.marks_in_S i)]
        exact st.marks_eq_P i
      maxActiveMarks := st.maxActiveMarks
      extDom := st.extDom
      extMap := V
      extAdm := A
      extDom_open := st.extDom_open
      extAdm_compact := fun θ hθ => by rw [hA θ hθ]; exact H.compact θ hθ
      extAdm_sub := fun θ hθ => by rw [hA θ hθ]; exact fun y hy => hy.1
      extMap_smooth := D.smooth
      extMap_strict_short := H.short
      extMap_imm := D.imm
      extMap_compat := H.compat
      P_eq_extMap := fun σ hσ x hx hy => by
        rw [hA σ hσ] at hy
        have hadm : ∀ i : st.faceMarks σ, ‖V σ (X.chart σ x.val)-(st.marks i.val).q‖ ≤
            ‖X.chart σ x.val-X.chart σ (st.marks i.val).p‖ := fun i =>
          contactDefect_nonpos_iff.mp (hy.2.2 i.val (st.faceMarks_mem σ i))
        have h1 : st.RepAt V (V σ (X.chart σ x.val)) x :=
          ⟨σ,hσ,hx,MarkedJoin.single _ _ (V σ) (X.chart σ x.val) hadm,hy,one_pos,
            MarkedJoin.single_point _ _,MarkedJoin.single_image _ _⟩
        obtain ⟨J,hJx,_,hJi,h | h⟩ := hPrep σ hσ x hx
        · exact H.rep_unique ⟨σ,hσ,hx,J,h.2.1,h.1,hJx,hJi⟩ h1
        · obtain ⟨ω,hω,hxω⟩ := h.2
          exact (H.avoid σ hσ x.val hx hy ω hω hxω).elim
      extAdm_eq := fun σ hσ => by rw [hA σ hσ]; rfl
      extAdm_disjoint_S := fun σ hσ x hx hy => by
        rw [hA σ hσ] at hy; exact H.avoid σ hσ x hx hy
      activeMarks_card_le := fun σ hσ y hy => by
        rw [hA σ hσ] at hy
        obtain ⟨z,hz,hsub⟩ := hact σ hσ y hy
        exact (Finset.card_le_card hsub).trans (st.activeMarks_card_le _ hσ z hz)
      adm_face_trace := fun σ ρ hσ hsub x hx => by
        rw [hA σ hσ]
        by_cases hρ : ρ.val ∈ st.S
        · rw [hA' ρ hρ]
          exact ⟨fun hy => (H.avoid σ hσ x (simplex_mono hsub hx) hy _ hρ hx).elim,fun h => h.elim⟩
        · rw [hA ρ hρ]; exact H.trace σ ρ hσ hρ hsub x hx
      active_in_min_face := fun σ ρ hσ hsub x hx hy i hi hni => by
        rw [hA σ hσ] at hy
        by_cases hρ : ρ.val ∈ st.S
        · exact (H.avoid σ hσ x (simplex_mono hsub hx) hy _ hρ hx).elim
        · exact H.strict σ ρ hσ hρ hsub x hx hy i hi hni
      active_in_processed_face := fun σ hσ y hy => by
        rw [hA σ hσ] at hy
        obtain ⟨z,hz,hsub⟩ := hact σ hσ y hy
        intro act hne
        obtain ⟨ω,hω,hωσ,h1,h2⟩ := st.active_in_processed_face _ hσ z hz (hne.mono hsub)
        exact ⟨ω,hω,hωσ,fun i hi => h1 i (hsub hi),fun i hi j hj => h2 i (hsub hi) j (hsub hj)⟩
      barycenter_strict_adm := fun σ hσ => by
        rw [hA σ hσ]
        have hbdom := (st.barycenter_strict_adm σ hσ).1
        refine ⟨hbdom,H.bary σ hσ,?_⟩
        intro y hy ρ w hρ hw hwa ht hwp he
        obtain ⟨z,hz,hsub⟩ := hact σ hσ y hy
        obtain ⟨c,hc0,hc1,hcs⟩ := H.short σ hσ
        have hwz (i) (hi : i ∉ st.faceMarks σ) : w i = 0 := by
          by_contra hn
          exact hi (mem_faceMarks (hwa i (lt_of_le_of_ne (hw i) (Ne.symm hn))).1)
        have hsum (G' : Type) [AddCommMonoid G'] [Module ℝ G'] (g : Fin st.numMarks → G') :
            ∑ i, w i • g i = ∑ i : st.faceMarks σ, w i.val • g i.val :=
          sum_extend_weights (st.faceMarks σ) w (fun i => w i.val) (fun _ => rfl) hwz g
        have hsum1 : ∑ i, w i = ∑ i : st.faceMarks σ,w i.val := by
          simpa using hsum ℝ (fun _ => (1:ℝ))
        let J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
            (fun i : st.faceMarks σ => (st.marks i.val).q) (V σ) :=
          { y := y
            weight := fun i => i.elim ρ (fun i => w i.val)
            nonneg := fun i => by cases i with
              | none => exact hρ.le
              | some i => exact hw _
            total := by rw [Fintype.sum_option]; change ρ+∑ i : st.faceMarks σ,w i.val = 1; rw [← hsum1]; exact ht
            admissible := fun i => contactDefect_nonpos_iff.mp (hy.2.2 i.val (st.faceMarks_mem σ i))
            contact := fun i hi => contactDefect_zero_iff.mp (hwa i.val hi).2
            rigid := fun i j hi hj => by
              have hi' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa i.val hi⟩)
              have hj' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa j.val hj⟩)
              obtain ⟨ω,_,_,_,h2⟩ := st.active_in_processed_face _ hσ z hz ⟨_,hi'⟩
              have := h2 _ hi' _ hj'
              rw [dist_eq_norm,dist_eq_norm] at this
              exact this.symm }
        let K : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
            (fun i : st.faceMarks σ => (st.marks i.val).q) (V σ) :=
          MarkedJoin.single _ _ _ (X.chart σ (faceBarycenter σ.val))
            fun i => (contactDefect_neg_iff.mp (H.bary σ hσ i.val (st.faceMarks_mem σ i))).le
        have hJK : J.point = K.point := by
          have h2 : J.point = ρ • y+∑ i, w i • X.chart σ (st.marks i).p := by
            rw [hsum]
            simp [J,MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]
          rw [h2,MarkedJoin.single_point]; exact he.symm
        have hyb : y = X.chart σ (faceBarycenter σ.val) :=
          J.exterior_unique K (st.face_marks_short σ) c hc0 hc1
          (by have h := hcs y hy.1 _ hbdom; rw [dist_eq_norm,dist_eq_norm] at h; exact h) hρ one_pos hJK
        obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwp.ne'
        have h3 := hwa i (lt_of_le_of_ne (hw i) (Ne.symm hi))
        have h4 := H.bary σ hσ i h3.1
        rw [← hyb,h3.2] at h4
        exact lt_irrefl _ h4
      P_join_repr := fun σ hσ x hx hn => by
        rw [hA σ hσ]
        obtain ⟨J,hJp,_,hJi,h | h⟩ := hPrep σ hσ x hx
        · obtain ⟨hJw,hJy,_⟩ := h
          let w : Fin st.numMarks → ℝ := fun i =>
            if h : i ∈ st.faceMarks σ then J.weight (some ⟨i,h⟩) else 0
          have hwf (i : st.faceMarks σ) : w i.val = J.weight (some i) := dif_pos i.property
          have hwz (i) (hi : i ∉ st.faceMarks σ) : w i = 0 := dif_neg hi
          have hsum (G' : Type) [AddCommMonoid G'] [Module ℝ G'] (g : Fin st.numMarks → G') :
              ∑ i, w i • g i = ∑ i : st.faceMarks σ, J.weight (some i) • g i.val :=
            sum_extend_weights (st.faceMarks σ) w (fun i => J.weight (some i)) hwf hwz g
          have hsum1 : ∑ i, w i = ∑ i : st.faceMarks σ,J.weight (some i) := by
            simpa using hsum ℝ (fun _ => (1:ℝ))
          refine ⟨J.y,J.weight none,w,hJy,hJw,fun i => ?_,fun i hi => ?_,?_,?_,?_⟩
          · by_cases hi : i ∈ st.faceMarks σ
            · rw [show w i = _ from hwf ⟨i,hi⟩]; exact J.nonneg _
            · rw [hwz i hi]
          · have hm : i ∈ st.faceMarks σ := by
              by_contra hh; rw [hwz i hh] at hi; exact lt_irrefl _ hi
            rw [show w i = _ from hwf ⟨i,hm⟩] at hi
            exact ⟨st.faceMarks_mem σ ⟨i,hm⟩,contactDefect_zero_iff.mpr (J.contact ⟨i,hm⟩ hi)⟩
          · have := J.total
            rw [Fintype.sum_option] at this
            rw [hsum1]; exact this
          · rw [hsum,← hJp]
            simp [MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]
          · rw [hsum,← hJi]
            simp [MarkedJoin.image,MarkedJoin.target,barycenter,Fintype.sum_option]
        · obtain ⟨ω,hω,hxω⟩ := h.2
          exact (hn ω hω hxω).elim
      η₀ := η
      η₀_pos := hη
      diff_contact_cond := fun σ hσ y hy => by rw [hA σ hσ] at hy; exact D.contact σ hσ y hy
      diff_fan_injective := fun σ θ hσ hθ x hx hx' hy hy' => by
        rw [hA σ hσ] at hy; rw [hA θ hθ] at hy'
        exact D.fan_inj σ θ hσ hθ x hx hx' hy hy'
      diff_fan_bound := fun σ θ hσ hθ x hx hx' hy hy' => by
        rw [hA σ hσ] at hy; rw [hA θ hθ] at hy'
        exact D.fan_bound σ θ hσ hθ x hx hx' hy hy'
      P_locInj := hloc }
  exact ⟨st',rfl,rfl,rfl,rfl,rfl,rfl,hA,fun _ _ => Iff.rfl⟩

end SkeletonState.LateFamily

/-- `st'` is `st` with new exterior maps on all unprocessed faces. -/
structure SkeletonState.MultiReplaced (st : SkeletonState X N) {axis : Option (Finset (PL.𝔼 X.m))}
    (st' : SkeletonState X N axis) (V : X.K.faces → PL.𝔼 n → PL.𝔼 N) (η tol : ℝ) : Prop where
  same_S : st'.S = st.S
  same_max : st'.maxActiveMarks = st.maxActiveMarks
  eta : st'.η₀ = η
  dom : st'.extDom = st.extDom
  map : st'.extMap = V
  adm : ∀ σ : X.K.faces, σ.val ∉ st.S → st'.extAdm σ = st.adm σ (V σ)
  marks : ∀ p q, (∃ i, (st'.marks i).p = p ∧ (st'.marks i).q = q) ↔
    ∃ i, (st.marks i).p = p ∧ (st.marks i).q = q
  close : ‖st'.P-st.P‖ < tol
  emb : IsEmbedding st.P → IsEmbedding st'.P

set_option maxHeartbeats 1000000 in
/-- All late members of a sequence with a secant model and the differential
conditions give new states. -/
theorem SkeletonState.MultiSeq.commit {st : SkeletonState X N}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N} {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G)
    (hn : 0 < n) (hle : n ≤ N) {η' : ℝ} (hM : st.SecantModel V η') (hη' : η' ≤ 1/4)
    (hη₀ : st.η₀ ≤ 1/4) (axis : Option (Finset (PL.𝔼 X.m))) (η : ℝ) (hη : 0 < η)
    (hD : ∀ᶠ m in atTop, st.DiffOK axis (V m) η) (tol : ℝ) (htol : 0 < tol) :
    ∀ᶠ m in atTop, ∃ st' : SkeletonState X N axis, st.MultiReplaced st' (V m) η tol := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  have hlate := A.late hn hle
  -- a map for every index
  have hex (m : ℕ) : ∃ P : C(X,PL.𝔼 N), st.LateFamily (V m) →
      (∀ σ : X.K.faces, ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
        dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val)) ∧
      (∀ x : X, (∃ ω ∈ st.S, x.val ∈ simplex ω) → P x = st.P x) ∧
      (∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x : X, x.val ∈ simplex σ.val →
        ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
          (fun i : st.faceMarks σ => (st.marks i.val).q) (V m σ), J.point = X.chart σ x.val ∧
            J.y ∈ st.extDom σ ∧ J.image = P x ∧
            (0 < J.weight none ∧ J.y ∈ st.adm σ (V m σ) ∧ (∀ ω ∈ st.S, x.val ∉ simplex ω) ∨
              J.weight none = 0 ∧ ∃ ω ∈ st.S, x.val ∈ simplex ω)) := by
    by_cases h : st.LateFamily (V m)
    · obtain ⟨P,hP⟩ := h.exists_map
      exact ⟨P,fun _ => hP⟩
    · exact ⟨st.P,fun h' => (h h').elim⟩
  choose P hP using hex
  have hrep : ∀ᶠ m in atTop, ∀ x, st.RepAt (V m) (P m x) x ∨
      (P m x = st.P x ∧ ∃ ω : X.K.faces, ω.val ∈ st.S ∧ x.val ∈ simplex ω.val) := by
    filter_upwards [hlate] with m hm x
    obtain ⟨_,h2,h3⟩ := hP m hm
    by_cases hω : ∃ ω ∈ st.S, x.val ∈ simplex ω
    · refine Or.inr ⟨h2 x hω,?_⟩
      obtain ⟨ω,hω',hxω⟩ := hω
      exact ⟨⟨ω,st.S_sub ω hω'⟩,hω',hxω⟩
    · obtain ⟨σ,hσ,hx⟩ := mem_iUnion₂.mp x.property
      have hσS : σ ∉ st.S := fun h => hω ⟨σ,h,hx⟩
      obtain ⟨J,hJx,_,hJi,h | h⟩ := h3 ⟨σ,hσ⟩ hσS x hx
      · exact Or.inl ⟨⟨σ,hσ⟩,hσS,hx,J,h.2.1,h.1,hJx,hJi⟩
      · exact (hω h.2).elim
  obtain ⟨r,hr,M,hM'⟩ := uniform_separation_of_no_limit_collision (fun m => (P m : X → PL.𝔼 N))
    (fun k hk a b z ha hb hcol => A.noncollision hM hη' hη₀ (fun m => P m) hrep k hk a b z ha hb hcol)
  let O (x : X) : Set X := ball x (r/2)
  have hO (x) : IsOpen (O x) := isOpen_ball
  have hOc : (univ : Set X) ⊆ ⋃ i, O i := fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos hr)⟩
  have hOi (m) (hm : M ≤ m) (i : X) : (O i).InjOn (P m) := by
    intro x hx y hy he
    refine hM' m hm x y ?_ he
    have h1 : dist x i < r/2 := hx
    have h2 : dist y i < r/2 := hy
    have := dist_triangle x i y
    rw [dist_comm i y] at this
    linarith
  obtain ⟨ε₁,hε₁,hemb⟩ : ∃ ε₁ > 0, ∀ m, M ≤ m → (∀ x, dist (P m x) (st.P x) < ε₁) →
      IsEmbedding st.P → IsEmbedding (P m) := by
    by_cases he : IsEmbedding st.P
    · obtain ⟨ε₁,hε₁,hE⟩ := embedding_of_close_cover O hO hOc st.P st.P.continuous he.injective
      exact ⟨ε₁,hε₁,fun m hm hd _ => hE (P m) (P m).continuous hd (hOi m hm)⟩
    · exact ⟨1,one_pos,fun _ _ _ h => (he h).elim⟩
  -- uniform closeness
  let ε₂ := min ε₁ (tol/2)
  have hε₂ : 0 < ε₂ := lt_min hε₁ (half_pos htol)
  have hclose : ∀ᶠ m in atTop, ∀ x, dist (P m x) (st.P x) < ε₂ := by
    have h1 : ∀ᶠ m in atTop, ∀ σ : X.K.faces, σ.val ∉ st.S → ∀ x : X, x.val ∈ simplex σ.val →
        dist (P m x) (st.P x) < ε₂ := by
      apply eventually_all.mpr
      intro σ
      by_cases hσ : σ.val ∈ st.S
      · exact Eventually.of_forall fun _ h => (h hσ).elim
      · obtain ⟨c,hc0,hc1,hs⟩ := st.extMap_strict_short σ hσ
        obtain ⟨ε,hε,hconv⟩ := (A.face σ hσ).conv
        have hlim : Tendsto (fun m => ε m/Real.sqrt (1-c^2)) atTop (𝓝 0) := by
          simpa using hε.div_const (Real.sqrt (1-c^2))
        filter_upwards [hlate,hlim.eventually_lt_const hε₂] with m hm hlt _ x hx
        obtain ⟨J,hJx,hJd,hJi,_⟩ := (hP m hm).2.2 σ hσ x hx
        obtain ⟨K,hK,hKx,hKP⟩ := st.old_join_repr_closed σ hσ x hx
        have h2 := markedJoin_uniform_comparison J K (hJx.trans hKx.symm) (st.face_marks_short σ)
          c (ε m) hc0 hc1 ((norm_nonneg _).trans (hconv m 0))
          (by simpa [dist_eq_norm] using hs _ hJd _ (st.extAdm_sub σ hσ hK)) (hconv m _)
        rw [hKP,hJi,← dist_eq_norm] at h2
        exact h2.trans_lt hlt
    filter_upwards [hlate,h1] with m hm h1 x
    by_cases hω : ∃ ω ∈ st.S, x.val ∈ simplex ω
    · rw [(hP m hm).2.1 x hω,dist_self]; exact hε₂
    · obtain ⟨σ,hσ,hx⟩ := mem_iUnion₂.mp x.property
      exact h1 ⟨σ,hσ⟩ (fun h => hω ⟨σ,h,hx⟩) x hx
  filter_upwards [hlate,hD,hclose,eventually_ge_atTop M] with m hm hDm hcl hMm
  obtain ⟨h1,h2,h3⟩ := hP m hm
  obtain ⟨st',e1,e2,e3,e4,e5,e6,e7,e8⟩ := hm.commit axis η hη hDm (P m) h1 h2 h3
    (local_injection_of_cover O hO hOc (P m) (hOi m hMm))
  refine ⟨st',⟨e1,e3,e4,e5,e6,e7,e8,?_,?_⟩⟩
  · rw [e2]
    have hh : ‖P m-st.P‖ ≤ tol/2 := (ContinuousMap.norm_le _ (by positivity)).mpr fun x => by
      rw [ContinuousMap.sub_apply,← dist_eq_norm]
      exact (hcl x).le.trans (min_le_right _ _)
    linarith
  · rw [e2]
    exact hemb m hMm fun x => (hcl x).trans_le (min_le_left _ _)

end PL

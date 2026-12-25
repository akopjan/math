module

public import ExteriorSequence

@[expose] public section

/-! A convergent sequence of smooth exterior maps gives new states, once
joins over one common limiting exterior point do not collide and the
differential conditions hold with the new tolerance. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Condition (27) for a prospective exterior map. -/
def SkeletonState.ContactOK (st : SkeletonState X N) (σ : X.K.faces)
    (V : PL.𝔼 n → PL.𝔼 N) (η : ℝ) : Prop :=
  ∀ y ∈ st.adm σ V, ∀ I : Finset (Fin st.numMarks), I.Nonempty →
    (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ V (st.marks i) y = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
      LinearMap.range L.toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
      (∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (st.marks i).p-y → W u = (st.marks i).q-V y) →
      DiffContactCond η (fderiv ℝ V y) L W

/-- Condition (28) for a prospective exterior map of a maximal face. -/
def SkeletonState.FanOK (st : SkeletonState X N) (σ : X.K.faces)
    (V : PL.𝔼 n → PL.𝔼 N) (η : ℝ) : Prop :=
  ∀ y ∈ st.adm σ V, ∀ I : Finset (Fin st.numMarks), I.Nonempty →
    (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ V (st.marks i) y = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n),
      LinearMap.range L.toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
      ∀ h ∈ X.faceDir σ, (∀ z, ⟪L z,h⟫ = 0) → ∀ z s,
        |⟪fderiv ℝ V y (L z),fderiv ℝ V y h⟫| ≤
          Real.sqrt (‖z‖^2-‖fderiv ℝ V y (L z)‖^2)*(η*‖fderiv ℝ V y h-fderiv ℝ V y (L s)‖)

/-- `st'` is `st` with a new exterior map on one face. -/
structure SkeletonState.Replaced (st st' : SkeletonState X N) (σ : X.K.faces)
    (V : PL.𝔼 n → PL.𝔼 N) (η tol : ℝ) : Prop where
  same_S : st'.S = st.S
  same_max : st'.maxActiveMarks = st.maxActiveMarks
  eta : st'.η₀ = η
  dom : st'.extDom σ = st.extDom σ
  map : st'.extMap σ = V
  adm : st'.extAdm σ = st.adm σ V
  marks : ∀ p q, (∃ i, (st'.marks i).p = p ∧ (st'.marks i).q = q) ↔
    ∃ i, (st.marks i).p = p ∧ (st.marks i).q = q
  close : ‖st'.P-st.P‖ < tol
  emb : IsEmbedding st.P → IsEmbedding st'.P

/-- No two joins of the new maps over one limiting exterior point collide. -/
def SkeletonState.NoCollision (st : SkeletonState X N) (σ : X.K.faces)
    (V : ℕ → PL.𝔼 n → PL.𝔼 N) : Prop :=
  ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ y₀ ∈ st.extAdm σ,
    ∀ (J L : ∀ j, MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (V (k j))),
    (∀ j, (J j).y ∈ st.extDom σ) → (∀ j, (L j).y ∈ st.extDom σ) →
    (∀ j, (J j).y ∈ affineSpan ℝ (X.chart σ '' simplex σ.val)) →
    (∀ j, (L j).y ∈ affineSpan ℝ (X.chart σ '' simplex σ.val)) →
    (∀ j, (J j).point ≠ (L j).point) → (∀ j, (J j).image = (L j).image) →
    Tendsto (fun j => (J j).y) atTop (𝓝 y₀) → Tendsto (fun j => (L j).y) atTop (𝓝 y₀) →
    (∀ j, 0 < (J j).weight none) → False

namespace SkeletonState.ExteriorSequence
variable {st : SkeletonState X N} {σ : X.K.faces} {V : ℕ → PL.𝔼 n → PL.𝔼 N} {G : Set (PL.𝔼 n)}

set_option maxHeartbeats 1000000 in
theorem commit_aux (A : st.ExteriorSequence σ V G) (hn : 0 < n) (hle : n ≤ N)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val)
    (hsame : st.NoCollision σ V) (η : ℝ) (hη : st.η₀ ≤ η)
    (hcontact : ∀ᶠ m in atTop, st.ContactOK σ (V m) η)
    (hfan : ∀ᶠ m in atTop, st.FanOK σ (V m) η)
    (tol : ℝ) (htol : 0 < tol)
    (f : MaximalExteriorFamily σ st) (δ : ℝ)
    (hδ : ∀ (U W : PL.𝔼 n → PL.𝔼 N), LipschitzWith 1 U →
      (∀ y ∈ f.D, ‖U y-st.extMap σ y‖ < f.κ) → (∀ y ∈ f.D, ‖U y-st.extMap σ y‖ < δ) →
      (∀ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) U,
        J.y ∈ f.D → J.point ∈ X.chart σ '' simplex σ.val → W J.point = J.image) →
      ∀ x : X, (∃ J, f.NewAt U W x J) ∨
        (faceReplacement st.P σ W x = st.P x ∧
          ((∃ ω : X.K.faces, ω.val ∈ st.S ∧ x.val ∈ simplex ω.val) ∨
            ∃ θ : X.K.faces, θ ≠ σ ∧ θ.val ∉ st.S ∧ x.val ∈ simplex θ.val ∧
              ∀ ω ∈ st.S, x.val ∉ simplex ω)))
    (hsm : ∀ m y, ‖V m y-st.extMap σ y‖ < f.κ ∧ ‖V m y-st.extMap σ y‖ < δ) :
    ∀ᶠ m in atTop, ∃ st' : SkeletonState X N, st.Replaced st' σ (V m) η tol := by
  classical
  let p : st.faceMarks σ → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : st.faceMarks σ → PL.𝔼 N := fun i => (st.marks i.val).q
  let C := X.chart σ '' simplex σ.val
  have hint := st.inter_processed σ hbdry hmax
  obtain ⟨ε,hε,hconv⟩ := A.conv
  have hDdom (y) (hy : y ∈ f.D) : y ∈ st.extDom σ := (f.located y hy).choose_spec.2.2.2
  have hDC (y) (hy : y ∈ f.D) : y ∈ C := by
    obtain ⟨x,hx,he,_⟩ := f.located y hy
    exact ⟨x,hx,he⟩
  have hVlip (m : ℕ) : LipschitzOnWith 1 (V m) f.D := by
    obtain ⟨c,hc0,hc1,hs⟩ := A.short m
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have := hs x (hDdom x hx) y (hDdom y hy)
    simp only [NNReal.coe_one,one_mul]
    exact this.trans (mul_le_of_le_one_left dist_nonneg hc1.le)
  choose U hU hUV using fun m => extend_short_on_subset hn hle f.D (V m) (hVlip m)
  have hκ (m) : ∀ y ∈ f.D, ‖U m y-st.extMap σ y‖ < f.κ := fun y hy => by
    rw [hUV m hy]; exact (hsm m y).1
  have hδ' (m) : ∀ y ∈ f.D, ‖U m y-st.extMap σ y‖ < δ := fun y hy => by
    rw [hUV m hy]; exact (hsm m y).2
  have hUε (m) : ∀ y ∈ f.D, ‖U m y-st.extMap σ y‖ ≤ ε m := fun y hy => by
    rw [hUV m hy]; exact hconv m y
  have hex (m : ℕ) := covered_join_map p q (U m) C f.D (st.face_marks_short σ)
    (hU m).lipschitzOnWith (f.covered (U m) (hU m) (hκ m))
  choose W hWL hW using hex
  have hfix (m) : ∀ θ : X.K.faces, θ.val ≠ σ.val → ∀ x : X,
      x.val ∈ simplex σ.val → x.val ∈ simplex θ.val → W m (X.chart σ x.val) = st.P x := by
    intro θ hθ x hx hxθ
    obtain ⟨ω,hω,hxω⟩ := hint θ (fun h => hθ (congrArg Subtype.val h)) x.val hx hxθ
    obtain ⟨J,hJ,hJx⟩ := f.covered (U m) (hU m) (hκ m) _ (mem_image_of_mem _ hx)
    obtain ⟨z,hz,hzy,hzS,_⟩ := f.located J.y hJ
    have h0 := st.new_join_zero_mass_on_processed σ (U m) J x.val z hx hz hJx hzy.symm ω hω hxω
      (hzS ω hω)
    have h1 := hW m J hJ (hJx ▸ mem_image_of_mem _ hx)
    have h2 := st.processed_value σ (U m) J x hx hJx h0
    rw [← h2,← h1]; exact congrArg _ hJx.symm
  let P (m : ℕ) : C(X, PL.𝔼 N) := ⟨faceReplacement st.P σ (W m),
    faceReplacement_continuous st.P σ (W m) (hWL m).continuousOn (hfix m)⟩
  have hPσ (m) (x : X) (hx : x.val ∈ simplex σ.val) : P m x = W m (X.chart σ x.val) := if_pos hx
  have hPold (m) (x : X) (h : x.val ∉ simplex σ.val ∨ ∃ ω ∈ st.S, x.val ∈ simplex ω) :
      P m x = st.P x := by
    by_cases hx : x.val ∈ simplex σ.val
    · obtain ⟨ω,hω,hxω⟩ := h.resolve_left (not_not.mpr hx)
      rw [hPσ m x hx]
      exact hfix m ⟨ω,st.S_sub ω hω⟩ (fun he => hσ (he ▸ hω)) x hx hxω
    · exact if_neg hx
  -- uniform closeness
  have hclose (m) (x : X) : dist (P m x) (st.P x) ≤ ε m/Real.sqrt (1-f.c^2) := by
    have hε0 : 0 ≤ ε m := (norm_nonneg _).trans (hconv m 0)
    by_cases hx : x.val ∈ simplex σ.val
    · rw [hPσ m x hx,dist_eq_norm]
      obtain ⟨J,hJ,hJx⟩ := f.covered (U m) (hU m) (hκ m) _ (mem_image_of_mem _ hx)
      obtain ⟨K,hK,hKx,hKP⟩ := st.old_join_repr_closed σ hσ x hx
      have h1 := hW m J hJ (hJx ▸ mem_image_of_mem _ hx)
      have h2 := markedJoin_uniform_comparison J K (hJx.trans hKx.symm) (st.face_marks_short σ)
        f.c (ε m) f.c_nonneg f.c_lt hε0
        (by simpa [dist_eq_norm] using f.old_short _ (hDdom _ hJ) _ (st.extAdm_sub σ hσ hK))
        (hUε m _ hJ)
      rw [hKP,← h1] at h2
      rw [show W m (X.chart σ x.val) = W m J.point from congrArg _ hJx.symm]
      exact h2
    · rw [show P m x = st.P x from if_neg hx,dist_self]
      positivity
  -- new points
  have hnew (m) (x : X) (hx : x.val ∈ simplex σ.val) (hxS : ∀ ω ∈ st.S, x.val ∉ simplex ω) :
      ∃ J, f.NewAt (U m) (W m) x J := by
    rcases hδ (U m) (W m) (hU m) (hκ m) (hδ' m) (hW m) x with h | ⟨_,⟨ω,hω,h⟩ | ⟨θ,hθ,_,h,_⟩⟩
    · exact h
    · exact (hxS _ hω h).elim
    · obtain ⟨ω,hω,hxω⟩ := hint θ hθ x.val hx h
      exact (hxS ω hω hxω).elim
  have hadmD (m) : st.adm σ (V m) ⊆ f.D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy.2.1
    let x' : X := ⟨x,X.K.convexHull_subset_space σ.property hx⟩
    obtain ⟨J,_,hJ,hJw,hJx,_⟩ := hnew m x' hx (A.hull_avoid hσ x hx (A.adm_sub_hull hσ m hy))
    obtain ⟨c,hc0,hc1,hs⟩ := A.short m
    have hadm : ∀ i, ‖V m (X.chart σ x)-q i‖ ≤ ‖X.chart σ x-p i‖ := fun i =>
      contactDefect_nonpos_iff.mp (hy.2.2 i.val (st.faceMarks_mem σ i))
    have he : (J.congrMap (hUV m hJ)).y = (MarkedJoin.single p q (V m) (X.chart σ x) hadm).y :=
      (J.congrMap (hUV m hJ)).exterior_unique (MarkedJoin.single p q (V m) (X.chart σ x) hadm)
        (st.face_marks_short σ) c hc0 hc1
        (by have h := hs _ (hDdom _ hJ) _ hy.1; rw [dist_eq_norm,dist_eq_norm] at h; exact h) hJw one_pos
        (by rw [MarkedJoin.congrMap_point,MarkedJoin.single_point]; exact hJx)
    have he' : J.y = X.chart σ x := he
    exact he' ▸ hJ
  -- noncollision
  have hno := f.noncollision_core hσ hbdry hmax U hU hκ ε hε hUε W hW (by
    intro k hk y₀ hy₀ J L hJ hL _ _ hne heq hJy hLy hpos _ _
    have hspan (y) (hy : y ∈ f.D) : y ∈ affineSpan ℝ C := subset_affineSpan ℝ _ (hDC y hy)
    refine hsame k hk y₀ hy₀ (fun j => (J j).congrMap (hUV _ (hJ j)))
      (fun j => (L j).congrMap (hUV _ (hL j))) (fun j => hDdom _ (hJ j)) (fun j => hDdom _ (hL j))
      (fun j => hspan _ (hJ j)) (fun j => hspan _ (hL j))
      (fun j => ?_) (fun j => ?_) hJy hLy hpos
    · rw [MarkedJoin.congrMap_point,MarkedJoin.congrMap_point]; exact hne j
    · rw [MarkedJoin.congrMap_image,MarkedJoin.congrMap_image]; exact heq j)
  obtain ⟨r,hr,M,hM⟩ := uniform_separation_of_no_limit_collision
    (fun m => faceReplacement st.P σ (W m)) hno
  let O (x : X) : Set X := ball x (r/2)
  have hO (x) : IsOpen (O x) := isOpen_ball
  have hOc : (univ : Set X) ⊆ ⋃ i, O i := fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos hr)⟩
  have hOi (m) (hm : M ≤ m) (i : X) : (O i).InjOn (P m) := by
    intro x hx y hy he
    refine hM m hm x y ?_ he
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
  have hlim : Tendsto (fun m => ε m/Real.sqrt (1-f.c^2)) atTop (𝓝 0) := by
    simpa using hε.div_const (Real.sqrt (1-f.c^2))
  obtain ⟨β,hβ,hbar⟩ := st.barycenter_perturbation_gap σ hσ
  filter_upwards [hcontact,hfan,A.active_near hσ 1 one_pos,eventually_ge_atTop M,
    hlim.eventually_lt_const (lt_min hε₁ (half_pos htol)),hε.eventually_lt_const hβ]
    with m h1 h2 h3 h4 h5 h6
  have hG : st.GoodExterior σ (V m) η :=
    { smooth := A.smooth m
      short := A.short m
      imm := A.imm m
      compact := A.adm_compact hσ m
      active := fun y hy => by
        obtain ⟨z,hz,_,h⟩ := h3 y hy
        exact ⟨z,hz,h⟩
      avoid := fun x hx hy => A.hull_avoid hσ x hx (A.adm_sub_hull hσ m hy)
      bary := fun i hi => contactDefect_neg_iff.mpr
        (hbar _ ((hconv m _).trans_lt h6) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
      boundary := fun x hx ω hω hxω => A.supp m _ fun hh => A.avoid x hx hh ω hω hxω
      contact := h1
      fan := h2 }
  obtain ⟨st',e1,e2,e3,e4,e5,e6,e7,e8⟩ := st.replace_exterior σ hσ hbdry hmax (V m) η hη hG (P m)
    (hPold m)
    (fun x y hx hy => by
      rw [hPσ m x hx,hPσ m y hy]
      simpa using (hWL m).dist_le_mul _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy))
    (fun x hx hxS => by
      obtain ⟨J,_,hJ,hJw,hJx,hJi⟩ := hnew m x hx hxS
      refine ⟨J.congrMap (hUV m hJ),⟨hDdom _ hJ,hDC _ hJ,fun i hi => ?_⟩,hJw,
        (J.congrMap_point _).trans hJx,(J.congrMap_image _).trans hJi⟩
      exact contactDefect_nonpos_iff.mpr ((J.congrMap (hUV m hJ)).admissible
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩))
    (fun x hx hy => by
      have hyD := hadmD m hy
      have hadm : ∀ i, ‖U m (X.chart σ x.val)-q i‖ ≤ ‖X.chart σ x.val-p i‖ := fun i => by
        rw [hUV m hyD]
        exact contactDefect_nonpos_iff.mp (hy.2.2 i.val (st.faceMarks_mem σ i))
      have h := hW m (MarkedJoin.single p q (U m) (X.chart σ x.val) hadm) hyD
        (by rw [MarkedJoin.single_point]; exact mem_image_of_mem _ hx)
      rw [MarkedJoin.single_point,MarkedJoin.single_image] at h
      rw [hPσ m x hx,h]
      exact hUV m hyD)
    (local_injection_of_cover O hO hOc (P m) (hOi m h4))
  refine ⟨st',⟨e1,e3,e4,e5,e6,e7,e8,?_,?_⟩⟩
  · rw [e2]
    have hh : ‖P m-st.P‖ ≤ tol/2 := (ContinuousMap.norm_le _ (by positivity)).mpr fun x => by
      rw [ContinuousMap.sub_apply,← dist_eq_norm]
      exact (hclose m x).trans (h5.le.trans (min_le_right _ _))
    linarith
  · rw [e2]
    exact hemb m h4 fun x => (hclose m x).trans_lt (h5.trans_le (min_le_left _ _))

/-- All sufficiently late members of the sequence can be committed. -/
theorem commit (A : st.ExteriorSequence σ V G) (hn : 0 < n) (hle : n ≤ N)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val)
    (hsame : st.NoCollision σ V) (η : ℝ) (hη : st.η₀ ≤ η)
    (hcontact : ∀ᶠ m in atTop, st.ContactOK σ (V m) η)
    (hfan : ∀ᶠ m in atTop, st.FanOK σ (V m) η)
    (tol : ℝ) (htol : 0 < tol) :
    ∀ᶠ m in atTop, ∃ st' : SkeletonState X N, st.Replaced st' σ (V m) η tol := by
  obtain ⟨f⟩ := exists_maximal_exterior_family st σ hσ hbdry
  obtain ⟨δ,hδ,hcl⟩ := f.classify hσ
  obtain ⟨ε,hε,hconv⟩ := A.conv
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hε.eventually_lt_const (lt_min f.κ_pos hδ))
  have hmap := map_add_atTop_eq_nat k
  rw [← hmap,eventually_map] at hcontact hfan ⊢
  refine commit_aux (V := fun m => V (m+k)) (A.shift k) hn hle hσ hbdry hmax ?_ η hη hcontact hfan
    tol htol f δ hcl fun m y => ?_
  · intro φ hφ
    exact hsame (fun j => φ j+k) ((tendsto_add_atTop_nat k).comp hφ)
  · have := (hconv (m+k) y).trans_lt (hk (m+k) (Nat.le_add_left _ _))
    exact ⟨this.trans_le (min_le_left _ _),this.trans_le (min_le_right _ _)⟩

end SkeletonState.ExteriorSequence
end PL

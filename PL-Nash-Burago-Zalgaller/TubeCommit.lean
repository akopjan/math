module

public import TubeExists
public import TubeNoCollision
public import Globalization

@[expose] public section

/-! **Lemma C (§§9–12).** Late maps of a sequence of steps in the tube of a prepared face are
injective on a common cover; one of them is the map of the new state. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ} {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ}

/-- The new state exists. -/
theorem Tube.exists_commit (D : Tube P lam T s) (hD : D.Ready) (e : MaximalExteriorFamily τ P.state)
    (he : e.D ⊆ D.B₀) (hle : n ≤ N) (hcf : ∃ σ : X.K.faces, τ.val ⊂ σ.val) {η : ℝ}
    (h0 : P.state.η₀ ≤ η) (hT : 2*Real.sqrt (2*T) ≤ η) (hlT : 2*Real.sqrt (8*lam)+6*T ≤ η)
    {tol₃ : ℝ} (htol : 0 < tol₃) : ∃ st' : SkeletonState X N, st'.S = insert τ.val P.state.S ∧
      st'.maxActiveMarks = P.state.maxActiveMarks+2^(s+P.state.maxActiveMarks) ∧ st'.η₀ = η ∧
      ‖st'.P-P.state.P‖ < tol₃ ∧ (IsEmbedding P.state.P → IsEmbedding st'.P) := by
  obtain ⟨κm,hstep⟩ := D.exists_step hD e he
  choose E hr hδ hκ using fun j : ℕ => hstep (1/((j:ℝ)+1)) (by positivity)
  have hr' : Tendsto (fun j => (E j).r₁) atTop (𝓝 0) :=
    squeeze_zero (fun j => (E j).r₁_pos.le) hr tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ' : Tendsto (fun j => (E j).δ) atTop (𝓝 0) :=
    squeeze_zero (fun j => ((E j).Z.S.hε.trans (E j).Z.ε_lt).le) hδ tendsto_one_div_add_atTop_nhds_zero_nat
  choose P' _ a2 a3 a4 using fun j => (E j).exists_state hle h0 hT hlT
  have hkind : ∀ᶠ j in atTop, ∀ x, (E j).KindAt (P' j) x :=
    (D.ax_eventually hr' hcf).mono fun j hj x => (E j).kindAt_of hj (a2 j) (a3 j) x
  obtain ⟨r,hr0,N₀,hsep⟩ := uniform_separation_of_no_limit_collision (fun j x => P' j x)
    fun k hk a b z ha hb hab => Tube.noncollision (E := E) hr' hcf hδ' hκ (fun j x => P' j x) hkind k hk
      a b z ha hb hab
  let U : X → Set X := fun x => ball x (r/2)
  have hopen (x) : IsOpen (U x) := isOpen_ball
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos hr0)⟩
  have hinj (j) (hj : N₀ ≤ j) (x) : (U x).InjOn (P' j) := fun a ha b hb hab =>
    hsep j hj a b (by
      have h1 : dist a x < r/2 := ha
      have h2 : dist b x < r/2 := hb
      have h3 := dist_triangle_right a b x
      linarith) hab
  have hemb : ∃ ε₁ > 0, IsEmbedding P.state.P → ∀ g : X → PL.𝔼 N, Continuous g →
      (∀ x, dist (g x) (P.state.P x) < ε₁) → (∀ x, (U x).InjOn g) → IsEmbedding g := by
    by_cases h : IsEmbedding P.state.P
    · obtain ⟨ε₁,hε₁,h1⟩ := embedding_of_close_cover U hopen hcover P.state.P P.state.P.continuous h.injective
      exact ⟨ε₁,hε₁,fun _ => h1⟩
    · exact ⟨1,one_pos,fun h' => absurd h' h⟩
  obtain ⟨ε₁,hε₁,hemb⟩ := hemb
  have hclose := Tube.eventually_close (E := E) hr' hcf (fun j x => P' j x) hkind (lt_min htol hε₁)
  obtain ⟨j,hj,hjN⟩ := (hclose.and (eventually_ge_atTop N₀)).exists
  obtain ⟨st',b1,b2,b3,b4⟩ := a4 j (local_injection_of_cover U hopen hcover (P' j) (hinj j hjN))
  refine ⟨st',b1,b3,b4,?_,fun h => ?_⟩
  · rw [b2,ContinuousMap.norm_lt_iff _ htol]
    intro x
    rw [ContinuousMap.sub_apply,← dist_eq_norm]
    exact (hj x).trans_le (min_le_left _ _)
  · rw [b2]
    exact hemb h (P' j) (P' j).continuous (fun x => (hj x).trans_le (min_le_right _ _)) (hinj j hjN)

/-- The number of affine pieces of the fold at one point. It depends only on the dimensions and
the number of active marks. -/
def stripCount (d N m : ℕ) : ℕ :=
  if h : 0 < d ∧ d < N then (exists_family d N m h.1 h.2).choose else 0

theorem stripCount_spec {d N : ℕ} (m : ℕ) (hd : 0 < d) (hN : d < N) (k : Kernel d) {lam T : ℝ}
    (h1 : 0 < lam) (h2 : lam ≤ 1) (h3 : 0 < T) (h4 : T ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {ι : Type} [Fintype ι] (X : StripSetup d N ι),
      X.m = m → X.ζ < θ → X.η < θ → 4*X.η^2 < T →
      ∃ f : X.Family lam T (stripCount d N m), ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ 1/2 → ε ≤ ε₀ →
        Nonempty (Stage k f ε) := by
  have h : stripCount d N m = (exists_family d N m hd hN).choose := dif_pos ⟨hd,hN⟩
  rw [h]
  exact (exists_family d N m hd hN).choose_spec k h1 h2 h3 h4

/-- The bound for the active marks after the step. -/
def stripBound (n N m_in : ℕ) : ℕ :=
  m_in+∑ d ∈ Finset.range (n+1), ∑ m ∈ Finset.range (m_in+1), 2^(stripCount d N m+m)

theorem le_stripBound {n N m_in d m : ℕ} (hd : d ≤ n) (hm : m ≤ m_in) :
    m+2^(stripCount d N m+m) ≤ stripBound n N m_in := by
  have h1 : 2^(stripCount d N m+m) ≤ ∑ m ∈ Finset.range (m_in+1), 2^(stripCount d N m+m) :=
    Finset.single_le_sum (f := fun m => 2^(stripCount d N m+m)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have h2 : ∑ m ∈ Finset.range (m_in+1), 2^(stripCount d N m+m) ≤
      ∑ d ∈ Finset.range (n+1), ∑ m ∈ Finset.range (m_in+1), 2^(stripCount d N m+m) :=
    Finset.single_le_sum (f := fun d => ∑ m ∈ Finset.range (m_in+1), 2^(stripCount d N m+m))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  unfold stripBound
  omega

/-- The common smallness of the prepared data. -/
theorem exists_common_small {n N m_in : ℕ} (hcodim : n < N) (k : ∀ d, Kernel d) {lam T : ℝ} (h1 : 0 < lam)
    (h2 : lam ≤ 1) (h3 : 0 < T) (h4 : T ≤ 1) : ∃ θ : ℝ, 0 < θ ∧ ∀ d m : ℕ, 0 < d → d ≤ n → m ≤ m_in →
      ∀ {ι : Type} [Fintype ι] (X : StripSetup d N ι), X.m = m → X.ζ < θ → X.η < θ → 4*X.η^2 < T →
      ∃ f : X.Family lam T (stripCount d N m), ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ 1/2 → ε ≤ ε₀ →
        Nonempty (Stage (k d) f ε) := by
  have hex (z : ℕ × ℕ) : ∃ θ : ℝ, 0 < θ ∧ (0 < z.1 → z.1 ≤ n →
      ∀ {ι : Type} [Fintype ι] (X : StripSetup z.1 N ι), X.m = z.2 → X.ζ < θ → X.η < θ → 4*X.η^2 < T →
      ∃ f : X.Family lam T (stripCount z.1 N z.2), ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ 1/2 → ε ≤ ε₀ →
        Nonempty (Stage (k z.1) f ε)) := by
    by_cases h : 0 < z.1 ∧ z.1 ≤ n
    · obtain ⟨θ,hθ,h5⟩ := stripCount_spec z.2 h.1 (h.2.trans_lt hcodim) (k z.1) h1 h2 h3 h4
      exact ⟨θ,hθ,fun _ _ => h5⟩
    · exact ⟨1,one_pos,fun h5 h6 => absurd ⟨h5,h6⟩ h⟩
  choose θ hθ hθs using hex
  obtain ⟨z₀,_,hz₀⟩ := Finset.exists_min_image (Finset.range (n+1) ×ˢ Finset.range (m_in+1)) θ
    ⟨(0,0),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),Finset.mem_range.mpr (Nat.succ_pos _)⟩⟩
  refine ⟨θ z₀,hθ z₀,fun d m hd hdn hm ι _ X h5 h6 h7 h8 => ?_⟩
  have h9 := hz₀ (d,m) (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdn),Finset.mem_range.mpr (Nat.lt_succ_of_le hm)⟩)
  exact hθs (d,m) hd hdn X h5 (h6.trans_le h9) (h7.trans_le h9) h8

set_option maxHeartbeats 1000000 in
/-- **Lemma C (§§9–12)**: the strip transition along a prepared face, with a bound for the marks
which does not depend on the accuracy. -/
theorem strip_transition {n N : ℕ} (hcodim : n < N) (m_in : ℕ) (η_out : ℝ) (hη_out : 0 < η_out) :
    ∃ (ζ η_prep : ℝ) (amp : ℝ → ℝ), 0 < ζ ∧ 0 < η_prep ∧ (∀ g, 0 < g → 0 < amp g) ∧
      ∀ (X : Polyhedron n) (st₀ : SkeletonState X N) (τ : Finset (PL.𝔼 X.m)) (hτ_face : τ ∈ X.K.faces),
        τ ∉ st₀.S → (∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st₀.S) →
        (∃ σ ∈ X.K.faces, τ ⊂ σ) →
        ∀ {tol₁ : ℝ} (prep : ConicalFaceState X st₀ τ hτ_face ζ amp tol₁),
        prep.state.maxActiveMarks ≤ m_in → prep.state.η₀ ≤ η_prep → prep.OpenForm →
        ∀ (tol₃ : ℝ), 0 < tol₃ →
          ∃ st' : SkeletonState X N,
            st'.S = insert τ prep.state.S ∧ st'.maxActiveMarks ≤ stripBound n N m_in ∧
            st'.η₀ ≤ η_out ∧ ‖st'.P-prep.state.P‖ < tol₃ ∧
            (IsEmbedding prep.state.P → IsEmbedding st'.P) := by
  classical
  -- the slopes
  obtain ⟨T,hT,⟨t1,t2⟩,t3,t4⟩ := ev_pick
    (((small_eventually (fun x => 4*Real.sqrt (2*x)) (by fun_prop) (by simp) (show (0:ℝ) < 1/64 by norm_num)).and
      (small_eventually (fun x => 2*Real.sqrt (2*x)) (by fun_prop) (by simp) hη_out)).and
      ((small_eventually (fun x => 6*x) (by fun_prop) (by simp) (half_pos hη_out)).and
        (small_lt (one_pos (α := ℝ)))))
  obtain ⟨lam,hlam,l1,l2⟩ := ev_pick
    ((small_eventually (fun x => 512*x) (by fun_prop) (by simp) (one_pos (α := ℝ))).and
      (small_eventually (fun x => 2*Real.sqrt (8*x)) (by fun_prop) (by simp) (half_pos hη_out)))
  have hlam1 : lam ≤ 1 := by linarith
  let k : ∀ d, Kernel d := fun d => (exists_kernel d).some
  obtain ⟨θ,hθ,hfam⟩ := exists_common_small (m_in := m_in) hcodim k hlam hlam1 hT t4.le
  obtain ⟨ζ,hζ,z1⟩ := ev_pick (small_eventually (fun x => Real.sqrt (x^2+2*x)) (by fun_prop) (by simp) hθ)
  obtain ⟨η_prep,hη,⟨e1,e2⟩,e3,e4⟩ := ev_pick (((small_lt hθ).and (small_lt hη_out)).and
    ((small_lt (one_pos (α := ℝ))).and
      (small_eventually (fun x => 4*x^2) (by fun_prop) (by simp) hT)))
  have hK : 0 < ampK := zero_lt_one.trans_le ampK_ge
  let amp : ℝ → ℝ := fun g => min (g/48) (min (g/8/ampK) (lam/8/ampK))
  refine ⟨ζ,η_prep,amp,hζ,hη,fun g hg => lt_min (by positivity) (lt_min (by positivity) (by positivity)),?_⟩
  intro X st₀ τ hτ hτS hbdry hco tol₁ prep hm hηp hP tol₃ htol₃
  obtain ⟨σ,hσ,hτσ⟩ := hco
  let τ' : X.K.faces := ⟨τ,hτ⟩
  let P : ConicalFaceState X st₀ τ'.val τ'.property ζ amp tol₁ := prep
  have hS : P.state.S = st₀.S := P.same_S
  have hτ' : τ'.val ∉ P.state.S := by rw [hS]; exact hτS
  have hbdry' : ∀ η, η ⊂ τ'.val → η ∈ X.K.faces → η ∈ P.state.S := by rw [hS]; exact hbdry
  have hcf : ∃ σ : X.K.faces, τ'.val ⊂ σ.val := ⟨⟨σ,hσ⟩,hτσ⟩
  have hcard : τ'.val.card ≤ n := by
    have h1 := finrank_axSub (X := X) ⟨σ,hσ⟩
    have h2 := Submodule.finrank_le (X.axSub ⟨σ,hσ⟩ ⟨σ,hσ⟩)
    rw [finrank_euclideanSpace_fin] at h2
    have h3 := Finset.card_lt_card hτσ
    change _ = σ.card at h1
    change τ.card ≤ n
    omega
  have hpos : 0 < τ'.val.card := (X.K.nonempty_of_mem_faces hτ).card_pos
  have hη0 := P.state.η₀_pos
  have hηP : P.state.η₀ ≤ η_prep := hηp
  have hη2 : P.state.η₀^2 ≤ η_prep^2 := pow_le_pow_left₀ hη0.le hηP 2
  have hg := P.gap_pos
  obtain ⟨C⟩ := exists_stripCoord (X.axSub τ' τ') (finrank_axSub τ')
  obtain ⟨S,hSp,hSq,hSF,hSA,hSΩ,hSη,hSζ,hSm,hSν,hSg⟩ :=
    P.exists_setup C hτ' hbdry' hcodim hcard hζ.le (hηP.trans e3.le)
  obtain ⟨f,hf⟩ := hfam τ'.val.card P.state.maxActiveMarks hpos hcard hm S hSm (by rw [hSζ]; exact z1)
    (by rw [hSη]; exact hηP.trans_lt e1) (by rw [hSη]; linarith)
  have ha1 : amp P.gap ≤ P.gap/48 := min_le_left _ _
  have ha2 : amp P.gap ≤ P.gap/8/ampK := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : amp P.gap ≤ lam/8/ampK := (min_le_right _ _).trans (min_le_right _ _)
  have ha0 : 0 ≤ amp P.gap := le_min (by positivity) (le_min (by positivity) (by positivity))
  obtain ⟨D,hD,e,he⟩ := exists_tube (P := P) hP hτ' hbdry' hcf C S hSp hSq hSF hSA hSΩ hSν hSg hSm
    (k _) f hlam l1.le hT t1.le (by rw [hSη]; nlinarith) ha0 (by linarith)
    (by have := (le_div_iff₀ hK).mp ha2; linarith) (by have := (le_div_iff₀ hK).mp ha3; linarith) hf
  obtain ⟨st',b1,b2,b3,b4,b5⟩ := D.exists_commit hD e he hcodim.le hcf (hηP.trans e2.le) t2.le
    (by linarith) htol₃
  exact ⟨st',b1,by rw [b2]; exact le_stripBound hcard hm,b3.le,b4,b5⟩

end PL

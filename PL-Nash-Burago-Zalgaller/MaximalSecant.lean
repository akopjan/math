module

public import MaximalControlled
public import JoinSegmentLocalization
public import JoinSecantTransfer
public import ActiveGeometry

@[expose] public section

/-! The secant argument at a maximal face: joined collisions with a
common limiting exterior point are impossible. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

/-- An affine functional evaluated at a convex combination of vertices. -/
theorem affine_eval_simplex {m : ℕ} (g : PL.𝔼 m →ᵃ[ℝ] ℝ) (ω : Finset (PL.𝔼 m))
    (x : PL.𝔼 m) (hx : x ∈ simplex ω) :
    ∃ c : PL.𝔼 m → ℝ, (∀ w ∈ ω, 0 ≤ c w) ∧ ∑ w ∈ ω,c w = 1 ∧ ∑ w ∈ ω,c w • w = x ∧
      g x = ∑ w ∈ ω,c w*g w := by
  obtain ⟨c,hc,hs,he⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨c,hc,hs,he,?_⟩
  have h := Finset.map_affineCombination (s := ω) id c hs g
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,
    Finset.affineCombination_eq_linear_combination _ _ _ hs] at h
  simp only [id_eq,Function.comp_apply] at h
  rw [he] at h
  simpa [smul_eq_mul] using h

/-- Barycentric heights of a face, extended affinely to the chart. -/
theorem Polyhedron.face_heights {n : ℕ} (X : Polyhedron n) (σ : X.K.faces)
    (hcard : 2 ≤ σ.val.card) :
    ∃ h : σ.val → PL.𝔼 n →ᵃ[ℝ] ℝ,
      (∀ v, ∀ x ∈ simplex σ.val, 0 ≤ h v (X.chart σ x) ∧ h v (X.chart σ x) ≤ 1) ∧
      (∀ v : σ.val, ∀ ω ⊆ σ.val, v.val ∉ ω → ∀ x ∈ simplex ω, h v (X.chart σ x) = 0) ∧
      (∀ v : σ.val, ∀ x ∈ simplex σ.val, h v (X.chart σ x) = 0 → x ∈ simplex (σ.val.erase v.val)) := by
  classical
  have hex (v : σ.val) : ∃ h : PL.𝔼 n →ᵃ[ℝ] ℝ, ∀ w ∈ σ.val,
      h (X.chart σ w) = if w = v.val then 1 else 0 := by
    let A := affineSpan ℝ (X.chart σ '' ((σ.val.erase v.val : Finset _) : Set (PL.𝔼 X.m)))
    obtain ⟨w₀,hw₀⟩ : (σ.val.erase v.val).Nonempty := by
      rw [← Finset.card_pos,Finset.card_erase_of_mem v.property]; omega
    have hv : X.chart σ v.val ∉ A := by
      apply X.chart_not_mem_subface_span σ _ (Finset.erase_subset _ _) v.val
        (subset_convexHull ℝ _ v.property)
      intro hm
      have hi := X.K.indep σ.property
      have hs : ((fun w : σ.val => w.val) '' {w | w.val ∈ σ.val.erase v.val}) =
          ((σ.val.erase v.val : Finset _) : Set (PL.𝔼 X.m)) := by
        ext w
        constructor
        · rintro ⟨w,hw,rfl⟩; exact hw
        · intro hw; exact ⟨⟨w,Finset.mem_of_mem_erase hw⟩,hw,rfl⟩
      have hmem := (hi.mem_affineSpan_iff v {w | w.val ∈ σ.val.erase v.val}).mp (by
        rw [hs]
        exact convexHull_subset_affineSpan _ hm)
      exact Finset.notMem_erase v.val σ.val hmem
    obtain ⟨ell,hell⟩ := exists_mark_mass_functional A (X.chart σ w₀)
      (subset_affineSpan ℝ _ (mem_image_of_mem _ hw₀)) _ hv
    let h : PL.𝔼 n →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (1+ell (X.chart σ v.val))-ell.toAffineMap
    have hh (z) : h z = 1-ell (z-X.chart σ v.val) := by
      change 1+ell (X.chart σ v.val)-ell z = _
      rw [map_sub]; ring
    refine ⟨h,fun w hw => ?_⟩
    rw [hh]
    split_ifs with he
    · rw [he,sub_self,map_zero,sub_zero]
    · rw [hell _ (subset_affineSpan ℝ _ (mem_image_of_mem _ (Finset.mem_erase.mpr ⟨he,hw⟩))),sub_self]
  choose h hh using hex
  have heval (v : σ.val) (ω) (hω : ω ⊆ σ.val) (x) (hx : x ∈ simplex ω) :
      ∃ c : PL.𝔼 X.m → ℝ, (∀ w ∈ ω, 0 ≤ c w) ∧ ∑ w ∈ ω,c w = 1 ∧ ∑ w ∈ ω,c w • w = x ∧
        h v (X.chart σ x) = if v.val ∈ ω then c v.val else 0 := by
    obtain ⟨c,h1,h2,h3,h4⟩ := affine_eval_simplex ((h v).comp (X.chart σ)) ω x hx
    refine ⟨c,h1,h2,h3,?_⟩
    change h v (X.chart σ x) = _ at h4
    rw [h4]
    calc
      _ = ∑ w ∈ ω,if w = v.val then c w else 0 := by
        apply Finset.sum_congr rfl
        intro w hw
        change c w*h v (X.chart σ w) = _
        rw [hh v w (hω hw)]
        split_ifs <;> simp
      _ = _ := by rw [Finset.sum_ite_eq']
  refine ⟨h,?_,?_,?_⟩
  · intro v x hx
    obtain ⟨c,h1,h2,_,h4⟩ := heval v _ subset_rfl x hx
    rw [h4,if_pos v.property]
    exact ⟨h1 _ v.property,h2 ▸ Finset.single_le_sum h1 v.property⟩
  · intro v ω hω hv x hx
    obtain ⟨c,_,_,_,h4⟩ := heval v ω hω x hx
    rw [h4,if_neg hv]
  · intro v x hx hz
    obtain ⟨c,h1,h2,h3,h4⟩ := heval v _ subset_rfl x hx
    rw [h4,if_pos v.property] at hz
    refine Finset.mem_convexHull'.mpr ⟨c,fun w hw => h1 w (Finset.mem_of_mem_erase hw),?_,?_⟩
    · have hs := Finset.sum_erase_add σ.val c v.property
      rw [hz,add_zero] at hs
      exact hs.trans h2
    · have hs := Finset.sum_erase_add σ.val (fun w => c w • w) v.property
      rw [hz,zero_smul,add_zero] at hs
      exact hs.trans h3

/-- An affine functional on a join, separating the exterior mass. -/
theorem MarkedJoin.height {n N : ℕ} {ι : Type*} [Fintype ι] {p : ι → PL.𝔼 n} {q : ι → PL.𝔼 N}
    {U : PL.𝔼 n → PL.𝔼 N} (J : MarkedJoin p q U) (h : PL.𝔼 n →ᵃ[ℝ] ℝ) :
    h J.point = J.weight none*h J.y+∑ i,J.weight (some i)*h (p i) := by
  have hh := Finset.map_affineCombination (s := Finset.univ) J.source J.weight J.total h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ J.total,
    Finset.affineCombination_eq_linear_combination _ _ _ J.total] at hh
  change h (∑ i,J.weight i • J.source i) = _
  rw [hh,Fintype.sum_option]
  rfl

variable {n N : ℕ} {X : Polyhedron n} {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis}

/-- The marks of every sufficiently accurate actual join lie in one
proper processed face. -/
theorem MaximalExteriorFamily.join_marks_processed (f : MaximalExteriorFamily σ st)
    (hσ : σ.val ∉ st.S) :
    ∃ ε > 0, ∀ (U : PL.𝔼 n → PL.𝔼 N)
      (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) U),
      J.y ∈ f.D → ‖U J.y-st.extMap σ J.y‖ < ε →
      (∀ i, J.weight (some i) = 0) ∨ ∃ ω ∈ st.S, ω ⊂ σ.val ∧
        ∀ i, 0 < J.weight (some i) → (st.marks i.val).p ∈ simplex ω := by
  classical
  obtain ⟨ε,hε,h⟩ := f.uniform_old_active_list hσ 1 one_pos
  refine ⟨ε,hε,?_⟩
  intro U J hJ hU
  by_cases hz : ∀ i, J.weight (some i) = 0
  · exact Or.inl hz
  right
  push_neg at hz
  obtain ⟨i₀,hi₀⟩ := hz
  have hi₀' : 0 < J.weight (some i₀) := lt_of_le_of_ne (J.nonneg _) (Ne.symm hi₀)
  obtain ⟨z,hz,_,hact⟩ := h J.y hJ (U J.y) hU J.admissible
  have hmem (i) (hi : 0 < J.weight (some i)) : i.val ∈ Finset.univ.filter (fun i : Fin st.numMarks =>
      (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) z = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,st.faceMarks_mem σ i,hact i (J.contact i hi)⟩
  obtain ⟨ω,hω,hωσ,hp,_⟩ := st.active_in_processed_face σ hσ z hz ⟨i₀.val,hmem i₀ hi₀'⟩
  exact ⟨ω,hω,hωσ,fun i hi => hp _ (hmem i hi)⟩

set_option maxHeartbeats 2000000 in
/-- Two actual joins with exterior arguments tending to one old
admissible point, comparable masses and vanishing normalized source
displacement cannot collide in the joined map. -/
theorem MaximalExteriorFamily.no_joined_collision (f : MaximalExteriorFamily σ st)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hcard : 2 ≤ σ.val.card)
    (U W : ℕ → PL.𝔼 n → PL.𝔼 N) (hU : ∀ j, LipschitzWith 1 (U j))
    (hκ : ∀ j, ∀ y ∈ f.D, ‖U j y-st.extMap σ y‖ < f.κ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hUε : ∀ j, ∀ y ∈ f.D, ‖U j y-st.extMap σ y‖ ≤ ε j)
    (hWc : ∀ j, ContinuousOn (W j) (X.chart σ '' simplex σ.val))
    (hW : ∀ j (J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (U j)),
      J.y ∈ f.D → J.point ∈ X.chart σ '' simplex σ.val → W j J.point = J.image)
    (y₀ : PL.𝔼 n) (hy₀ : y₀ ∈ st.extAdm σ)
    (J₀ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N) (ρ : ℝ) (hρ : 0 < ρ)
    (hctrl : ∀ᶠ j in atTop, ControlledPieces
      (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (U j) f.D y₀ J₀ ρ)
    (J L : ∀ j, MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) (U j))
    (hJD : ∀ j, (J j).y ∈ f.D) (hLD : ∀ j, (L j).y ∈ f.D)
    (hJC : ∀ j, (J j).point ∈ X.chart σ '' simplex σ.val)
    (hLC : ∀ j, (L j).point ∈ X.chart σ '' simplex σ.val)
    (hne : ∀ j, (J j).point ≠ (L j).point) (heq : ∀ j, (J j).image = (L j).image)
    (hJy : Tendsto (fun j => (J j).y) atTop (𝓝 y₀))
    (hLy : Tendsto (fun j => (L j).y) atTop (𝓝 y₀))
    (hpos : ∀ j, 0 < (J j).weight none)
    (hratio : Tendsto (fun j => (L j).weight none/(J j).weight none) atTop (𝓝 1))
    (hnorm : Tendsto (fun j => ((J j).weight none)⁻¹ • ((J j).point-(L j).point)) atTop (𝓝 0)) :
    False := by
  classical
  let C := X.chart σ '' simplex σ.val
  have hCc : Convex ℝ C := (convex_convexHull ℝ _).affine_image _
  obtain ⟨h,h01,hzero,hface⟩ := X.face_heights σ hcard
  obtain ⟨v₀,hv₀⟩ := X.K.nonempty_of_mem_faces σ.property
  have hy₀' : ∃ x ∈ simplex σ.val, X.chart σ x = y₀ := by
    have hh := hy₀
    rw [st.extAdm_eq σ hσ] at hh
    exact hh.2.1
  obtain ⟨x₀,hx₀,hxy⟩ := hy₀'
  have hh0 (v : σ.val) : 0 < h v y₀ := by
    rw [← hxy]
    refine lt_of_le_of_ne (h01 v x₀ hx₀).1 fun he => ?_
    have hm := hface v x₀ hx₀ he.symm
    have hn : (σ.val.erase v.val).Nonempty :=
      Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_,hm⟩)
    have hf := X.K.down_closed σ.property (Finset.erase_subset v.val σ.val) hn
    exact st.extAdm_disjoint_S σ hσ x₀ hx₀ (hxy.symm ▸ hy₀) _
      (hbdry _ (Finset.erase_ssubset v.property) hf) hm
  obtain ⟨d,hd,hdle⟩ : ∃ d > 0, ∀ v, 2*d ≤ h v y₀ := by
    obtain ⟨v,_,hv⟩ := Finset.exists_min_image Finset.univ (fun v => h v y₀)
      ⟨⟨v₀,hv₀⟩,Finset.mem_univ _⟩
    exact ⟨h v y₀/2,half_pos (hh0 v),fun w => by
      have := hv w (Finset.mem_univ _); linarith⟩
  have hhc (v) : Continuous (h v) := (h v).continuous_of_finiteDimensional
  have hnear (y : ℕ → PL.𝔼 n) (hy : Tendsto y atTop (𝓝 y₀)) : ∀ᶠ j in atTop, ∀ v, d ≤ h v (y j) := by
    apply eventually_all.mpr
    intro v
    have ht := (hhc v).continuousAt.tendsto.comp hy
    exact (ht.eventually_const_lt (show d < h v y₀ by linarith [hdle v])).mono fun _ hh => hh.le
  have hjoinlow {V : PL.𝔼 n → PL.𝔼 N} (M : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) V) (v) (hv : d ≤ h v M.y) :
      d*M.weight none ≤ h v M.point := by
    rw [M.height]
    have h1 : 0 ≤ ∑ i,M.weight (some i)*h v (X.chart σ (st.marks i.val).p) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (M.nonneg _) (h01 v _ (st.faceMarks_mem σ i)).1
    have h2 := mul_le_mul_of_nonneg_left hv (M.nonneg none)
    linarith
  obtain ⟨δ,hδ,hproc⟩ := f.join_marks_processed hσ
  let g (j : ℕ) := ‖((J j).weight none)⁻¹ • ((J j).point-(L j).point)‖
  have hg : Tendsto g atTop (𝓝 0) := by simpa using hnorm.norm
  have hloc : Tendsto (fun j => (2*ε j+g j/Real.sqrt (d/2/1))/(1-f.c)) atTop (𝓝 0) := by
    have ht := ((hε.const_mul 2).add (hg.div_const (Real.sqrt (d/2/1)))).div_const (1-f.c)
    simpa using ht
  have hall := (hctrl.and ((hnear _ hJy).and (hnear _ hLy))).and
    ((hratio.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num)).and
      ((hloc.eventually_lt_const (half_pos hρ)).and ((hε.eventually_lt_const hδ).and
        (hJy.eventually (ball_mem_nhds y₀ (half_pos hρ))))))
  obtain ⟨j,⟨⟨num,Q,hQcov,hQ⟩,hJh,hLh⟩,hr,hlocj,hεj,hJb⟩ := hall.exists
  have hε0 : 0 ≤ ε j := (norm_nonneg _).trans (hUε j _ (hJD j))
  have hDdom (y) (hy : y ∈ f.D) : y ∈ st.extDom σ := (f.located y hy).choose_spec.2.2.2
  have hDC (y) (hy : y ∈ f.D) : ∃ x ∈ simplex σ.val, X.chart σ x = y := by
    obtain ⟨x,hx,he,_⟩ := f.located y hy
    exact ⟨x,hx,he⟩
  have hLlow (v) : d/2*(J j).weight none ≤ h v (L j).point := by
    have h1 := hjoinlow (L j) v (hLh v)
    rw [lt_div_iff₀ (hpos j)] at hr
    nlinarith
  have hJlow (v) : d/2*(J j).weight none ≤ h v (J j).point := by
    have h1 := hjoinlow (J j) v (hJh v)
    nlinarith [hpos j]
  have hup (M : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (U j)) (hM : M.y ∈ f.D) :
      ∃ v, h v M.point ≤ 1*M.weight none := by
    obtain ⟨xM,hxM,heM⟩ := hDC _ hM
    have hupper (v : σ.val) (hv : ∀ i, M.weight (some i)*h v (X.chart σ (st.marks i.val).p)=0) :
        h v M.point ≤ 1*M.weight none := by
      rw [M.height,Finset.sum_eq_zero (fun i _ => hv i),add_zero,one_mul,← heM]
      exact mul_le_of_le_one_right (M.nonneg _) (h01 v _ hxM).2
    rcases hproc (U j) M hM ((hUε j _ hM).trans_lt hεj) with hz | ⟨ω,_,hω,hm⟩
    · exact ⟨⟨v₀,hv₀⟩,hupper _ fun i => by rw [hz i,zero_mul]⟩
    · obtain ⟨v,hv,hvω⟩ := Finset.exists_of_ssubset hω
      refine ⟨⟨v,hv⟩,hupper _ fun i => ?_⟩
      by_cases hi : 0 < M.weight (some i)
      · rw [hzero ⟨v,hv⟩ ω hω.subset hvω _ (hm i hi),mul_zero]
      · rw [le_antisymm (le_of_not_gt hi) (M.nonneg _),zero_mul]
  let D := segment ℝ (J j).point (L j).point
  have hDC' : D ⊆ C := hCc.segment_subset (hJC j) (hLC j)
  have hlocal (M : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) (U j)) (hM : M.y ∈ f.D) (hMD : M.point ∈ D) :
      dist M.y y₀ < ρ := by
    obtain ⟨a,t,ha,ht,hat,he⟩ := hMD
    have ha' : a = 1-t := by linarith
    have hstrict : ‖U j (J j).y-U j M.y‖ ≤ f.c*‖(J j).y-M.y‖+2*ε j := by
      have h1 := hUε j _ (hJD j)
      have h2 := hUε j _ hM
      have h3 := f.old_short _ (hDdom _ (hJD j)) _ (hDdom _ hM)
      rw [dist_eq_norm,dist_eq_norm] at h3
      have h4 : U j (J j).y-U j M.y = (U j (J j).y-st.extMap σ (J j).y)+
          (st.extMap σ (J j).y-st.extMap σ M.y)-(U j M.y-st.extMap σ M.y) := by abel
      rw [h4]
      have h5 := norm_sub_le ((U j (J j).y-st.extMap σ (J j).y)+
          (st.extMap σ (J j).y-st.extMap σ M.y)) (U j M.y-st.extMap σ M.y)
      have h6 := norm_add_le (U j (J j).y-st.extMap σ (J j).y)
          (st.extMap σ (J j).y-st.extMap σ M.y)
      linarith
    have hsh : ‖(J j).point-(L j).point‖ ≤ g j*(J j).weight none := by
      dsimp only [g]
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (hpos j).le,mul_comm,← mul_assoc,
        mul_inv_cancel₀ (hpos j).ne',one_mul]
    have hh := segment_exterior_localization (J j) (L j) M (st.face_marks_short σ)
      (by simpa [dist_eq_norm] using (hU j).dist_le_mul (J j).y M.y)
      f.c (2*ε j) f.c_nonneg f.c_lt (by positivity) hstrict h (d/2) 1 (g j) (half_pos hd) one_pos
      (norm_nonneg _) (hpos j) hJlow hLlow (hup M hM) t ht (by linarith)
      (by rw [← he,ha']) hsh
    have h1 := dist_triangle M.y (J j).y y₀
    rw [dist_comm M.y (J j).y,dist_eq_norm (J j).y M.y] at h1
    have h2 : dist (J j).y y₀ < ρ/2 := hJb
    linarith
  let Q' (a : Fin num) : Set (PL.𝔼 n) := {y ∈ Q a ∩ f.D | dist y y₀ < ρ}
  have hsec := joined_secant_of_controlled_classes
    (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
    (fun i : st.faceMarks σ => (st.marks i.val).q) (U j) (W j) D
    (by
      change IsClosed (segment ℝ (J j).point (L j).point)
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed)
    (convex_segment _ _) ((hWc j).mono hDC') Q' (by
      intro x hx
      obtain ⟨M,hM,hMx⟩ := f.covered (U j) (hU j) (hκ j) x (hDC' hx)
      obtain ⟨a,ha⟩ := mem_iUnion.mp (hQcov hM)
      refine ⟨M,mem_iUnion.mpr ⟨a,⟨ha,hM⟩,hlocal M hM (hMx.symm ▸ hx)⟩,hMx,?_⟩
      rw [← hMx]
      exact (hW j M hM (hMx.symm ▸ hDC' hx)).symm)
    J₀ (1/2) (by norm_num) (by
      intro a M hM _
      let S : Finset (st.faceMarks σ) := Finset.univ.filter fun i => 0 < M.weight (some i)
      obtain ⟨B,hB1,hB2,hB3⟩ := hQ a M.y hM.1 hM.2 S
        (fun i hi => M.contact i (Finset.mem_filter.mp hi).2)
      refine ⟨B,hB1,fun K hK hs => ?_⟩
      apply K.affine_eval B
      · exact hB3 K.y hK.1 fun i hi => K.contact i ((hs i).mp (Finset.mem_filter.mp hi).2)
      · intro i hi
        exact hB2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs i).mpr hi⟩))
    (J j).point (left_mem_segment ℝ _ _) (L j).point (right_mem_segment ℝ _ _)
  rw [hW j _ (hJD j) (hJC j),hW j _ (hLD j) (hLC j),heq j,sub_self,norm_zero] at hsec
  have hp : 0 < ‖(J j).point-(L j).point‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne j))
  linarith

end PL

module

public import FlatDurer.Reduction.Tables
public import FlatDurer.Reduction.Counting
public import FlatDurer.Reduction.Points

public section

/-!
# The cells of the solid: hinges, connectivity, developments

* `red_allFaces_eq_cells`: the solid's faces are the four cells (from `solidFaces_eq_expand`).
* `red_facesConnected_of_isConnected`: a connected development of a cell is hinged along a
  connecting set of template edges.
* `red_exists_connected_cell`: in a connected development of all faces some cell is connected by
  itself (edge counting: different cells meet only along the six edges of the tetrahedron, each in
  exactly two faces).
* `red_exists_connected_development_all`, `red_exists_connected_development_cell`: connected
  developments exist.

Only proved results are used; the injectivity of the rows is `red_solidPoint_injOn`.
-/

namespace FlatDurer
namespace Reduction

open Relation

/-! ## Decoding the tables -/

theorem mem_faceSet {s : ℝ} {f : ℕ × ℕ × ℕ} {x : E3} :
    x ∈ faceSet s f ↔ x = solidPoint s f.1 ∨ x = solidPoint s f.2.1 ∨ x = solidPoint s f.2.2 := by
  simp [faceSet]

theorem mem_cellFaceSet {k : ℕ} {s : ℝ} {f : ℕ × ℕ × ℕ} {x : E3} :
    x ∈ cellFaceSet k s f ↔ x = solidPoint s (cellIndex k f.1) ∨
      x = solidPoint s (cellIndex k f.2.1) ∨ x = solidPoint s (cellIndex k f.2.2) := by
  simp [cellFaceSet]

theorem mem_cellFaces {k : ℕ} {s : ℝ} {T : Finset E3} :
    T ∈ cellFaces k s ↔ ∃ f ∈ templateFaces, cellFaceSet k s f = T := by
  simp [cellFaces]

theorem mem_allFaces {s : ℝ} {T : Finset E3} :
    T ∈ allFaces s ↔ ∃ f ∈ solidFaces, faceSet s f = T := by
  simp [allFaces]

theorem cellFaceSet_mem {k : ℕ} {s : ℝ} {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    cellFaceSet k s f ∈ cellFaces k s :=
  mem_cellFaces.mpr ⟨f, hf, rfl⟩

theorem tF_good {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) : goodTri 71 f = true :=
  List.all_eq_true.mp templateFaces_good f hf

theorem sF_good {f : ℕ × ℕ × ℕ} (hf : f ∈ solidFaces) : goodTri 276 f = true :=
  List.all_eq_true.mp solidFaces_good f hf

theorem cellIndex_lt {k u : ℕ} (hk : k < 4) (hu : u < 71) : cellIndex k u < 276 := by
  have h := List.all_eq_true.mp cellIndex_ok k (List.mem_range.mpr hk)
  have h := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem cellIndex_inj {k u v : ℕ} (hk : k < 4) (hu : u < 71) (hv : v < 71)
    (h : cellIndex k u = cellIndex k v) : u = v := by
  have h1 := List.all_eq_true.mp cellIndex_ok k (List.mem_range.mpr hk)
  have h1 := List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true] at h1
  have h1 := List.all_eq_true.mp h1.2 v (List.mem_range.mpr hv)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h1
  tauto

theorem cellIndex_cross' {k k' u u' : ℕ} (hk : k < 4) (hk' : k' < 4) (hu : u < 71) (hu' : u' < 71)
    (hne : k ≠ k') (h : cellIndex k u = cellIndex k' u') :
    u < 3 ∧ cellIndex k u ∈ tetraCorners := by
  have h1 := List.all_eq_true.mp cellIndex_cross k (List.mem_range.mpr hk)
  have h1 := List.all_eq_true.mp h1 k' (List.mem_range.mpr hk')
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hne
  have h1 := List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  have h1 := List.all_eq_true.mp h1 u' (List.mem_range.mpr hu')
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.contains_iff_mem] at h1
  rcases h1 with h1 | h1
  · exact absurd h h1
  · exact h1

theorem cellPoint_inj {s : ℝ} (hs : 0 < s) {k u v : ℕ} (hk : k < 4) (hu : u < 71) (hv : v < 71)
    (h : solidPoint s (cellIndex k u) = solidPoint s (cellIndex k v)) : u = v :=
  cellIndex_inj hk hu hv (red_solidPoint_injOn hs (cellIndex_lt hk hu) (cellIndex_lt hk hv) h)

theorem point_of_cellFaceSet {k : ℕ} {s : ℝ} {f : ℕ × ℕ × ℕ} {x : E3} (h : x ∈ cellFaceSet k s f) :
    ∃ u, tmem u f ∧ x = solidPoint s (cellIndex k u) := by
  rw [mem_cellFaceSet] at h
  rcases h with h | h | h
  · exact ⟨_, Or.inl rfl, h⟩
  · exact ⟨_, Or.inr (Or.inl rfl), h⟩
  · exact ⟨_, Or.inr (Or.inr rfl), h⟩

theorem point_mem_cellFaceSet {k : ℕ} {s : ℝ} {f : ℕ × ℕ × ℕ} {u : ℕ} (hu : tmem u f) :
    solidPoint s (cellIndex k u) ∈ cellFaceSet k s f := by
  rw [mem_cellFaceSet]
  rcases hu with rfl | rfl | rfl <;> simp

theorem tmem_of_point {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : k < 4) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) {u : ℕ} (hu : u < 71)
    (h : solidPoint s (cellIndex k u) ∈ cellFaceSet k s f) : tmem u f := by
  obtain ⟨h1, h2, h3, -⟩ := goodTri_spec (tF_good hf)
  rw [mem_cellFaceSet] at h
  rcases h with h | h | h
  · exact Or.inl (cellPoint_inj hs hk hu h1 h)
  · exact Or.inr (Or.inl (cellPoint_inj hs hk hu h2 h))
  · exact Or.inr (Or.inr (cellPoint_inj hs hk hu h3 h))

theorem tmem_of_facePoint {s : ℝ} (hs : 0 < s) {f : ℕ × ℕ × ℕ} (hf : f ∈ solidFaces) {i : ℕ}
    (hi : i < 276) (h : solidPoint s i ∈ faceSet s f) : tmem i f := by
  obtain ⟨h1, h2, h3, -⟩ := goodTri_spec (sF_good hf)
  rw [mem_faceSet] at h
  rcases h with h | h | h
  · exact Or.inl (red_solidPoint_injOn hs hi h1 h)
  · exact Or.inr (Or.inl (red_solidPoint_injOn hs hi h2 h))
  · exact Or.inr (Or.inr (red_solidPoint_injOn hs hi h3 h))

/-- Different template faces give different faces of a cell. -/
theorem cellFaceSet_inj {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : k < 4) {a b : ℕ × ℕ × ℕ}
    (ha : a ∈ templateFaces) (hb : b ∈ templateFaces) (h : cellFaceSet k s a = cellFaceSet k s b) :
    a = b := by
  have hc : ∀ u, tmem u a → tmem u b := fun u hu =>
    tmem_of_point hs hk hb (tmem_lt (tF_good ha) hu) (h ▸ point_mem_cellFaceSet hu)
  have h1 := List.all_eq_true.mp templateFaces_distinct a ha
  have h1 := List.all_eq_true.mp h1 b hb
  by_contra hne
  have h3 : (tmemB a.1 b && tmemB a.2.1 b && tmemB a.2.2 b) = true := by
    simp only [Bool.and_eq_true, tmemB_iff]
    exact ⟨⟨hc _ (Or.inl rfl), hc _ (Or.inr (Or.inl rfl))⟩, hc _ (Or.inr (Or.inr rfl))⟩
  rw [h3] at h1
  simp [hne] at h1

/-! ## Edges of the template -/

theorem three_le_length {α : Type*} [DecidableEq α] {l : List α} {x y z : α} (hx : x ∈ l)
    (hy : y ∈ l) (hz : z ∈ l) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ l.length := by
  have hsub : ({x, y, z} : Finset α) ⊆ l.toFinset := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simpa
  have h3 : ({x, y, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]
  calc 3 = ({x, y, z} : Finset α).card := h3.symm
    _ ≤ l.toFinset.card := Finset.card_le_card hsub
    _ ≤ l.length := List.toFinset_card_le l

theorem edge_faces_le {u v : ℕ} (huv : u ≠ v) {a : ℕ × ℕ × ℕ} (ha : a ∈ templateFaces)
    (hua : tmem u a) (hva : tmem v a) :
    (templateFaces.filter fun g => tmemB u g && tmemB v g).length ≤ 2 := by
  have h := List.all_eq_true.mp templateEdge_le_two a ha
  simp only [edgeLeTwo, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hsw : ∀ x y : ℕ, (templateFaces.filter fun g => tmemB x g && tmemB y g) =
      (templateFaces.filter fun g => tmemB y g && tmemB x g) := fun x y =>
    List.filter_congr fun g _ => Bool.and_comm _ _
  rcases hua with rfl | rfl | rfl <;> rcases hva with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl huv
    | assumption
    | (rwa [hsw])

/-- At most two template faces contain a template edge. -/
theorem edge_two {u v : ℕ} (huv : u ≠ v) {a b c : ℕ × ℕ × ℕ} (ha : a ∈ templateFaces)
    (hb : b ∈ templateFaces) (hc : c ∈ templateFaces) (hua : tmem u a) (hva : tmem v a)
    (hub : tmem u b) (hvb : tmem v b) (huc : tmem u c) (hvc : tmem v c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_contra h
  push Not at h
  have hmem : ∀ g ∈ templateFaces, tmem u g → tmem v g →
      g ∈ templateFaces.filter fun g => tmemB u g && tmemB v g := by
    intro g hg h1 h2
    exact List.mem_filter.mpr ⟨hg, by simp [tmemB_iff, h1, h2]⟩
  have := three_le_length (hmem a ha hua hva) (hmem b hb hub hvb) (hmem c hc huc hvc) hab
    (Ne.symm h.1) (Ne.symm h.2)
  have := edge_faces_le huv ha hua hva
  omega

theorem hinged_symm {φ : Finset E3 → E3 → E2} {A B : Finset E3} (h : Hinged φ A B) :
    Hinged φ B A := by
  obtain ⟨p, q, hpq, h1, h2, h3, h4, e1, e2⟩ := h
  exact ⟨p, q, hpq, h3, h4, h1, h2, e1.symm, e2.symm⟩

/-! ## Translation of hinges to template edges -/

/-- `Reduction`: a connected development of a cell is hinged along a connecting set of template
edges (restatement of `facesConnected_of_isConnected`). -/
theorem red_facesConnected_of_isConnected (k : ℕ) (hk : k < 4) {s : ℝ} (hs0 : 0 < s)
    (φ : Finset E3 → E3 → E2) (hcon : IsConnected (cellFaces k s) φ) :
    FacesConnectedBy (fun u v => HingedCellEdge k s φ u v) := by
  intro f hf g hg
  let Rt := fun a b => a ∈ templateFaces ∧ b ∈ templateFaces ∧
    ∃ u v, u ≠ v ∧ tmem u a ∧ tmem v a ∧ tmem u b ∧ tmem v b ∧ HingedCellEdge k s φ u v
  have step : ∀ c ∈ templateFaces, ∀ b ∈ templateFaces,
      Hinged φ (cellFaceSet k s c) (cellFaceSet k s b) → ReflTransGen Rt c b := by
    intro c hc b hb hh
    by_cases hcb : c = b
    · rw [hcb]
    have hh' := hh
    obtain ⟨p, q, hpq, hpc, hqc, hpb, hqb, -, -⟩ := hh'
    obtain ⟨u, huc, rfl⟩ := point_of_cellFaceSet hpc
    obtain ⟨v, hvc, rfl⟩ := point_of_cellFaceSet hqc
    have hu := tmem_lt (tF_good hc) huc
    have hv := tmem_lt (tF_good hc) hvc
    have hub := tmem_of_point hs0 hk hb hu hpb
    have hvb := tmem_of_point hs0 hk hb hv hqb
    have huv : u ≠ v := by rintro rfl; exact hpq rfl
    refine ReflTransGen.single ⟨hc, hb, u, v, huv, huc, hvc, hub, hvb, ?_⟩
    intro f' hf' g' hg' hfg hu1 hv1 hu2 hv2
    rcases edge_two huv hc hb hf' huc hvc hub hvb hu1 hv1 hcb with rfl | rfl <;>
    rcases edge_two huv hc hb hg' huc hvc hub hvb hu2 hv2 hcb with rfl | rfl
    · exact absurd rfl hfg
    · exact hh
    · exact hinged_symm hh
    · exact absurd rfl hfg
  have main : ∀ B, ReflTransGen (fun A B => A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ Hinged φ A B)
      (cellFaceSet k s f) B → ∀ b ∈ templateFaces, B = cellFaceSet k s b → ReflTransGen Rt f b := by
    intro B h
    induction h with
    | refl =>
      intro b hb hB
      obtain rfl := cellFaceSet_inj hs0 hk hf hb hB
      exact .refl
    | @tail C D _ hCD ih =>
      intro b hb hD
      obtain ⟨c, hc, rfl⟩ := mem_cellFaces.mp hCD.1
      have h2 := hCD.2.2
      rw [hD] at h2
      exact (ih c hc rfl).trans (step c hc b hb h2)
  exact main _ (hcon _ (cellFaceSet_mem hf) _ (cellFaceSet_mem hg)) g hg rfl

/-! ## All faces are the four cells -/

theorem faceSet_perm (s : ℝ) (k : ℕ) (a : ℕ × ℕ × ℕ) :
    faceSet s (cellIndex k a.1, cellIndex k a.2.2, cellIndex k a.2.1) = cellFaceSet k s a := by
  ext x
  simp only [mem_faceSet, mem_cellFaceSet]
  tauto

theorem faceSet_cell (s : ℝ) (k : ℕ) (a : ℕ × ℕ × ℕ) :
    faceSet s (cellIndex k a.1, cellIndex k a.2.1, cellIndex k a.2.2) = cellFaceSet k s a := by
  ext x
  simp only [mem_faceSet, mem_cellFaceSet]

/-- Restatement of `allFaces_eq_cells`. -/
theorem red_allFaces_eq_cells (s : ℝ) :
    allFaces s = cellFaces 0 s ∪ cellFaces 1 s ∪ cellFaces 2 s ∪ cellFaces 3 s := by
  ext T
  simp only [Finset.mem_union, mem_allFaces, mem_cellFaces]
  rw [solidFaces_eq_expand]
  simp only [expandFaces, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨f, (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩), rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨a, ha, (faceSet_perm s 0 a).symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨a, ha, (faceSet_cell s 1 a).symm⟩))
    · exact Or.inl (Or.inr ⟨a, ha, (faceSet_perm s 2 a).symm⟩)
    · exact Or.inr ⟨a, ha, (faceSet_cell s 3 a).symm⟩
  · rintro (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)), faceSet_perm s 0 a⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)), faceSet_cell s 1 a⟩
    · exact ⟨_, Or.inl (Or.inr ⟨a, ha, rfl⟩), faceSet_perm s 2 a⟩
    · exact ⟨_, Or.inr ⟨a, ha, rfl⟩, faceSet_cell s 3 a⟩

theorem cell_subset_all {s : ℝ} {k : ℕ} (hk : k < 4) {T : Finset E3} (h : T ∈ cellFaces k s) :
    T ∈ allFaces s := by
  rw [red_allFaces_eq_cells]
  simp only [Finset.mem_union]
  interval_cases k
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem mem_some_cell {s : ℝ} {T : Finset E3} (h : T ∈ allFaces s) :
    ∃ k < 4, T ∈ cellFaces k s := by
  rw [red_allFaces_eq_cells] at h
  simp only [Finset.mem_union] at h
  rcases h with ((h | h) | h) | h
  · exact ⟨0, by norm_num, h⟩
  · exact ⟨1, by norm_num, h⟩
  · exact ⟨2, by norm_num, h⟩
  · exact ⟨3, by norm_num, h⟩

/-- Faces of different cells are different. -/
theorem cells_disjoint {s : ℝ} (hs : 0 < s) {k k' : ℕ} (hk : k < 4) (hk' : k' < 4) {T : Finset E3}
    (h : T ∈ cellFaces k s) (h' : T ∈ cellFaces k' s) : k = k' := by
  by_contra hne
  obtain ⟨a, ha, rfl⟩ := mem_cellFaces.mp h
  obtain ⟨b, hb, hab⟩ := mem_cellFaces.mp h'
  have hint := List.all_eq_true.mp templateFaces_interior a ha
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hint
  obtain ⟨u, hua, hu3⟩ : ∃ u, tmem u a ∧ 3 ≤ u := by
    rcases hint with (h | h) | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨_, Or.inr (Or.inr rfl), h⟩
  have hu := tmem_lt (tF_good ha) hua
  have hp : solidPoint s (cellIndex k u) ∈ cellFaceSet k' s b := by
    rw [hab]; exact point_mem_cellFaceSet hua
  obtain ⟨u', hu'b, e⟩ := point_of_cellFaceSet hp
  have hu' := tmem_lt (tF_good hb) hu'b
  have := cellIndex_cross' hk hk' hu hu' hne
    (red_solidPoint_injOn hs (cellIndex_lt hk hu) (cellIndex_lt hk' hu') e)
  omega

/-! ## Some cell is connected by itself -/

/-- A hinge between faces of different cells is one of the six pairs of faces on the edges of the
tetrahedron. -/
theorem hinge_classify {s : ℝ} (hs : 0 < s) (φ : Finset E3 → E3 → E2) {A B : Finset E3}
    (hA : A ∈ allFaces s) (hB : B ∈ allFaces s) (h : Hinged φ A B) :
    (∃ k < 4, A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ Hinged φ A B) ∨
      (A, B) ∈ interList.map (fun e => (faceSet s e.1, faceSet s e.2)) ∨
      (B, A) ∈ interList.map (fun e => (faceSet s e.1, faceSet s e.2)) := by
  obtain ⟨k, hk, hAk⟩ := mem_some_cell hA
  obtain ⟨k', hk', hBk⟩ := mem_some_cell hB
  by_cases hkk : k = k'
  · subst hkk
    exact Or.inl ⟨k, hk, hAk, hBk, h⟩
  right
  obtain ⟨p, q, hpq, hpA, hqA, hpB, hqB, -, -⟩ := h
  have corner : ∀ x, x ∈ A → x ∈ B → ∃ i ∈ tetraCorners, i < 276 ∧ x = solidPoint s i := by
    intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := mem_cellFaces.mp hAk
    obtain ⟨b, hb, rfl⟩ := mem_cellFaces.mp hBk
    obtain ⟨u, hu, rfl⟩ := point_of_cellFaceSet hxA
    obtain ⟨u', hu', e⟩ := point_of_cellFaceSet hxB
    have hu1 := tmem_lt (tF_good ha) hu
    have hu2 := tmem_lt (tF_good hb) hu'
    obtain ⟨-, hc⟩ := cellIndex_cross' hk hk' hu1 hu2 hkk
      (red_solidPoint_injOn hs (cellIndex_lt hk hu1) (cellIndex_lt hk' hu2) e)
    exact ⟨_, hc, cellIndex_lt hk hu1, rfl⟩
  obtain ⟨i, hi, hi276, rfl⟩ := corner p hpA hpB
  obtain ⟨j, hj, hj276, rfl⟩ := corner q hqA hqB
  have hij : i ≠ j := by rintro rfl; exact hpq rfl
  obtain ⟨f, hf, rfl⟩ := mem_allFaces.mp hA
  obtain ⟨g, hg, rfl⟩ := mem_allFaces.mp hB
  have hif := tmem_of_facePoint hs hf hi276 hpA
  have hjf := tmem_of_facePoint hs hf hj276 hqA
  have hig := tmem_of_facePoint hs hg hi276 hpB
  have hjg := tmem_of_facePoint hs hg hj276 hqB
  have h1 := List.all_eq_true.mp tetraEdge_faces i hi
  have h1 := List.all_eq_true.mp h1 j hj
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hij
  have hfL : f ∈ solidFaces.filter (fun f => tmemB i f && tmemB j f) :=
    List.mem_filter.mpr ⟨hf, by simp [tmemB_iff, hif, hjf]⟩
  have hgL : g ∈ solidFaces.filter (fun f => tmemB i f && tmemB j f) :=
    List.mem_filter.mpr ⟨hg, by simp [tmemB_iff, hig, hjg]⟩
  have h2 := List.all_eq_true.mp h1 f hfL
  have h2 := List.all_eq_true.mp h2 g hgL
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h2
  rcases h2 with (h2 | h2) | h2
  · subst h2
    exact absurd (cells_disjoint hs hk hk' hAk hBk) hkk
  · exact Or.inl (List.mem_map.mpr ⟨(f, g), h2, rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨(g, f), h2, rfl⟩)

/-- `Reduction`: in a connected development of all faces, some cell is connected by itself
(restatement of `exists_connected_cell`). -/
theorem red_exists_connected_cell {s : ℝ} (hs : 0 < s) (φ : Finset E3 → E3 → E2)
    (hcon : IsConnected (allFaces s) φ) : ∃ k < 4, IsConnected (cellFaces k s) φ := by
  classical
  by_contra hno
  push Not at hno
  let Rk := fun (k : ℕ) (A B : Finset E3) => A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ Hinged φ A B
  let r := fun A B => ∃ k < 4, Rk k A B
  have hbad : ∀ i : Fin 4, ∃ X Y, X ∈ cellFaces i s ∧ Y ∈ cellFaces i s ∧
      ¬ ReflTransGen (Rk i) X Y := by
    intro i
    have := hno i i.isLt
    simp only [IsConnected, not_forall] at this
    obtain ⟨X, hX, Y, hY, h⟩ := this
    exact ⟨X, Y, hX, hY, h⟩
  choose X Y hX hY hXY using hbad
  have hT0 : X 0 ∈ allFaces s := cell_subset_all (by norm_num) (hX 0)
  let P := interList.map fun e => (faceSet s e.1, faceSet s e.2)
  have hV : ∀ Z ∈ (allFaces s : Set (Finset E3)),
      EqvGen (fun a b => r a b ∨ (a, b) ∈ P) Z (X 0) := by
    have conv : ∀ Z T, ReflTransGen (fun A B => A ∈ allFaces s ∧ B ∈ allFaces s ∧ Hinged φ A B)
        Z T → EqvGen (fun a b => r a b ∨ (a, b) ∈ P) Z T := by
      intro Z T h
      induction h with
      | refl => exact EqvGen.refl _
      | @tail B C _ hBC ih =>
        refine EqvGen.trans _ _ _ ih ?_
        rcases hinge_classify hs φ hBC.1 hBC.2.1 hBC.2.2 with h | h | h
        · exact EqvGen.rel _ _ (Or.inl h)
        · exact EqvGen.rel _ _ (Or.inr h)
        · exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr h))
    intro Z hZ
    exact conv Z (X 0) (hcon Z hZ (X 0) hT0)
  obtain ⟨S, hS, hSV⟩ := exists_reps (allFaces s : Set (Finset E3)) (X 0) P r hV
  have hP : P.length = 6 := by simp [P, interList]
  have Q : ∀ A B, EqvGen r A B → A = B ∨
      ∃ k < 4, A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ ReflTransGen (Rk k) A B := by
    intro A B h
    induction h with
    | rel a b h =>
      obtain ⟨k, hk, hab⟩ := h
      exact Or.inr ⟨k, hk, hab.1, hab.2.1, .single hab⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨k, hk, ha, hb, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hk, hb, ha, rtg_symm (fun _ _ h => ⟨h.2.1, h.1, hinged_symm h.2.2⟩) h⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨k, hk, ha, hb, h1⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨k', hk', hb', hc, h2⟩
        · exact Or.inr ⟨k, hk, ha, hb, h1⟩
        · obtain rfl := cells_disjoint hs hk hk' hb hb'
          exact Or.inr ⟨k, hk, ha, hc, h1.trans h2⟩
  let g : Fin 4 × Bool → Finset E3 := fun i => if i.2 then X i.1 else Y i.1
  have hg : ∀ i, g i ∈ cellFaces i.1 s := by
    rintro ⟨k, b⟩
    cases b
    · exact hY k
    · exact hX k
  choose w hwS hw using fun i => hSV (g i) (cell_subset_all i.1.isLt (hg i))
  have hinj : Function.Injective w := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ hij
    have h := EqvGen.trans _ _ _ (hw (k, b)) (EqvGen.symm _ _ (hij ▸ hw (k', b')))
    have hkk : k = k' := by
      rcases Q _ _ h with he | ⟨k'', hk'', h1, h2, -⟩
      · exact Fin.ext (cells_disjoint hs k.isLt k'.isLt (hg (k, b)) (he ▸ hg (k', b')))
      · exact Fin.ext ((cells_disjoint hs k.isLt hk'' (hg (k, b)) h1).trans
          (cells_disjoint hs hk'' k'.isLt h2 (hg (k', b'))))
    subst hkk
    have hR : ReflTransGen (Rk k) (g (k, b)) (g (k, b')) := by
      rcases Q _ _ h with he | ⟨k'', hk'', h1, h2, hR⟩
      · rw [he]
      · obtain rfl : (k : ℕ) = k'' := cells_disjoint hs k.isLt hk'' (hg (k, b)) h1
        exact hR
    cases b <;> cases b'
    · rfl
    · exact absurd (rtg_symm (fun _ _ h => ⟨h.2.1, h.1, hinged_symm h.2.2⟩) hR) (hXY k)
    · exact absurd hR (hXY k)
    · rfl
  have hcard := Finset.card_le_card_of_injOn w (s := Finset.univ) (t := S)
    (by intro i _; exact hwS i) hinj.injOn
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  omega

/-! ## Connected developments exist -/

theorem cell_conn {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : k < 4) :
    ∀ T ∈ cellFaces k s, ∀ T' ∈ cellFaces k s,
      ReflTransGen (fun A B => A ∈ cellFaces k s ∧ B ∈ cellFaces k s ∧ ShareEdge A B) T T' := by
  obtain ⟨h1, h2, h3, h4⟩ := tfOrder_ok
  exact conn_of_triples (fun u => solidPoint s (cellIndex k u)) 71
    (fun i j hi hj h => cellPoint_inj hs hk hi hj h) (cellFaceSet k s)
    (fun f x => mem_cellFaceSet) templateFaces tfOrder templateFaces_good h1 h2 h3 h4

/-- Restatement of `exists_connected_development_cell`. -/
theorem red_exists_connected_development_cell {s : ℝ} (hs : 0 < s) (k : ℕ) (hk : k < 4) :
    ∃ φ, IsDevelopment (cellFaces k s) φ ∧ IsConnected (cellFaces k s) φ := by
  obtain ⟨h1, h2, h3, h4⟩ := tfOrder_ok
  exact exists_dev_of_triples (fun u => solidPoint s (cellIndex k u)) 71
    (fun i j hi hj h => cellPoint_inj hs hk hi hj h) (cellFaceSet k s)
    (fun f x => mem_cellFaceSet) templateFaces tfOrder templateFaces_good h1 h2 h3 h4

theorem share_rows {s : ℝ} (hs : 0 < s) {k k' : ℕ} {a b : ℕ × ℕ × ℕ} {u v u' v' : ℕ}
    (hu : tmem u a) (hv : tmem v a) (hu' : tmem u' b) (hv' : tmem v' b)
    (e1 : cellIndex k u = cellIndex k' u') (e2 : cellIndex k v = cellIndex k' v')
    (hne : cellIndex k u ≠ cellIndex k v) (h1 : cellIndex k u < 276) (h2 : cellIndex k v < 276) :
    ShareEdge (cellFaceSet k s a) (cellFaceSet k' s b) := by
  refine ⟨solidPoint s (cellIndex k u), solidPoint s (cellIndex k v),
    fun e => hne (red_solidPoint_injOn hs h1 h2 e), point_mem_cellFaceSet hu, point_mem_cellFaceSet hv,
    ?_, ?_⟩
  · rw [e1]; exact point_mem_cellFaceSet hu'
  · rw [e2]; exact point_mem_cellFaceSet hv'

/-- Restatement of `exists_connected_development_all`. -/
theorem red_exists_connected_development_all {s : ℝ} (hs : 0 < s) :
    ∃ φ, IsDevelopment (allFaces s) φ ∧ IsConnected (allFaces s) φ := by
  apply exists_connected_development_of_adj
  · exact tri_of_triples (solidPoint s) 276 (fun i j hi hj h => red_solidPoint_injOn hs hi hj h)
      (faceSet s) (fun f x => mem_faceSet) solidFaces solidFaces_good
  · let R := fun A B => A ∈ allFaces s ∧ B ∈ allFaces s ∧ ShareEdge A B
    have lift : ∀ k < 4, ∀ T ∈ cellFaces k s, ∀ T' ∈ cellFaces k s, ReflTransGen R T T' :=
      fun k hk T hT T' hT' => ReflTransGen.mono
        (fun A B h => ⟨cell_subset_all hk h.1, cell_subset_all hk h.2.1, h.2.2⟩) T T'
        (cell_conn hs hk T hT T' hT')
    have m018 : ((0, 1, 8) : ℕ × ℕ × ℕ) ∈ templateFaces := by decide +kernel
    have m032 : ((0, 3, 2) : ℕ × ℕ × ℕ) ∈ templateFaces := by decide +kernel
    have m1212 : ((1, 2, 12) : ℕ × ℕ × ℕ) ∈ templateFaces := by decide +kernel
    let B0 := cellFaceSet 0 s (0, 1, 8)
    have hB0 : B0 ∈ cellFaces 0 s := cellFaceSet_mem m018
    have link : ∀ k < 4, ∃ C ∈ cellFaces k s, ReflTransGen R B0 C := by
      intro k hk
      interval_cases k
      · exact ⟨B0, hB0, .refl⟩
      · refine ⟨cellFaceSet 1 s (1, 2, 12), cellFaceSet_mem m1212,
          (lift 0 (by norm_num) B0 hB0 _ (cellFaceSet_mem m1212)).tail
            ⟨cell_subset_all (by norm_num) (cellFaceSet_mem m1212),
              cell_subset_all (by norm_num) (cellFaceSet_mem m1212), ?_⟩⟩
        exact share_rows hs (u := 1) (v := 2) (u' := 1) (v' := 2) (Or.inl rfl)
          (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · refine ⟨cellFaceSet 2 s (0, 1, 8), cellFaceSet_mem m018,
          ReflTransGen.single ⟨cell_subset_all (by norm_num) hB0,
              cell_subset_all (by norm_num) (cellFaceSet_mem m018), ?_⟩⟩
        exact share_rows hs (u := 0) (v := 1) (u' := 1) (v' := 0) (Or.inl rfl)
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · refine ⟨cellFaceSet 3 s (0, 1, 8), cellFaceSet_mem m018,
          (lift 0 (by norm_num) B0 hB0 _ (cellFaceSet_mem m032)).tail
            ⟨cell_subset_all (by norm_num) (cellFaceSet_mem m032),
              cell_subset_all (by norm_num) (cellFaceSet_mem m018), ?_⟩⟩
        exact share_rows hs (u := 0) (v := 2) (u' := 1) (v' := 0) (Or.inl rfl)
          (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide) (by decide)
          (by decide) (by decide) (by decide)
    have hall : ∀ T ∈ allFaces s, ReflTransGen R B0 T := by
      intro T hT
      obtain ⟨k, hk, hTk⟩ := mem_some_cell hT
      obtain ⟨C, hC, hBC⟩ := link k hk
      exact hBC.trans (lift k hk C hC T hTk)
    intro T hT T' hT'
    exact (rtg_symm (fun A B h => ⟨h.2.1, h.1, h.2.2.symm⟩) (hall T hT)).trans (hall T' hT')

end Reduction
end FlatDurer

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Internal statements for the bi-Lipschitz extension proof

This file defines propositions and notation only. No result is assumed or proved.
The public Challenge does not import this file. The intended proof files, names
and dependency order are specified in docs/Implementation.md.
-/

@[expose] public section

noncomputable section

namespace BiLipschitzExtension

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def Pair (L : ℝ) (f : X → Y) (x y : X) : Prop :=
  dist x y ≤ L * dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y

def BL (L : ℝ) (U : Set X) (f : X → Y) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Pair L f x y

def Close (e : ℝ) (U : Set X) (f g : X → Y) : Prop :=
  ∀ x ∈ U, dist (f x) (g x) ≤ e

def Coarse (H d : ℝ) (f : X → Y) : Prop :=
  ∀ x y, dist x y / H - d ≤ dist (f x) (f y) ∧
    dist (f x) (f y) ≤ H * dist x y + d

def Sep {ι : Type} (r : ℝ) (a : ι → X) : Prop :=
  ∀ i j, i ≠ j → r ≤ dist (a i) (a j)

variable {n : ℕ}

def cube (n : ℕ) (a : ℝ) : Set (E n) := {x | ∀ i, |x i| < a}

def shell (n : ℕ) (l h : ℝ) : Set (E n) :=
  {x | x ∈ cube n h ∧ ∃ i, l < |x i|}

def tube (b : ℝ) (S : Set (E n)) : Set (E n) :=
  {x | ∃ y ∈ S, x - y ∈ cube n b}

def BallImage (n : ℕ) : Prop :=
  ∀ (U : Set (E n)) (f : E n → E n) (L : ℝ), IsOpen U → 1 ≤ L → BL L U f →
    ∀ (x : E n) (r : ℝ), 0 < r → Metric.closedBall x r ⊆ U →
      Metric.ball (f x) (r / L) ⊆ f '' Metric.ball x r

def Fill (n : ℕ) : Prop :=
  ∀ (b L : ℝ), 0 < b → b < 1 / 4 → 1 ≤ L →
    ∃ e₀ K A : ℝ, 0 < e₀ ∧ 1 ≤ K ∧ 1 ≤ A ∧
      ∀ (e : ℝ) (g : E n → E n), 0 ≤ e → e ≤ e₀ →
        BL L (shell n (1-b) (1+b)) g → Close e (shell n (1-b) (1+b)) g id →
        ∃ G : E n → E n, BL K (cube n (1+b)) G ∧
          Close (A*e) (cube n (1+b)) G id ∧
          Set.EqOn G g (shell n (1-b/100) (1+b))

/-- The transverse dimension is m + 1. The last coordinate is the height. -/
def height {m : ℕ} (u : E (m+1)) : ℝ := u (Fin.last m)

def pole (m : ℕ) : E (m+1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)

def invBall {m : ℕ} (u : E (m+1)) : E (m+1) :=
  (2 / ‖u + pole m‖ ^ 2 : ℝ) • (u + pole m) - pole m

def tileFace {m : ℕ} (a : ℝ) (l : Fin m → ℤ) : Set (E (m+1)) :=
  {u | a ≤ height u ∧ height u ≤ 2*a ∧
    (∀ i : Fin m, a * l i ≤ u i.castSucc ∧ u i.castSucc ≤ a * (l i + (1 : ℝ))) ∧
    (height u = a ∨ height u = 2*a ∨
      ∃ i : Fin m, u i.castSucc = a * l i ∨ u i.castSucc = a * (l i + (1 : ℝ)))}

def halo (m : ℕ) (c : ℝ) : Set (E (m+1)) :=
  {u | ∃ (j : ℤ) (l : Fin m → ℤ),
    u ∈ tube (c * (2 : ℝ)^j) (tileFace ((2 : ℝ)^j) l)}

/-- Chart data needed by the lift. The ball radius and its image scale differently. -/
def Charts (m : ℕ) : Prop :=
  ∃ (P : E (m+1) → E (m+1)) (c b M : ℝ),
    0 < c ∧ c < 1/8 ∧ 0 < b ∧ b < 1/4 ∧ 1 ≤ M ∧
    Set.EqOn P invBall (Metric.ball (pole m) b) ∧
    (∀ u, 0 < height u → ‖P u‖ < 3/4) ∧
    ∀ u ∈ halo m c, 0 < height u ∧
      let g := fun v : E (m+1) => P (u + height u • v)
      BL M (Metric.closedBall 0 b) g ∧
        Metric.ball (P u) (b / M) ⊆ g '' Metric.closedBall 0 b

abbrev ProdE (m k : ℕ) := E (m+1) × E k

def cylinder (m k : ℕ) (a : ℝ) : Set (ProdE m k) :=
  Set.prod (Metric.ball 0 a) (cube k 1)

def ends (m k : ℕ) (ρ : ℝ) : Set (ProdE m k) :=
  {p | p ∈ cylinder m k 1 ∧ ∃ i, 1 - ρ < |p.2 i|}

def ProductCorrection (m k : ℕ) : Prop :=
  ∀ L ρ : ℝ, 1 ≤ L → 0 < ρ → ρ < 1 →
    ∃ α e₀ K A : ℝ, 0 < α ∧ α < 1 ∧ 0 < e₀ ∧ 1 ≤ K ∧ 1 ≤ A ∧
      ∀ (e : ℝ) (h : ProdE m k → ProdE m k), 0 ≤ e → e ≤ e₀ →
        BL L (cylinder m k 1) h → Close e (cylinder m k 1) h id →
        Set.EqOn h id (ends m k ρ) →
        ∃ V : ProdE m k ≃ₜ ProdE m k, BL K Set.univ V ∧ Close (A*e) Set.univ V id ∧
          Set.EqOn V id (cylinder m k 1)ᶜ ∧ Set.EqOn V h (cylinder m k α)

structure Face (n : ℕ) where
  base : Fin n → ℤ
  axes : Finset (Fin n)

def Face.carrier (F : Face n) : Set (E n) :=
  {x | ∀ i, if i ∈ F.axes then
      (F.base i : ℝ) ≤ x i ∧ x i ≤ (F.base i : ℝ) + 1
    else x i = (F.base i : ℝ)}

def Face.boundary (F : Face n) : Set (E n) :=
  {x | x ∈ F.carrier ∧ ∃ i ∈ F.axes,
    x i = (F.base i : ℝ) ∨ x i = (F.base i : ℝ) + 1}

def skel (n k : ℕ) : Set (E n) :=
  {x | ∃ F : Face n, F.axes.card = k ∧ x ∈ F.carrier}

/-- Only the boundary of a single face is needed by the infinite induction. -/
def BoundaryCorrection (n : ℕ) : Prop :=
  ∀ L η : ℝ, 1 ≤ L → 0 < η →
    ∃ b e₀ K A : ℝ, 0 < b ∧ b ≤ η ∧ 0 < e₀ ∧ 1 ≤ K ∧ 1 ≤ A ∧
      ∀ (F : Face n) (e : ℝ) (h : E n → E n), 0 ≤ e → e ≤ e₀ →
        BL L (tube η F.boundary) h → Close e (tube η F.boundary) h id →
        ∃ V : E n ≃ₜ E n, BL K Set.univ V ∧ Close (A*e) Set.univ V id ∧
          Set.EqOn V h (tube b F.boundary)

def Models (n : ℕ) : Prop :=
  ∀ H A e : ℝ, 1 ≤ H → 0 < A → 0 < e →
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (d : ℝ) (θ : E n → E n), 0 ≤ d → d ≤ d₀ →
      Coarse H d θ → ∀ x : E n, ∃ G : E n ≃ₜ E n,
        BL H Set.univ G ∧ Close e (Metric.closedBall x A) G θ

def OnSkeleton (n k : ℕ) : Prop :=
  ∀ H : ℝ, 1 ≤ H →
    ∃ b A J e₀ : ℝ, 0 < b ∧ b ≤ 1/8 ∧ 1 ≤ A ∧ 1 ≤ J ∧ 0 < e₀ ∧
      ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (d : ℝ) (θ : E n → E n), 0 ≤ d → d ≤ d₀ →
        Coarse H d θ → ∃ F : E n → E n, BL J (tube b (skel n k)) F ∧
          Close (A*e) (tube b (skel n k)) F θ

def Approximation (n : ℕ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ J A : ℝ, 1 ≤ J ∧ 1 ≤ A ∧
    ∀ (d : ℝ) (θ : E n → E n), 0 ≤ d → Coarse H d θ →
      ∃ P : E n ≃ₜ E n, BL J Set.univ P ∧ Close (A*d) Set.univ P θ

def Matching (n : ℕ) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (ι : Type) (a b : ι → E n) (s : ℝ), 0 < s → Sep s a → Sep s b →
      (∀ i, dist (a i) (b i) ≤ M*s) →
      ∃ J : E n ≃ₜ E n, BL K Set.univ J ∧ ∀ i, J (a i) = b i

end BiLipschitzExtension

end

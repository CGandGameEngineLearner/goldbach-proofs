import Mathlib

/-!
Faithful zero-sugar signature export for HeckeWeil Flats complexity stack:
finite tensor prices, Euclidean flatness, balance tails, stamp markets,
sound local forms, task deployment, scale parameters, feedback, speed,
diagonal, barrier, and trip APIs.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/Flats/{Spec,Goal,Balance,StampSpec,TaskSpec,
  Scale,FeedbackSpec,SpeedSpec,TripSpec}
- OAI/NumberTheory/HeckeWeil/Flats/Press/FeedbackAPI
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.Flats

open scoped Classical

/-- Bit vectors of length `n`. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Abstract finite tensor-price semimetric over site type `S`. -/
structure TensorPrice (S : Type*) where
  d : S → S → ℝ
  nonneg : ∀ x y : S, 0 ≤ d x y
  self_zero : ∀ x : S, d x x = 0
  symm : ∀ x y : S, d x y = d y x
  triangle : ∀ x y z : S, d x z ≤ d x y + d y z

/-- Existence of Euclidean tensor prices (Flats.Spec.API). -/
class FlatsSpecAPI : Prop where
  exists_price : ∀ k : ℕ, ∃ p : TensorPrice (EuclideanSpace ℝ (Fin k)), p.d = dist

/-- Two-tier tail balance condition for signed sums (Flats.Balance). -/
def Balance {α : Type*} [Fintype α] (L H M : ℕ) (lo hi : α → ℕ) (f : α → ℚ) : Prop :=
  (∀ x : α, lo x ≤ M ∧ hi x ≤ M) ∧
  (∑ x : α, if L ≤ lo x then |f x| else 0) ≤ (1 : ℚ) / (2 ^ L) ∧
  (∑ x : α, if lo x < L ∧ H ≤ hi x then |f x| else 0) ≤ (1 : ℚ) / (2 ^ H)

/-- Finite-dimensional Euclidean flatness predicate (Flats.Euc.Flat). -/
def EucFlat (k : ℕ) : Prop :=
  ∃ p : TensorPrice (EuclideanSpace ℝ (Fin k)), p.d = dist

/-- Dyadic-plus-divisible proximity predicate (Flats.Near). -/
def Near (m : ℕ) (a b : ℚ) : Prop :=
  |a - b| ≤ (1 : ℚ) / (2 ^ m)

/-- Scale parameter bundle for compression and diagonalization games (Flats.Scale). -/
structure Scale where
  k : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  E : ℕ
  J : ℕ
  T : ℕ
  H : ℕ
  s : ℕ
  h : ℕ
  hk : 1 ≤ k
  hp : 2 ≤ p
  hq : 1 ≤ q
  hr : 2 ≤ r
  hJ : 1 ≤ J
  hT : 1 ≤ T
  hH : 1 ≤ H

/-- Asymptotic largeness predicate over scales at dimension `k`. -/
def Large (k : ℕ) (P : Scale → Prop) : Prop :=
  ∃ N : ℕ, ∀ c : Scale, N ≤ c.p → c.k = k → P c

/-- Worker and exterior/scratch abstractions for scale `c` (Flats.FeedbackSpec). -/
abbrev Page (c : Scale) := Fin (2 * c.k)
abbrev Exterior (c : Scale) := Page c × Fin c.T → Bits c.q
abbrev Scratch (c : Scale) := Page c × Fin c.T → Bits c.q
abbrev Setting (c : Scale) := Bits c.q
abbrev Socket (c : Scale) := Page c × Fin c.T → Bits c.q
abbrev Worker (c : Scale) := Setting c × Socket c → ℚ

/-- A small controller plan driving a worker over exterior and scratch bits. -/
structure Plan (c : Scale) where
  bits : ℕ
  small : bits ≤ c.E
  eval : Worker c → Exterior c → ℚ

/-- A task family evaluable on exterior inputs (Flats.TaskSpec). -/
structure Tasks (c : Scale) where
  count : ℕ
  small : count ≤ c.E
  eval : Exterior c → ℚ

/-- Tag-bounded worker predicate (Flats.FeedbackSpec.Taggable). -/
def Taggable (c : Scale) (w : Worker c) : Prop :=
  ∀ s : Setting c, ∀ x : Socket c, |w (s, x)| ≤ (2 : ℚ) ^ c.h

/-- Prepared signed network for feedback compression (Flats.FeedbackSpec.Prepared). -/
structure Prepared (c : Scale) where
  rows : ℕ
  small : rows ≤ c.E
  eval : Exterior c → ℚ

/-- Fast low-cost controller representation (Flats.SpeedSpec.Fast). -/
structure Fast (c : Scale) where
  bits : ℕ
  small : bits ≤ c.T
  eval : (Fin c.T → Setting c × Socket c) → ℚ

/-- Rail endpoint pair indexed by dimension `k` (Flats.TripSpec). -/
abbrev Tip (k : ℕ) := Bool × Fin k

def returnRail {k : ℕ} {A : Type} (x : Tip k → A) : ℚ :=
  if ∀ i : Fin k, x (false, i) = x (true, i) then 1 else 0

/-- Ambient Euclidean point in dimension `k` (Flats.Paid). -/
abbrev Point (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- View of a finite input space over Euclidean sites (Flats.Paid). -/
structure EView (S X : Type) where
  supp : Finset S
  rel : S → X → X → Prop

def EView.atom {S : Type} (p : S) (Y : Type) : EView S Y where
  supp := {p}
  rel a x y := a = p → x = y

def EView.prod {S X Y : Type} [DecidableEq S] (V : EView S X) (W : EView S Y) :
    EView S (X × Y) where
  supp := V.supp ∪ W.supp
  rel a p q := V.rel a p.1 q.1 ∧ W.rel a p.2 q.2

def EView.pi {S I : Type} [Fintype I] [DecidableEq S] {Y : I → Type} (V : ∀ i, EView S (Y i)) :
    EView S (∀ i, Y i) where
  supp := Finset.univ.biUnion fun i => (V i).supp
  rel a x y := ∀ i : I, (V i).rel a (x i) (y i)

def EView.Has {S X R : Type} (V : EView S X) (p : S) (f : X → R) : Prop :=
  ∀ x y : X, V.rel p x y → f x = f y

def EView.comap {S X Y : Type} (V : EView S X) (s : Y → X) : EView S Y where
  supp := V.supp
  rel a y₁ y₂ := V.rel a (s y₁) (s y₂)

def EView.le {S X : Type} (V W : EView S X) : Prop :=
  V.supp ⊆ W.supp ∧ ∀ a ∈ V.supp, ∀ x y, W.rel a x y → V.rel a x y

def EView.map {S X : Type} (f : S → S) (V : EView S X) : EView S X where
  supp := V.supp.image f
  rel a x y := ∀ b ∈ V.supp, f b = a → V.rel b x y

def joint {k : ℕ} (p q : Point k) (Y : Type) : EView (Point k) Y where
  supp := {p, q}
  rel a x y := (a = p ∨ a = q) → x = y

/-- Inductive paid-circuit cost over Euclidean views (Flats.Paid). -/
inductive Paid {k : ℕ} : ∀ {X : Type} [Finite X], EView (Point k) X → (X → ℚ) → ℝ → Prop
  | mono {X : Type} [Finite X] {V : EView (Point k) X} {f : X → ℚ} {a b : ℝ} :
      Paid V f a → a ≤ b → Paid V f b
  | zero {X : Type} [Finite X] {V : EView (Point k) X} {a : ℝ} :
      Paid V (fun _ => 0) a
  | here {X : Type} [Finite X] {V : EView (Point k) X} {f : X → ℚ} (p : Point k) :
      V.Has p f → Paid V f 0
  | mul {X : Type} [Finite X] {V : EView (Point k) X} {f g : X → ℚ} {a b : ℝ} :
      Paid V f a → Paid V g b → Paid V (fun x => f x * g x) (a + b)
  | pull {X Y : Type} [Finite X] [Finite Y] {V : EView (Point k) X} {W : EView (Point k) Y}
      {f : X → ℚ} {a : ℝ} : Paid V f a → ∀ (s : Y → X), (V.comap s).le W → Paid W (fun y => f (s y)) a
  | wires {X I : Type} [Finite X] [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
      {V : EView (Point k) X} {f : X × (∀ i, Y i) → ℚ} {a : ℝ} (p q : I → Point k) :
      Paid (V.prod (EView.pi fun i => joint (p i) (q i) (Y i))) f a →
      Paid V (fun x => ∑ y, f (x, y)) (a + ∑ i, dist (p i) (q i) * Nat.clog 2 (Nat.card (Y i)))
  | mix {X I : Type} [Finite X] [Fintype I] {V : EView (Point k) X} {a : ℝ}
      (f : I → X → ℚ) : (∀ i, Paid V (f i) a) → ∀ (p : Point k) (r : ℝ), 0 ≤ r →
      (∀ q ∈ V.supp, dist q p ≤ r) →
      Paid V (fun x => ∑ i, f i x) (a + (8 * (k : ℝ) * r) * Nat.clog 2 (Nat.card I))
  | place {X : Type} [Finite X] {V : EView (Point k) X} {f : X → ℚ} {a : ℝ} :
      Paid V f a → ∀ (p : Point k) (r : ℝ), 0 < r →
      Paid (V.map (fun x => r • x + p)) f (r * a)

/-- Pole endpoints for Euclidean return-rail views (Flats.TripSpec). -/
def pole {k : ℕ} (t : Tip k) : Point k :=
  EuclideanSpace.single t.2 (if t.1 then (1 : ℝ) else -1)

def railView (k : ℕ) (A : Type) : EView (Point k) (Tip k → A) :=
  EView.pi fun t => EView.atom (pole t) A

/-- Scale-level Deploy goal (Flats.TaskSpec.Deploy). -/
def Deploy (c : Scale) : Prop :=
  ∃ w : Worker c, Taggable c w ∧
    ∀ t : Tasks c, ∃ p : Plan c, ∀ x : Exterior c, t.eval x = p.eval w x

/-- Scale-level Feedback goal (Flats.FeedbackSpec.Feedback). -/
def Feedback (c : Scale) : Prop :=
  ∃ w : Worker c, Taggable c w ∧
    ∀ g : Prepared c, ∃ p : Plan c,
      ∀ x : Exterior c, Near (10 * c.r * c.E) (g.eval x) (p.eval w x)

/-- Scale-level Speed goal (Flats.TripSpec.Speed). -/
def Speed (c : Scale) : Prop :=
  ∀ w : Worker c, Taggable c w →
    ∃ (f : Fast c) (d : (Fin c.T → Setting c × Socket c) → ℚ),
      (∀ x, Near (c.r ^ 5 * c.E) (∏ t : Fin c.T, w (x t)) (f.eval x + d x)) ∧
      (∀ x, |d x| ≤ (2 : ℚ) ^ (c.E * c.s))

/-- Scale-level Trip goal (Flats.TripSpec.Trip). -/
def Trip (c : Scale) : Prop :=
  ∃ n ≤ c.E, c.E ≤ n + c.E / (c.r + 1) ∧
  ∃ (A : Type) (_ : Finite A), Nat.card A = 2 ^ n ∧
  ∃ d : (Tip c.k → A) → ℚ,
    (∀ x, Near (c.r * c.E) (returnRail x) (d x)) ∧
    (∀ x, |d x| ≤ (2 : ℚ) ^ (c.E * c.s)) ∧
    Paid (railView c.k A) d ((2 * c.k * c.E : ℝ) - (c.E : ℝ) / (c.r : ℝ) ^ 2)

/-- Deployment API at large parameters (Flats.TaskSpec.DeployAPI). -/
class DeployAPI : Prop where
  large : ∀ k : ℕ, Large k Deploy

/-- Feedback API from compressor and task deployment (Flats.Press.FeedbackAPI). -/
class FeedbackAPI : Prop where
  feedback : ∀ k : ℕ, 1 ≤ k → ¬ EucFlat (k + 1) → Large k Feedback

/-- Speed API (Flats.Goal.SpeedAPI). -/
class SpeedAPI : Prop where
  speed : ∀ k : ℕ, 2 ≤ k → ¬ EucFlat (k + 1) → Large k Speed

/-- Diagonal API (Flats.Goal.DiagonalAPI). -/
class DiagonalAPI : Prop where
  diagonal : ∀ k : ℕ, 2 ≤ k →
    Large k (fun c => Feedback c → Speed c → Trip c)

/-- Barrier API (Flats.Goal.BarrierAPI). -/
class BarrierAPI : Prop where
  barrier : ∀ k : ℕ, 2 ≤ k → EucFlat k → Large k (fun c => ¬ Trip c)

/-! ## Stamp Markets and Sound Local Forms (Flats.StampSpec) -/

namespace Stamp

structure Market where
  S : Type
  A : Type
  finS : Fintype S
  finA : Fintype A
  edge : A → Bool → S
  cost : A → ℚ
  nn : ∀ a : A, 0 ≤ cost a
  size :
    letI := finS
    2 ≤ Fintype.card S
  connected : ∀ P : S → Prop,
    (∀ a : A, 0 < cost a → (P (edge a false) ↔ P (edge a true))) →
    ∀ x y : S, P x → P y
  ε : ℚ
  pos : 0 < ε

structure Request (S D : Type) where
  edge : D → Bool → S
  width : D → ℕ
  mark : ℕ

def Request.mass {S D : Type} [Fintype D] (r : Request S D) : ℕ :=
  (∑ i : D, r.width i) + r.mark

abbrev Pins {D : Type} (w : D → ℕ) := ∀ i : D, Bool → Bits (w i)

def ask {D : Type} {w : D → ℕ} (x : Pins w) : ℚ :=
  if ∀ i : D, x i false = x i true then 1 else 0

def distOn {S : Type} (p : TensorPrice S) (e : Bool → S) : ℝ :=
  p.d (e false) (e true)

def Quote (M : Market) {D : Type} [Fintype D] (r : Request M.S D) (z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ (p : TensorPrice M.S) (y : ℝ), 0 ≤ y →
    (∀ a : M.A, 0 < M.cost a → distOn p (M.edge a) ≤ M.cost a) →
    (∀ a : M.A, M.cost a = 0 → distOn p (M.edge a) ≤ y) →
    (∑ i : D, (r.width i : ℝ) * distOn p (r.edge i)) ≤ z + (r.mark : ℝ) * y

structure Key (A : Type) (w b : ℕ) where
  width : A → Fin (w + 1)
  exponent : ℤ
  exp_bound : |exponent| ≤ (b : ℤ)
  lo : Fin (b + 1)
  hi : Fin (b + 1)

def pad {A : Type} {w b : ℕ} {k : Key A w b} (y : ∀ a : A, Bits (k.width a).val) :
    A → Bits w :=
  fun a i => if h : i.val < (k.width a).val then y a ⟨i.val, h⟩ else false

structure Form (S A : Type) {D : Type} (d : D → ℕ) (w b : ℕ) where
  valid : Key A w b → Prop
  sign : S → Key A w b → Pins d → (A → Bits w) → SignType

def Form.ticket {S A D : Type} [Fintype S] [Fintype A] {d : D → ℕ} {w b : ℕ}
    (F : Form S A d w b) (k : Key A w b) (x : Pins d) : ℚ :=
  (2 : ℚ) ^ k.exponent *
    ∑ y : (∀ a : A, Bits (k.width a).val),
      ∏ s : S, (F.sign s k x (pad y) : ℚ)

def marked (M : Market) {w b : ℕ} (k : Key M.A w b) : ℕ :=
  letI := M.finA
  ∑ a : M.A, if M.cost a = 0 then (k.width a).val else 0

def charges (M : Market) {w b : ℕ} (k : Key M.A w b) : ℝ :=
  letI := M.finA
  ∑ a : M.A, ((k.width a).val : ℝ) * (M.cost a : ℝ)

structure Sound (M : Market) {D : Type} [Fintype D] (r : Request M.S D)
    (N L H B w b : ℕ) (F : Form M.S M.A r.width w b) : Prop where
  widths : ∀ k : Key M.A w b, F.valid k →
    letI := M.finA
    (∑ a : M.A, (k.width a).val) ≤ N * r.mass
  mark : ∀ k : Key M.A w b, F.valid k → marked M k ≤ r.mark
  price : ∀ k : Key M.A w b, F.valid k → ∀ z : ℝ, Quote M r z →
    charges M k ≤ z + (M.ε : ℝ) * r.mass + (N : ℝ) * ((k.lo.val : ℝ) + (k.hi.val : ℝ)) + (B : ℝ)
  total : ∀ x : Pins r.width,
    letI := M.finS
    letI := M.finA
    (∑ᶠ k : Key M.A w b, if F.valid k then F.ticket k x else 0) = ask x

def Offers (M : Market) (D : Type) [Fintype D] (N L H B : ℕ) : Prop :=
  ∀ (r : Request M.S D) (w b : ℕ),
    N * r.mass ≤ w → B * r.mass ≤ b →
    ∃ F : Form M.S M.A r.width w b, Sound M r N L H B w b F

/-- Stamp market realization API (Flats.Stamp.API). -/
class API : Prop where
  stamps : ∀ M : Market, ∃ N : ℕ, 0 < N ∧
    ∀ (D : Type) [Fintype D] (L H : ℕ), 0 < L → 0 < H →
      ∃ B : ℕ, 0 < B ∧ Offers M D N L H B

end Stamp

end Conjectures.Bsd.HwCoreMega.Flats

import Mathlib

/-! Exact labeled pairs using supports. A positive message on two
points can add one more. An edge records the need for an alternative
message when the third point is a sampled negative. -/

namespace PairBall

variable {X : Type} [DecidableEq X]

def Thin (H : Set (Finset X)) : Prop :=
  ∀ S ∈ H, S.card ≤ 3

def Miss (H : Set (Finset X)) : Prop :=
  ∀ T : Finset X, T.card = 3 → ∃ A : Finset X, A ⊆ T ∧ ∀ R ∈ H, R ∩ T ≠ A

/-- Local realizability checks at most three observations. -/
def Local (H : Set (Finset X)) (P : Finset X) (N : Set X) : Prop :=
  ∀ p n : Finset X, p ⊆ P → (↑n : Set X) ⊆ N → p.card + n.card ≤ 3 →
    ∃ R ∈ H, p ⊆ R ∧ Disjoint n R

/-- Positive and negative parts of a key. No finiteness of N is required. -/
def Key (P : Finset X) (N : Set X) (p n : Finset X) : Prop :=
  p ⊆ P ∧ (↑n : Set X) ⊆ N ∧ p.card + n.card = 2

def Covers (H : Set (Finset X)) : Prop :=
  ∃ g : Finset X → Finset X → Set X, ∀ (P : Finset X) (N : Set X),
    P.card ≤ 3 → Local H P N → (∃ p n, Key P N p n) →
    ∃ p n, Key P N p n ∧ (↑P : Set X) ⊆ g p n ∧ Disjoint N (g p n)

/-- The last field records the witnesses obtained by preferring private pairs. -/
structure Plan (H : Set (Finset X)) where
  pp : Finset X → Finset X
  predict : ∀ e : Finset X, e.card = 2 →
    pp e = e ∨ (pp e ∈ H ∧ (pp e).card = 3 ∧ e ⊆ pp e)
  read : ∀ S ∈ H, S.card = 3 → ∃ e : Finset X, e ⊆ S ∧ e.card = 2 ∧ pp e = S
  residual : ∀ e : Finset X, e.card = 2 → (pp e).card = 3 →
    (∃ R ∈ H, e ⊆ R ∧ R ≠ pp e) →
    ∀ f : Finset X, f ⊆ pp e → f.card = 2 → ∃ R ∈ H, f ⊆ R ∧ R ≠ pp e

variable {H : Set (Finset X)}

def Forces (H : Set (Finset X)) (z x y : X) : Prop :=
  ∀ R ∈ H, z ∉ R → x ∈ R → y ∈ R

structure Edge (D : Plan H) (z x y : X) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  expand : D.pp {x,y} = {x,y,z}
  witness : ∃ R ∈ H, z ∉ R ∧ x ∈ R ∧ y ∈ R

def Cover (H : Set (Finset X)) (z x y : X) : Prop :=
  ∀ R ∈ H, z ∉ R → x ∈ R ∨ y ∈ R

def Behind (H : Set (Finset X)) (z x y : X) : Prop :=
  ∀ R ∈ H, z ∈ R → x ∈ R ∨ y ∈ R

/-- A request not handled directly by taking an intersection. -/
structure Request (D : Plan H) (z x y : X) : Prop extends Edge D z x y where
  free : ¬ Forces H z x y
  other : ¬ Forces H z y x

def Protected (D : Plan H) (z x : X) : Prop :=
  ∃ y, Edge D z x y ∧ Forces H z x y

/-- M x y means that sending x positive with z negative adds y. -/
structure Repairs (D : Plan H) (z : X) (M : X → X → Prop) : Prop where
  sound : ∀ x y, M x y → Request D z x y
  complete : ∀ x y, Request D z x y → M x y ∨ M y x
  unique : ∀ x y w, M x y → M x w → y = w
  protect : ∀ x y, M x y → Protected D z x → Cover H z x y

end PairBall

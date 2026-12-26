import Mathlib

/-!
Maximum cut and reserved edges. Based on the arguments of Deng and Yu,
arXiv 2612.08507, Lemmas 3.1 and 3.2.
-/
namespace WAM

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

structure CutWitness (G : SimpleGraph V) [DecidableRel G.Adj] where
  X : Finset V
  Y : Finset V
  disjoint : Disjoint X Y
  cover : X ∪ Y = univ
  m : X → Y
  inj : Function.Injective m
  adj : ∀ x : X, G.Adj x (m x)
  four : ∀ y : Y, 4 ≤ (univ.filter (fun x : X => G.Adj x y)).card

variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace CutWitness

variable (C : CutWitness G)

def dx (x : C.X) : ℕ := (univ.filter (fun y : C.Y => G.Adj x y)).card
def dy (y : C.Y) : ℕ := (univ.filter (fun x : C.X => G.Adj x y)).card

def allCross : Prop :=
  ∀ u v : V, G.Adj u v → (u ∈ C.X ↔ v ∈ C.Y)

def designateOk (p : Option C.X) : Prop :=
  p ≠ none → C.allCross ∧ Function.Surjective C.m

def dt (f : C.Y → C.X) (x : C.X) : ℕ :=
  (univ.filter (fun y : C.Y => f y = x)).card

def dj (a b : C.Y → C.X) (x : C.X) : ℕ :=
  (univ.filter (fun y : C.Y => a y = x ∨ b y = x)).card

def rem (f a b : C.Y → C.X) (x : C.X) : Finset C.Y :=
  univ.filter (fun y : C.Y => G.Adj x y ∧ f y ≠ x ∧ a y ≠ x ∧ b y ≠ x)

structure Reserved (p : Option C.X) where
  f : C.Y → C.X
  a : C.Y → C.X
  b : C.Y → C.X
  matched : ∀ x, f (C.m x) = x
  adjf : ∀ y, G.Adj (f y) y
  adja : ∀ y, G.Adj (a y) y
  adjb : ∀ y, G.Adj (b y) y
  af : ∀ y, a y ≠ f y
  bf : ∀ y, b y ≠ f y
  ab : ∀ y, a y ≠ b y
  ap : ∀ y, p ≠ some (a y)
  bp : ∀ y, p ≠ some (b y)
  tbound : ∀ x, C.dt f x ≤ 1 + (C.dx x + 2) / 4
  jbound : ∀ x, C.dj a b x ≤ G.degree (x : V) - 3
  iso : p = none → ∀ x, C.dj a b x = 0 →
    ((C.rem f a b x).filter (fun y => C.dy y ≤ 5)).card ≤ 1
  low : p = none → ∀ x, C.dj a b x ≤ 2 →
    ((C.rem f a b x).filter (fun y => C.dy y = 4)).card ≤ 2

end CutWitness
end WAM

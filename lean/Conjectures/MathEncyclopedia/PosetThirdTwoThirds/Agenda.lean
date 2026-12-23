import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.Rules

/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

namespace Balance.Packet

inductive Move where
| fork
| split (a : ℕ)
| force
| done (g : Goal) (w : Witness)

def requireCode (g : Goal) (a : ℕ) : Goal :=
  ⟨g.n,g.p,g.f,Nat.lor g.must (indexBit a)⟩

def forbidCode (g : Goal) (a : ℕ) : Goal :=
  ⟨g.n,g.p,Nat.lor g.f (indexBit a),g.must⟩

def removeCode (m a : ℕ) := bif has m a then Nat.xor m (indexBit a) else m

def extend (g : Goal) (a : ℕ) : Goal :=
  ⟨Nat.add g.n 1,Nat.add g.p (Nat.shiftLeft a (Nat.mul 12 g.n)),g.f,removeCode g.must a⟩

def allowed (g : Goal) : List ℕ → List Goal
| [] => []
| a::s => bif has g.f a then allowed g s else extend g a :: allowed g s

def choicesOf (g : Goal) := allowed g (ideals g.n g.p)
def firstGoal : Goal := ⟨1,0,0,1⟩
def childGoal : Goal := ⟨3,16777216,1,0⟩

def same (a b : Goal) : Bool :=
  Nat.beq a.n b.n && Nat.beq a.p b.p && Nat.beq a.f b.f && Nat.beq a.must b.must

def sameList : List Goal → List Goal → Bool
| [], [] => true
| a::s, b::t => same a b && sameList s t
| _, _ => false

def walk (target : List Goal) : List Move → List Goal → Bool
| [], tasks => sameList tasks target
| _::_, [] => false
| .fork::l, g::s => Nat.blt g.n 11 && walk target l (choicesOf g ++ s)
| .split a::l, g::s => walk target l (requireCode g a :: forbidCode g a :: s)
| .force::l, g::s => same g childGoal && walk target l (requireCode g 1 :: s)
| .done h _::l, g::s => same g h && walk target l s

def verified : List Move → Bool
| [] => true
| .done g w::l => confirm g w && verified l
| _::l => verified l

inductive Route : List Goal → List Goal → Prop where
| batch {s t : List Goal} (l : List Move) (path : walk t l s = true) (valid : verified l = true) : Route s t
| chain {s t u : List Goal} (a : Route s t) (b : Route t u) : Route s u

end Balance.Packet

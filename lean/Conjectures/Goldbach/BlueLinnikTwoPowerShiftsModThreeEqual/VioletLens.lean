import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletGate
-- SPDX-License-Identifier: Apache-2.0

namespace Linnik2.VioletLedger
noncomputable section


namespace Narrow
def eight : Den := ⟨8,by decide⟩
def fourteen : Den := ⟨14,by decide⟩
def five : Den := ⟨5,by decide⟩
def one : Den := ⟨1,by decide⟩

structure Factors where
  a : Den
  b : Den
  c : Den

def Factors.atIndex (f : Factors) : Nat → Den
  | 0 => f.a
  | 2 | 6 | 7 | 8 => f.b
  | 3 | 4 | 5 => f.c
  | 9 => d20
  | _ => one

def light : Factors := ⟨eight,d20,d4⟩
def medium : Factors := ⟨d6s,fourteen,d3⟩
def broad : Factors := ⟨five,eight,d2⟩

def select (m : Nat) : Factors :=
  if m ≤ 300000 then light else if m ≤ 480000 then medium else broad

def atoms (f : Factors) (i : Nat) : Poly :=
  if i < 10 then (Form.inv (f.atIndex i)*Form.id i).compile Band.atoms 0 else Band.atoms i
def axis (f : Factors) (p q : Plot) (i : Nat) : Poly :=
  (Band.chart .second p q i).compile (atoms f) 0

def book (n : Nat) (p q : Plot) : Stock :=
  ((twin .second p q).extend [-(bandCost-dec n)]).stock (axis (select n) p q)

end Narrow
end
end Linnik2.VioletLedger

import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.Packet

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

structure Goal where
  n : ℕ
  p : ℕ
  f : ℕ
  must : ℕ

def indexBit (n : ℕ) := Nat.shiftLeft 1 n
def has (m i : ℕ) := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1
def row (p i : ℕ) := Nat.land (Nat.shiftRight p (Nat.mul 12 i)) 4095

def raiseMask (p b : ℕ) : ℕ → ℕ
| 0 => 0
| i+1 => Nat.add (raiseMask p b i) (bif holds b (row p i) then indexBit i else 0)

def innerCount (p a b : ℕ) : ℕ → ℕ
| 0 => 0
| i+1 => Nat.add (innerCount p a b i) (bif has a i && holds b (row p i) then 1 else 0)

def weightOf (a : ℕ) : ℕ → ℕ
| 0 => 0
| i+1 => Nat.add (weightOf a i) (bif has a i then 1 else 0)

def isolated (p : ℕ) : ℕ → Bool
| 0 => true
| i+1 => isolated p i && (Nat.ble i 1 || !Nat.beq (row p i) 0)

inductive Kind where
| inv | spread | high | mild | two | nest | both | late | lft | rgt | gap | five

def rule : ℕ → Kind
| 0 => .inv
| 1 => .spread
| 2 => .high
| 3 => .mild
| 4 => .two
| 5 => .nest
| 6 => .both
| 7 => .late
| 8 => .lft
| 9 => .rgt
| 10 => .gap
| _ => .five

def pairOK (g : Goal) (i j : ℕ) :=
  Nat.blt i j && Nat.blt j g.n && !has (row g.p j) i

def validKind (g : Goal) (k : Kind) (i j : ℕ) : Bool :=
  Nat.blt i g.n && match k with
    | .spread => !Nat.beq (raiseMask g.p (indexBit i) g.n) 0
    | .high => true
    | .mild => has g.must 0
    | .two => Nat.beq i 0 && Nat.ble 2 g.n && has g.f 0 && Nat.beq (row g.p 1) 0 && isolated g.p g.n
    | .nest => pairOK g i j && holds (row g.p j) (row g.p i)
    | .late => has g.must j && Nat.blt j (indexBit (Nat.sub g.n 1)) &&
        Nat.ble (Nat.add (weightOf j g.n) 3) (Nat.add i 1)
    | _ => pairOK g i j

namespace Score
def start (c : ℤ) : Score := ⟨c,[],[],[]⟩
def miss (a : ℕ) (c : ℤ) : Score := ⟨0,[.miss a c],[],[]⟩
def clear (a : ℕ) (c : ℤ) : Score := ⟨0,[.clear a c],[],[]⟩
def turnAt (i j : ℕ) (c : ℤ) : Score := ⟨0,[],[⟨indexBit j,indexBit i,c⟩],[]⟩
def penaltyAt (j w : ℕ) : Score := ⟨0,[],[],[⟨j,w⟩]⟩
def plus (x y : Score) : Score :=
  ⟨Int.add x.const y.const,x.rate ++ y.rate,x.turn ++ y.turn,x.late ++ y.late⟩
def mark (i : ℕ) (c : ℤ) := miss (indexBit i) c
end Score

def amount (w a : ℕ) := Int.ofNat (Nat.mul w a)
def mildPrice (i : ℕ) := Nat.add (Nat.mul (Nat.add i 1) 40000000) 121896000
def tallPrice (i : ℕ) := Nat.add (Nat.mul (Nat.add i 1) 54690000) 92316720
def gapPrice (d : ℕ) := bif Nat.ble d 2 then Nat.mul d 36460000 else Nat.sub (Nat.mul d 41017500) 9115000

open Score
def ticket (g : Goal) (k : Kind) (i j w : ℕ) : Score :=
  let h := amount w 54690000
  let a := row g.p i
  let b := row g.p j
  match k with
  | .inv => plus (start (-h)) (turnAt i j (amount w 164070000))
  | .spread => plus (mark i (amount w 109380000))
      (plus (miss a (-h)) (clear (raiseMask g.p (indexBit i) g.n) (-h)))
  | .high => plus (mark i h) (start (-amount w (tallPrice i)))
  | .mild => plus (mark i h) (start (-amount w (mildPrice i)))
  | .two => plus (mark i h) (start (-amount w 82035000))
  | .nest =>
      let e := innerCount g.p a b i
      plus (start (amount w (Nat.add 18230000 (Nat.mul 13672500 e))))
        (plus (mark i (amount w 68362500)) (plus (mark j (-h)) (miss b (-amount w 13672500))))
  | .both =>
      let q := -amount w 4019715
      plus (start (amount w 21165030)) (plus (mark i (amount w 58709715))
        (plus (mark j (-amount w 50670285)) (plus (miss a q) (miss b q))))
  | .late =>
      let d := Nat.sub (Nat.add i 1) (weightOf j g.n)
      let e := Nat.mul (Nat.mul w 45575000) (Nat.add d 3)
      plus (mark i h) (plus (miss j (-amount w 14690000))
        (plus (start (-amount w (mildPrice i))) (penaltyAt j e)))
  | .lft => plus (start (amount w 24774570)) (plus (mark i (amount w 59819922))
      (plus (mark j (-h)) (miss a (-amount w 5129922))))
  | .rgt => plus (start (amount w 24774570)) (plus (mark i h)
      (plus (mark j (-amount w 49560078)) (miss b (-amount w 5129922))))
  | .gap => plus (start (amount w (gapPrice (Nat.sub j i)))) (plus (mark i h) (mark j (-h)))
  | .five => plus (start (amount w 127610000)) (plus (mark i h)
      (plus (mark j (-h)) (turnAt i j (-amount w 273450000))))

def badge (q : ℕ) := rule (Nat.land q 15)
def oneIdx (q : ℕ) := Nat.land (Nat.shiftRight q 4) 15
def twoIdx (q : ℕ) := Nat.land (Nat.shiftRight q 8) 31
def multiplier (q : ℕ) := Nat.land (Nat.shiftRight q 13) 4294967295
def unroll (q : ℕ) := Nat.shiftRight q 45

def inspectAll (g : Goal) : ℕ → ℕ → Bool
| 0, _ => true
| n+1, q => validKind g (badge q) (oneIdx q) (twoIdx q) && inspectAll g n (unroll q)

def bundle (g : Goal) : ℕ → ℕ → Score
| 0, _ => start 0
| n+1, q => plus (ticket g (badge q) (oneIdx q) (twoIdx q) (multiplier q)) (bundle g n (unroll q))

structure Witness where
  size : ℕ
  terms : ℕ
  hints : ℕ
  depth : ℕ
  trace : ℕ

def confirm (g : Goal) (w : Witness) :=
  inspectAll g w.size w.terms &&
    check g.n g.p g.f w.hints w.depth w.trace (bundle g w.size w.terms)

end Balance.Packet

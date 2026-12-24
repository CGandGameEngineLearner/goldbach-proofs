import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.R8Tree
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-
MIT License

Copyright (c) 2026 Anders Houlberg
Copyright (c) 2026 Chucheng Xiang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: Houlberg–Xiang v1.0.1, commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
Basis/certificate adaptations attributed to Chucheng Xiang, CC-BY-4.0:
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
https://creativecommons.org/licenses/by/4.0/ . No endorsement.
Full provenance and port modification disclosure in the entry theorem.
-/

namespace HknPort.CH96a

 
structure SVal where
  pos : Nat
  neg : Nat
  deriving DecidableEq

namespace SVal

def zero : SVal := ⟨0, 0⟩
def ofPos (n : Nat) : SVal := ⟨n, 0⟩
def ofNeg (n : Nat) : SVal := ⟨0, n⟩
def add (a b : SVal) : SVal := ⟨a.pos + b.pos, a.neg + b.neg⟩
def sub (a b : SVal) : SVal := ⟨a.pos + b.neg, a.neg + b.pos⟩
def scale (k : Nat) (a : SVal) : SVal := ⟨k * a.pos, k * a.neg⟩
def neg' (a : SVal) : SVal := ⟨a.neg, a.pos⟩

def toInt (a : SVal) : ℤ := (a.pos : ℤ) - (a.neg : ℤ)

@[simp] theorem toInt_zero : zero.toInt = 0 := by simp [toInt, zero]
@[simp] theorem toInt_ofPos (n : Nat) : (ofPos n).toInt = (n : ℤ) := by simp [toInt, ofPos]
@[simp] theorem toInt_ofNeg (n : Nat) : (ofNeg n).toInt = -(n : ℤ) := by simp [toInt, ofNeg]
@[simp] theorem toInt_add (a b : SVal) : (a.add b).toInt = a.toInt + b.toInt := by
  simp only [toInt, add, Nat.cast_add]; omega
@[simp] theorem toInt_sub (a b : SVal) : (a.sub b).toInt = a.toInt - b.toInt := by
  simp only [toInt, sub, Nat.cast_add]; omega
@[simp] theorem toInt_scale (k : Nat) (a : SVal) : (a.scale k).toInt = (k : ℤ) * a.toInt := by
  simp only [toInt, scale, Nat.cast_mul]; ring
@[simp] theorem toInt_neg' (a : SVal) : a.neg'.toInt = -a.toInt := by
  simp only [toInt, neg']; omega

end SVal

 
structure ABVal where
  ap : Nat
  an : Nat
  bp : Nat
  bn : Nat
  deriving DecidableEq

namespace ABVal

def zero : ABVal := ⟨0, 0, 0, 0⟩
def add (x y : ABVal) : ABVal :=
  ⟨x.ap + y.ap, x.an + y.an, x.bp + y.bp, x.bn + y.bn⟩
def addA (x : ABVal) (a : SVal) : ABVal :=
  ⟨x.ap + a.pos, x.an + a.neg, x.bp, x.bn⟩
def addB (x : ABVal) (b : SVal) : ABVal :=
  ⟨x.ap, x.an, x.bp + b.pos, x.bn + b.neg⟩
def addApos (x : ABVal) (v : Nat) : ABVal := ⟨x.ap + v, x.an, x.bp, x.bn⟩
def addAneg (x : ABVal) (v : Nat) : ABVal := ⟨x.ap, x.an + v, x.bp, x.bn⟩
def addBpos (x : ABVal) (v : Nat) : ABVal := ⟨x.ap, x.an, x.bp + v, x.bn⟩
def addBneg (x : ABVal) (v : Nat) : ABVal := ⟨x.ap, x.an, x.bp, x.bn + v⟩

def A (x : ABVal) : ℤ := (x.ap : ℤ) - (x.an : ℤ)
def B (x : ABVal) : ℤ := (x.bp : ℤ) - (x.bn : ℤ)

@[simp] theorem A_zero : zero.A = 0 := by simp [A, zero]
@[simp] theorem B_zero : zero.B = 0 := by simp [B, zero]
@[simp] theorem A_add (x y : ABVal) : (x.add y).A = x.A + y.A := by
  simp only [A, add, Nat.cast_add]; omega
@[simp] theorem B_add (x y : ABVal) : (x.add y).B = x.B + y.B := by
  simp only [B, add, Nat.cast_add]; omega
@[simp] theorem A_addA (x : ABVal) (a : SVal) : (x.addA a).A = x.A + a.toInt := by
  simp only [A, SVal.toInt, addA, Nat.cast_add]; omega
@[simp] theorem B_addA (x : ABVal) (a : SVal) : (x.addA a).B = x.B := rfl
@[simp] theorem A_addB (x : ABVal) (b : SVal) : (x.addB b).A = x.A := rfl
@[simp] theorem B_addB (x : ABVal) (b : SVal) : (x.addB b).B = x.B + b.toInt := by
  simp only [B, SVal.toInt, addB, Nat.cast_add]; omega
@[simp] theorem A_addApos (x : ABVal) (v : Nat) : (x.addApos v).A = x.A + v := by
  simp only [A, addApos, Nat.cast_add]; omega
@[simp] theorem B_addApos (x : ABVal) (v : Nat) : (x.addApos v).B = x.B := rfl
@[simp] theorem A_addAneg (x : ABVal) (v : Nat) : (x.addAneg v).A = x.A - v := by
  simp only [A, addAneg, Nat.cast_add]; omega
@[simp] theorem B_addAneg (x : ABVal) (v : Nat) : (x.addAneg v).B = x.B := rfl
@[simp] theorem A_addBpos (x : ABVal) (v : Nat) : (x.addBpos v).A = x.A := rfl
@[simp] theorem B_addBpos (x : ABVal) (v : Nat) : (x.addBpos v).B = x.B + v := by
  simp only [B, addBpos, Nat.cast_add]; omega
@[simp] theorem A_addBneg (x : ABVal) (v : Nat) : (x.addBneg v).A = x.A := rfl
@[simp] theorem B_addBneg (x : ABVal) (v : Nat) : (x.addBneg v).B = x.B - v := by
  simp only [B, addBneg, Nat.cast_add]; omega

 
def checkStrictNeg (x : ABVal) : Bool :=
  Nat.blt (50000 * x.ap + 16933 * x.bp)
          (50000 * x.an + 16933 * x.bn) &&
  Nat.blt x.bp x.bn

theorem strictNeg_of_check {x : ABVal} (h : x.checkStrictNeg = true) :
    50000 * x.A + 16933 * x.B < 0 ∧ x.B < 0 := by
  simp only [checkStrictNeg, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ⟨h1, h2⟩
  have h1Z : (50000 : ℤ) * x.ap + 16933 * x.bp < 50000 * x.an + 16933 * x.bn := by
    exact_mod_cast h1
  have h2Z : (x.bp : ℤ) < x.bn := by exact_mod_cast h2
  simp only [A, B]
  constructor <;> linarith


 
theorem affine_neg_of_check {x : ABVal} (h : x.checkStrictNeg = true)
    {m d : ℕ} (hm : 0 < m) (hratio : 16933 * m ≤ 50000 * d) :
    (m : ℤ) * x.A + (d : ℤ) * x.B < 0 := by
  obtain ⟨hF, hB⟩ := strictNeg_of_check h
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hrZ : (16933 : ℤ) * m ≤ 50000 * d := by exact_mod_cast hratio
  nlinarith

end ABVal

 
def bit6 (row v : Nat) : Bool :=
  match v with
  | 0 => Nat.beq (Nat.mod row 2) 1
  | 1 => Nat.beq (Nat.mod (Nat.div row 2) 2) 1
  | 2 => Nat.beq (Nat.mod (Nat.div row 4) 2) 1
  | 3 => Nat.beq (Nat.mod (Nat.div row 8) 2) 1
  | 4 => Nat.beq (Nat.mod (Nat.div row 16) 2) 1
  | _ => Nat.beq (Nat.mod (Nat.div row 32) 2) 1

 
def pairTrit (euv evu : Bool) : Nat :=
  if euv then 1 else if evu then 2 else 0

 
structure G6 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat
  deriving DecidableEq

namespace G6

def row (g : G6) (u : Nat) : Nat :=
  match u with
  | 0 => g.r0 | 1 => g.r1 | 2 => g.r2
  | 3 => g.r3 | 4 => g.r4 | _ => g.r5

def edge (g : G6) (u v : Nat) : Bool := bit6 (g.row u) v

def toRel (g : G6) (u v : Fin 6) : Bool := g.edge u.val v.val

def trit (g : G6) (u v : Nat) : Nat := pairTrit (g.edge u v) (g.edge v u)

 
def mkRow (f : Fin 6 → Bool) : Nat :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
  (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0)

theorem bit6_mkRow (f : Fin 6 → Bool) (v : Fin 6) : bit6 (mkRow f) v.val = f v := by
  fin_cases v <;> simp only [mkRow, bit6] <;> cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;> cases h4 : f 4 <;> cases h5 : f 5 <;> simp_all <;> rfl

def ofRel (R : Fin 6 → Fin 6 → Bool) : G6 :=
  ⟨mkRow (R 0), mkRow (R 1), mkRow (R 2), mkRow (R 3), mkRow (R 4), mkRow (R 5)⟩

theorem toRel_ofRel (R : Fin 6 → Fin 6 → Bool) (u v : Fin 6) :
    (ofRel R).toRel u v = R u v := by
  fin_cases u <;> simp [ofRel, toRel, edge, row, bit6_mkRow]

 
def code3 (g : G6) (a b c : Nat) : Nat :=
  Nat.add (g.trit a b) (Nat.mul 3 (Nat.add (g.trit a c) (Nat.mul 3 (g.trit b c))))

 
def code4 (g : G6) (a b c d : Nat) : Nat :=
  Nat.add (g.trit a b)
    (Nat.mul 3 (Nat.add (g.trit a c)
      (Nat.mul 3 (Nat.add (g.trit a d)
        (Nat.mul 3 (Nat.add (g.trit b c)
          (Nat.mul 3 (Nat.add (g.trit b d)
            (Nat.mul 3 (g.trit c d))))))))))


 
def code4_2 (g : G6) (r0 r1 a b : Nat) : Nat :=
  Nat.add (g.trit r0 a)
    (Nat.mul 3 (Nat.add (g.trit r0 b)
      (Nat.mul 3 (Nat.add (g.trit r1 a)
        (Nat.mul 3 (Nat.add (g.trit r1 b)
          (Nat.mul 3 (g.trit a b))))))))

 
def code4_3 (g : G6) (r0 r1 r2 a : Nat) : Nat :=
  Nat.add (g.trit r0 a) (Nat.mul 3 (Nat.add (g.trit r1 a) (Nat.mul 3 (g.trit r2 a))))

 
def code5_4 (g : G6) (r0 r1 r2 r3 a : Nat) : Nat :=
  Nat.add (g.trit r0 a)
    (Nat.mul 3 (Nat.add (g.trit r1 a)
      (Nat.mul 3 (Nat.add (g.trit r2 a)
        (Nat.mul 3 (g.trit r3 a))))))

end G6

 
structure G5 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  deriving DecidableEq

namespace G5

def row (g : G5) (u : Nat) : Nat :=
  match u with
  | 0 => g.r0 | 1 => g.r1 | 2 => g.r2 | 3 => g.r3 | _ => g.r4

def edge (g : G5) (u v : Nat) : Bool := bit6 (g.row u) v

def toRel (g : G5) (u v : Fin 5) : Bool := g.edge u.val v.val

def trit (g : G5) (u v : Nat) : Nat := pairTrit (g.edge u v) (g.edge v u)

def mkRow (f : Fin 5 → Bool) : Nat :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
  (if f 3 then 8 else 0) + (if f 4 then 16 else 0)

theorem bit6_mkRow (f : Fin 5 → Bool) (v : Fin 5) : bit6 (mkRow f) v.val = f v := by
  fin_cases v <;> simp only [mkRow, bit6] <;> cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;> cases h4 : f 4 <;> simp_all <;> rfl

def ofRel (R : Fin 5 → Fin 5 → Bool) : G5 :=
  ⟨mkRow (R 0), mkRow (R 1), mkRow (R 2), mkRow (R 3), mkRow (R 4)⟩

theorem toRel_ofRel (R : Fin 5 → Fin 5 → Bool) (u v : Fin 5) :
    (ofRel R).toRel u v = R u v := by
  fin_cases u <;> simp [ofRel, toRel, edge, row, bit6_mkRow]


 
def matchesG6 (g : G5) (h : G6) (v0 v1 v2 v3 v4 : Nat) : Bool :=
  let vs := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => v4
  let chk := fun i j => (g.edge i j == h.edge (vs i) (vs j))
  chk 0 1 && chk 0 2 && chk 0 3 && chk 0 4 &&
  chk 1 0 && chk 1 2 && chk 1 3 && chk 1 4 &&
  chk 2 0 && chk 2 1 && chk 2 3 && chk 2 4 &&
  chk 3 0 && chk 3 1 && chk 3 2 && chk 3 4 &&
  chk 4 0 && chk 4 1 && chk 4 2 && chk 4 3 &&
  chk 0 0 && chk 1 1 && chk 2 2 && chk 3 3 && chk 4 4

end G5

end HknPort.CH96a

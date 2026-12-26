import Conjectures.TriangleLogSaving.Ra01.Formula
import Conjectures.TriangleLogSaving.Ra01.Chunk

namespace RAOne.Table
open Finset

noncomputable def Coefs.real (f : Coefs ℚ) : Coefs ℝ := ⟨f.a,f.b,f.c⟩
def Coefs.weightQ (f : Coefs ℚ) (k N x y : ℕ) : ℚ :=
  f.a * digit N (slot k x y 0) + f.b * digit N (slot k x y 1) + f.c * digit N (slot k x y 2)

def foldQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => foldQ f n + f n

def rowQ (k N : ℕ) (f : ℕ → ℕ → Coefs ℚ) (x : ℕ) :=
  foldQ (fun y => (f x y).weightQ k N x y) (k+1)
def valueQ (k m N : ℕ) (f : ℕ → ℕ → Coefs ℚ) :=
  foldQ (rowQ k N f) (m+1)

lemma foldQ_eq (f : ℕ → ℚ) (r : ℕ) :
    (foldQ f r : ℝ) = ∑ i ∈ range r, (f i:ℝ) := by
  induction r with
  | zero => simp [foldQ]
  | succ n ih => rw [foldQ, sum_range_succ, Rat.cast_add, ih]

lemma valueQ_eq (k m N : ℕ) (f : ℕ → ℕ → Coefs ℚ) :
    (valueQ k m N f:ℝ) = decode k m N (fun x y => (f x y).real) := by
  simp only [valueQ,foldQ_eq,rowQ,decode,Coefs.weight,Coefs.weightQ,Coefs.real]
  push_cast
  rfl

end RAOne.Table

namespace RAOne.LB.Rule
open Table
variable {k m s : ℕ} (R : Rule ℚ k m s)

lemma real_outer (x y : ℕ) :
    (R.outer x y).real = R.toReal.outer x y := by
  simp only [Coefs.real,outer,solo,traceTerm,errTerm,z,blockCost,intercept,slope,
    factor,centered,gap,miss,prod,mass,toReal]
  push_cast
  rfl

lemma real_inner (x y : ℕ) :
    (R.inner x y).real = R.toReal.inner x y := by
  simp only [Coefs.real,inner,z,intercept,slope,factor,small,mass,toReal]
  push_cast
  by_cases h : x < R.d <;> simp [h]

def totalQ (O I : ℕ) : ℚ :=
  valueQ k k O R.outer + valueQ k m I R.inner

theorem totalQ_eq (O I : ℕ) :
    (R.totalQ O I : ℝ) = decode k k O R.toReal.outer + decode k m I R.toReal.inner := by
  simp only [totalQ, Rat.cast_add, valueQ_eq, real_outer, real_inner]

end RAOne.LB.Rule

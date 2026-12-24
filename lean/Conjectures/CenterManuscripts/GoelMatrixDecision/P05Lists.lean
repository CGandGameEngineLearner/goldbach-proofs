import Conjectures.CenterManuscripts.GoelMatrixDecision.P04Rate

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Primrec FieldSysCommon

abbrev Input := ℕ × List ℤ × List ℤ × List ℤ × List ℤ

def readMatrix (d : ℕ) (l : List ℤ) : Mat d :=
  Matrix.of fun i j ↦ l.getD (i.val*d+j.val) 0
def readVector (d : ℕ) (l : List ℤ) : Vec d := fun i ↦ l.getD i.val 0
def pad (d : ℕ) (l : List ℤ) := (List.range d).map fun i ↦ l.getD i 0
def rowValue (d : ℕ) (l v : List ℤ) (i : ℕ) :=
  ((List.range d).map fun j ↦ l.getD (i*d+j) 0 * v.getD j 0).sum
def nextVec (d : ℕ) (l v : List ℤ) := (List.range d).map (rowValue d l v)
def runVec (d : ℕ) (l v : List ℤ) (n : ℕ) :=
  Nat.rec (motive := fun _ ↦ List ℤ) (pad d v) (fun _ x ↦ nextVec d l x) n

def mass (l : List ℤ) := (l.map Int.natAbs).sum
def inputHeight (t : Input) :=
  mass t.2.1 + mass t.2.2.1 + mass t.2.2.2.1 + mass t.2.2.2.2

theorem mapRange (f : ℕ → ℤ) (d : ℕ) :
    (List.range d).map f = List.ofFn (fun i : Fin d ↦ f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h g; simp

theorem padded (v : List ℤ) (d : ℕ) : pad d v = List.ofFn (readVector d v) :=
  mapRange _ _

theorem get_ofFn {d : ℕ} (v : Vec d) (j : Fin d) : (List.ofFn v).getD j.val 0 = v j := by
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt), List.getElem_ofFn]

theorem step_eq {d : ℕ} (l : List ℤ) (v : Vec d) :
    nextVec d l (List.ofFn v) = List.ofFn ((readMatrix d l).mulVec v) := by
  rw [nextVec, mapRange]
  apply congrArg List.ofFn
  funext i
  simp only [rowValue, mapRange, List.sum_ofFn, get_ofFn, Matrix.mulVec, readMatrix,
    Matrix.of_apply, dotProduct]

theorem run_eq (d : ℕ) (l v : List ℤ) (n : ℕ) :
    runVec d l v n = List.ofFn (orbit (readMatrix d l) (readVector d v) n) := by
  induction n with
  | zero => rw [orbit_zero]; exact padded v d
  | succ n ih =>
    change nextVec d l (runVec d l v n) = _
    rw [ih, step_eq, orbit_succ]

theorem mass_le (l : List ℤ) (i : ℕ) : (l.getD i 0).natAbs ≤ mass l := by
  rcases lt_or_ge i l.length with h|h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ h]; exact Nat.zero_le _

theorem read_bound (l : List ℤ) (d : ℕ) : MatBound (mass l) (readMatrix d l) :=
  fun _ _ ↦ mass_le l _
theorem vector_bound (l : List ℤ) (d : ℕ) : VecBound (mass l) (readVector d l) :=
  fun _ ↦ mass_le l _
end OrbitMeet

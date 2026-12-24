import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.GraphCore
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Kronecker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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

namespace HknPort.CH96a.PSD

open scoped BigOperators


 
def KBASE : Nat := 281474976710656


 
def hornerFn (b : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | lo, n + 1 => f lo + b * hornerFn b f (lo + 1) n

theorem hornerFn_eq_sum (b : Nat) (f : Nat → Nat) (lo n : Nat) :
    hornerFn b f lo n = ∑ i : Fin n, f (lo + i.val) * b ^ i.val := by
  induction n generalizing lo with
  | zero => simp [hornerFn]
  | succ n ih =>
    rw [hornerFn, ih (lo + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : lo + 1 + i.val = lo + (i.val + 1) := by omega
    rw [hidx]
    ring


 
def horner2D (B : Nat) (f : Nat → Nat → Nat) (m : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j0, w + 1 => hornerFn B (fun i => f i j0) 0 m + (B ^ m) * horner2D B f m (j0 + 1) w

 
def horner2DFast (B BM : Nat) (f : Nat → Nat → Nat) (m : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j0, w + 1 => hornerFn B (fun i => f i j0) 0 m + BM * horner2DFast B BM f m (j0 + 1) w

theorem horner2DFast_eq_sum (B BM m : Nat) (hBM : BM = B ^ m) (f : Nat → Nat → Nat) (j0 w : Nat) :
    horner2DFast B BM f m j0 w =
      ∑ j : Fin w, ∑ i : Fin m, f i.val (j0 + j.val) * B ^ (i.val + m * j.val) := by
  subst hBM
  induction w generalizing j0 with
  | zero => simp [horner2DFast]
  | succ w ih =>
    rw [horner2DFast, ih (j0 + 1), hornerFn_eq_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_add, Fin.val_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : j0 + 1 + j.val = j0 + (j.val + 1) := by omega
    have hexp : i.val + m * (j.val + 1) = m + (i.val + m * j.val) := by ring
    rw [hidx, hexp, pow_add]
    ring

 
def sumKronCols (B BM : Nat) (m j0 w : Nat) (V : Nat → Nat → SVal) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let (lhsRest, rhsRest) := sumKronCols B BM m j0 w V k
    let ap := hornerFn B (fun i => (V i k).pos) 0 m
    let am := hornerFn B (fun i => (V i k).neg) 0 m
    let cp := hornerFn BM (fun j => (V j k).pos) j0 w
    let cm := hornerFn BM (fun j => (V j k).neg) j0 w
    (lhsRest + (ap * cm + am * cp), rhsRest + (ap * cp + am * cm))

theorem sumKronCols_eq_sums (B BM m : Nat) (hBM : BM = B ^ m) (j0 w r : Nat) (V : Nat → Nat → SVal) :
    sumKronCols B BM m j0 w V r =
      (∑ k : Fin r,
        ((∑ i : Fin m, (V i.val k.val).pos * B ^ i.val) * (∑ j : Fin w, (V (j0 + j.val) k.val).neg * B ^ (m * j.val)) +
         (∑ i : Fin m, (V i.val k.val).neg * B ^ i.val) * (∑ j : Fin w, (V (j0 + j.val) k.val).pos * B ^ (m * j.val))),
       ∑ k : Fin r,
        ((∑ i : Fin m, (V i.val k.val).pos * B ^ i.val) * (∑ j : Fin w, (V (j0 + j.val) k.val).pos * B ^ (m * j.val)) +
         (∑ i : Fin m, (V i.val k.val).neg * B ^ i.val) * (∑ j : Fin w, (V (j0 + j.val) k.val).neg * B ^ (m * j.val)))) := by
  subst hBM
  induction r with
  | zero => simp [sumKronCols]
  | succ r ih =>
    rw [sumKronCols, ih]
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, hornerFn_eq_sum]
    have hpow : ∀ j : Fin w, (B ^ m) ^ j.val = B ^ (m * j.val) := fun j => (pow_mul B m j.val).symm
    simp_rw [Nat.zero_add, hpow]

 
def checkKronChunk (BM m j0 w r : Nat) (Q : Nat → Nat → SVal) (V : Nat → Nat → SVal) : Bool :=
  let qp := horner2DFast KBASE BM (fun i j => (Q i j).pos) m j0 w
  let qm := horner2DFast KBASE BM (fun i j => (Q i j).neg) m j0 w
  let (kl, kr) := sumKronCols KBASE BM m j0 w V r
  Nat.beq (qp + kl) (qm + kr)


 
theorem checkKronChunk_sound {BM m j0 w r : Nat}
    (hBM : BM = KBASE ^ m) (hr : r ≤ 60)
    (Q : Nat → Nat → SVal) (V : Nat → Nat → SVal)
    (hQbound : ∀ (i : Fin m) (j : Fin w), (Q i.val (j0 + j.val)).pos + (Q i.val (j0 + j.val)).neg ≤ 4398046511104)
    (hVbound : ∀ (i : Fin m) (k : Fin r), (V i.val k.val).pos + (V i.val k.val).neg ≤ 2097152)
    (hVboundC : ∀ (j : Fin w) (k : Fin r), (V (j0 + j.val) k.val).pos + (V (j0 + j.val) k.val).neg ≤ 2097152)
    (hchk : checkKronChunk BM m j0 w r Q V = true) :
    ∀ (i : Fin m) (j : Fin w),
      (Q i.val (j0 + j.val)).toInt = ∑ k : Fin r, (V i.val k.val).toInt * (V (j0 + j.val) k.val).toInt := by
  unfold checkKronChunk at hchk
  rw [horner2DFast_eq_sum KBASE BM m hBM, horner2DFast_eq_sum KBASE BM m hBM,
      sumKronCols_eq_sums KBASE BM m hBM] at hchk
  dsimp only at hchk
  have heq := Nat.eq_of_beq_eq_true hchk
  have hb : ∀ (i : Fin m) (j : Fin w),
      ((Q i.val (j0 + j.val)).pos : ℤ) + ((Q i.val (j0 + j.val)).neg : ℤ) +
        ∑ k : Fin r, (((V i.val k.val).pos : ℤ) + ((V i.val k.val).neg : ℤ)) *
          (((V (j0 + j.val) k.val).pos : ℤ) + ((V (j0 + j.val) k.val).neg : ℤ)) < (KBASE : ℤ) := by
    intro i j
    have hq : ((Q i.val (j0 + j.val)).pos : ℤ) + ((Q i.val (j0 + j.val)).neg : ℤ) ≤ 4398046511104 := by
      exact_mod_cast hQbound i j
    have hsum_le :
        ∑ k : Fin r, (((V i.val k.val).pos : ℤ) + ((V i.val k.val).neg : ℤ)) *
          (((V (j0 + j.val) k.val).pos : ℤ) + ((V (j0 + j.val) k.val).neg : ℤ)) ≤
        ∑ _k : Fin r, (4398046511104 : ℤ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : ((V i.val k.val).pos : ℤ) + ((V i.val k.val).neg : ℤ) ≤ 2097152 := by
        exact_mod_cast hVbound i k
      have h2 : ((V (j0 + j.val) k.val).pos : ℤ) + ((V (j0 + j.val) k.val).neg : ℤ) ≤ 2097152 := by
        exact_mod_cast hVboundC j k
      have h1nn : (0 : ℤ) ≤ ((V i.val k.val).pos : ℤ) + ((V i.val k.val).neg : ℤ) := by positivity
      have h2nn : (0 : ℤ) ≤ ((V (j0 + j.val) k.val).pos : ℤ) + ((V (j0 + j.val) k.val).neg : ℤ) := by positivity
      nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hrZ : (r : ℤ) ≤ 60 := by exact_mod_cast hr
    have hK : (KBASE : ℤ) = 281474976710656 := rfl
    nlinarith
  exact kronecker_block_eq
    (fun i k => (V i.val k.val).pos) (fun i k => (V i.val k.val).neg)
    (fun j k => (V (j0 + j.val) k.val).pos) (fun j k => (V (j0 + j.val) k.val).neg)
    (fun i j => (Q i.val (j0 + j.val)).pos) (fun i j => (Q i.val (j0 + j.val)).neg)
    hb heq

end HknPort.CH96a.PSD

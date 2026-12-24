import Conjectures.CenterManuscripts.FieldBoundedRootTable
import Conjectures.CenterManuscripts.GoelRationalQuotients.G21Approx

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat
open Primrec

theorem factorial_p : Primrec Nat.factorial := by
  have h : Primrec₂ (fun n m : ℕ ↦ (n+1)*m) :=
    (nat_mul.comp (nat_add.comp fst (const 1)) snd).to₂
  apply (nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.factorial_succ,ih]

theorem log_p : Primrec (Nat.log 2) := by
  let f (a : ℕ) (p : ℕ × ℕ) := if 2^(p.1+1) ≤ a then p.1+1 else p.2
  have c : Primrec₂ f :=
    (Primrec.ite (nat_le.comp (RootC.powP.comp (const 2)
      (nat_add.comp (fst.comp snd) (const 1))) fst)
      (nat_add.comp (fst.comp snd) (const 1)) (snd.comp snd)).to₂
  let g (a n : ℕ) := Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k x ↦ f a (k,x)) n
  have e (a n : ℕ) : g a n = min n (Nat.log 2 a) := by
    induction n with
    | zero => simp [g]
    | succ k ih =>
      change (if 2^(k+1) ≤ a then k+1 else g a k) = _
      rw [ih]
      by_cases ha : a = 0
      · simp [ha]
      have h := Nat.le_log_iff_pow_le (x := k+1) (by decide : 1 < 2) ha
      split <;> omega
  refine ((nat_rec (const 0) c).comp Primrec.id Primrec.id).of_eq (fun a ↦ ?_)
  exact (e a a).trans (min_eq_right (Nat.log_le_self 2 a))

theorem product_p : Primrec₂ productCost :=
  (nat_add.comp (nat_mul.comp fst snd)
    (RootC.powP.comp (const 3) (nat_add.comp fst snd))).to₂

theorem geom_p : Primrec₂ geomCost := by
  have h : Primrec₂ (fun a (p : ℕ × ℕ) ↦ 1 + productCost a p.2) :=
    (nat_add.comp (const 1) (product_p.comp fst (snd.comp snd))).to₂
  apply (nat_rec (const 1) h).of_eq
  intro a n
  induction n with
  | zero => rfl
  | succ k ih => simp [geomCost,ih]
end SparseRat

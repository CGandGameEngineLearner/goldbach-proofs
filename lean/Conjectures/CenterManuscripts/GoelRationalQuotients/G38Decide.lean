import Conjectures.CenterManuscripts.GoelRationalQuotients.G37Eval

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

section
open Primrec

theorem primeP : PrimrecPred Nat.Prime := by
  have f : PrimrecRel (fun m n : ℕ ↦ ¬ (n % m = 0 ∧ ¬ m = 1)) :=
    PrimrecPred.not (PrimrecPred.and
      (Primrec.eq.comp (nat_mod.comp snd fst) (const 0))
      (PrimrecPred.not (Primrec.eq.comp fst (const 1))))
  apply (PrimrecPred.and (nat_le.comp (const 2) Primrec.id)
    (f.forall_lt.comp Primrec.id Primrec.id)).of_eq
  intro n
  simp only [id_eq,Nat.prime_def_lt,Nat.dvd_iff_mod_eq_zero,not_and,not_not]

def supported (s : List ℕ) (d : ℕ) :=
  ∀ p ∈ List.range (d+1), ¬ (Nat.Prime p ∧ d % p = 0 ∧ p ∉ s)

theorem supportedP : PrimrecRel supported := by
  have m : PrimrecRel (fun (s : List ℕ) (p : ℕ) ↦ p ∈ s) := by
    apply (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ))).of_eq
    intro s p
    simp
  have h : PrimrecRel (fun (p : ℕ) (t : List ℕ × ℕ) ↦
      ¬ (Nat.Prime p ∧ t.2 % p = 0 ∧ p ∉ t.1)) :=
    PrimrecPred.not (PrimrecPred.and (primeP.comp fst) (PrimrecPred.and
      (Primrec.eq.comp (nat_mod.comp (snd.comp snd) fst) (const 0))
      (PrimrecPred.not (m.comp (fst.comp snd) fst))))
  exact h.forall_mem_list.comp (list_range.comp (nat_add.comp snd (const 1))) Primrec.id

theorem supported_iff (s : List ℕ) (x : ℚ) : supported s x.den ↔ GoodDen s x := by
  constructor
  · intro h p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra hn
    exact h p (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd x.pos h2)))
      ⟨h1,Nat.mod_eq_zero_of_dvd h2,hn⟩
  · rintro h p _ ⟨h1,h2,h3⟩
    exact h3 (h p (Nat.mem_primeFactors.mpr ⟨h1,Nat.dvd_of_mod_eq_zero h2,x.den_ne_zero⟩))

def acceptable (t : List ℕ × ℚ × ℕ) := t.2.1 ≠ 0 ∧ supported t.1 t.2.2

theorem acceptableP : PrimrecPred acceptable :=
  PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp (fst.comp snd) (const 0)))
    (supportedP.comp fst (snd.comp snd))
end

open Computable Classical

theorem eventC : Computable₂ (fun x i ↦ decide (event x i)) := by
  have a : Computable (fun p : Input × ℕ ↦ seq p.1.1 p.2) :=
    seqC.comp (fst.comp fst) snd
  have b : Computable (fun p : Input × ℕ ↦ seq p.1.2.1 p.2) :=
    seqC.comp (fst.comp (snd.comp fst)) snd
  have e := (snd.comp qcodeC).comp (qdivC.comp a b)
  change Computable (fun p : Input × ℕ ↦ decide (event p.1 p.2))
  apply (acceptableP.decide.to_comp.comp
    ((snd.comp (snd.comp fst)).pair (b.pair e))).of_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [acceptable,supported_iff,event,hit]

end SparseRat

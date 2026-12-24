import Conjectures.CenterManuscripts.GoelRationalQuotients.G35Recursion
import Conjectures.CenterManuscripts.GoelRationalQuotients.G33Parity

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
open Primrec Subspace

theorem p_domStart {α : Type} [Primcodable α] {B C r : α → ℕ}
    (hB : Primrec B) (hC : Primrec C) (hr : Primrec r) :
    Primrec (fun u ↦ domStart (B u) (C u) (r u)) :=
  nat_mul.comp (RootC.powP.comp hB (const 3)) (nat_mul.comp (nat_mul.comp (const 2) hr) hC)

theorem p_valCost {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ valCost (B u)) :=
  nat_mul.comp hB (nat_add.comp (nat_mul.comp (const 2) hB) (const 2))

theorem p_collectCost {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ collectCost (B u)) :=
  nat_add.comp hB (RootC.powP.comp (const 3) (nat_mul.comp hB (nat_add.comp hB (const 2))))

theorem p_uniqueAt {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ uniqueAt (B u)) :=
  p_domStart
    (p_collectCost hB)
    (nat_mul.comp (p_collectCost hB) (p_collectCost hB))
    (p_collectCost hB)

theorem p_errStart {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ errStart (B u)) :=
  nat_mul.comp
    (RootC.powP.comp hB (const 3))
    (RootC.powP.comp (nat_mul.comp hB (nat_mul.comp hB hB)) (const 2))

theorem p_prec {α : Type} [Primcodable α] {B R : α → ℕ}
    (hB : Primrec B) (hR : Primrec R) :
    Primrec (fun u ↦ prec (B u) (R u)) :=
  nat_mul.comp (const 2) (nat_mul.comp (RootC.powP.comp hB (const 3)) hR)

theorem p_quotientHeight {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ quotientHeight (B u)) :=
  nat_add.comp (p_valCost hB) (p_valCost hB)

theorem p_accuracy {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ accuracy (B u)) :=
  RootC.powP.comp (const 3) (nat_add.comp (p_quotientHeight hB) (const 1))

theorem p_approximationCost {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ approximationCost (B u)) :=
  product_p.comp
    (product_p.comp hB (RootC.powP.comp (const 3) (p_collectCost hB)))
    (geom_p.comp
      (nat_add.comp
        (const 1)
        (product_p.comp hB (RootC.powP.comp (const 3) (p_collectCost hB))))
      (p_prec (p_collectCost hB) (p_accuracy hB)))

theorem p_subspaceThreshold {α : Type} [Primcodable α] {n R d t : α → ℕ}
    (hn : Primrec n) (hR : Primrec R) (hd : Primrec d) (ht : Primrec t) :
    Primrec (fun u ↦ subspaceThreshold (n u) (R u) (d u) (t u)) :=
  RootC.powP.comp
    (const 2)
    (nat_mul.comp
      (nat_mul.comp
        (RootC.powP.comp
          (nat_mul.comp (const 16) (nat_add.comp (nat_add.comp hn hR) (const 1)))
          (nat_add.comp (nat_mul.comp (const 3) hn) (const 37)))
        (RootC.powP.comp (nat_add.comp ht (const 1)) (const 4)))
      (RootC.powP.comp
        (nat_add.comp
          (log_p.comp (nat_mul.comp (nat_add.comp hd (const 1)) (nat_add.comp ht (const 1))))
          (const 1))
        (const 3)))

theorem p_relSize {α : Type} [Primcodable α] {r H : α → ℕ}
    (hr : Primrec r) (hH : Primrec H) :
    Primrec (fun u ↦ relSize (r u) (H u)) :=
  nat_mul.comp
    (nat_mul.comp
      (RootC.powP.comp (const 4) hr)
      (RootC.powP.comp (nat_add.comp hr (const 1)) (const 2)))
    (nat_add.comp (const 1) hH)

theorem p_relAt {α : Type} [Primcodable α] {r H B T : α → ℕ}
    (hr : Primrec r) (hH : Primrec H) (hB : Primrec B) (hT : Primrec T) :
    Primrec (fun u ↦ relAt (r u) (H u) (B u) (T u)) :=
  nat_mul.comp
    (const 2)
    (nat_mul.comp
      (p_subspaceThreshold hr (const 2) (const 1) (nat_mul.comp (const 2) hT))
      (nat_add.comp (nat_add.comp (const 1) hH) (nat_mul.comp (const 2) (factorial_p.comp hB))))

theorem p_primeCut {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ primeCut (B u)) :=
  nat_add.comp
    (nat_add.comp
      (p_domStart hB (nat_mul.comp hB hB) hB)
      (p_relAt hB (nat_mul.comp hB hB) hB (nat_mul.comp hB hB)))
    (p_domStart hB (RootC.powP.comp (const 3) (p_relSize hB (nat_mul.comp hB hB))) hB)

theorem p_formCost {α : Type} [Primcodable α] {M : α → ℕ}
    (hM : Primrec M) :
    Primrec (fun u ↦ formCost (M u)) :=
  nat_mul.comp (nat_add.comp hM (const 1)) (nat_add.comp hM (const 1))

theorem p_vectorCost {α : Type} [Primcodable α] {B M : α → ℕ}
    (hB : Primrec B) (hM : Primrec M) :
    Primrec (fun u ↦ vectorCost (B u) (M u)) :=
  nat_mul.comp (nat_add.comp hM (const 1)) (nat_add.comp (p_quotientHeight hB) hM)

theorem p_normalBound {α : Type} [Primcodable α] {M : α → ℕ}
    (hM : Primrec M) :
    Primrec (fun u ↦ normalBound (M u)) :=
  nat_add.comp (p_formCost hM) (p_relSize (nat_add.comp hM (const 1)) (p_formCost hM))

theorem p_archCut {α : Type} [Primcodable α] {B M : α → ℕ}
    (hB : Primrec B) (hM : Primrec M) :
    Primrec (fun u ↦ archCut (B u) (M u)) :=
  p_relAt
    (nat_add.comp hM (const 1))
    (p_formCost hM)
    (nat_add.comp hB hM)
    (p_vectorCost hB hM)

theorem p_extractAt {α : Type} [Primcodable α] {M C : α → ℕ}
    (hM : Primrec M) (hC : Primrec C) :
    Primrec (fun u ↦ extractAt (M u) (C u)) :=
  p_domStart hM (RootC.powP.comp (const 3) hC) hM

theorem p_extracted {α : Type} [Primcodable α] {M C : α → ℕ}
    (hM : Primrec M) (hC : Primrec C) :
    Primrec (fun u ↦ extracted (M u) (C u)) :=
  nat_add.comp hM (RootC.powP.comp (const 3) hC)

theorem p_modelSize {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ modelSize (B u)) :=
  p_collectCost (p_approximationCost hB)

theorem p_divisionSize {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ divisionSize (B u)) :=
  p_extracted (p_modelSize hB) (p_normalBound (p_modelSize hB))

theorem p_divideAt {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ divideAt (B u)) :=
  nat_add.comp
    (nat_add.comp
      (nat_add.comp
        (nat_add.comp (const 1) (p_errStart (p_collectCost hB)))
        (p_archCut hB (p_modelSize hB)))
      (p_extractAt (p_modelSize hB) (p_normalBound (p_modelSize hB))))
    (p_uniqueAt (nat_add.comp hB (product_p.comp hB (p_divisionSize hB))))

theorem p_denCut {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ denCut (B u)) :=
  nat_add.comp (p_collectCost hB) (p_primeCut (p_collectCost hB))

theorem p_cutoff {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ cutoff (B u)) :=
  nat_add.comp (nat_add.comp (p_divideAt hB) (p_uniqueAt hB)) (p_denCut (p_divisionSize hB))

theorem p_period {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ period (B u)) :=
  factorial_p.comp (p_collectCost (p_divisionSize hB))

theorem p_splitCost {α : Type} [Primcodable α] {B : α → ℕ}
    (hB : Primrec B) :
    Primrec (fun u ↦ splitCost (B u)) :=
  nat_add.comp hB (RootC.powP.comp (const 3) (nat_add.comp hB hB))
end SparseRat

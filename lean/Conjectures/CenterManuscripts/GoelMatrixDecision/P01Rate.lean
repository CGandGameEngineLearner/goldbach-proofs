import Conjectures.CenterManuscripts.GoelMatrixDecision.P00Primitive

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
open Primrec Recurrence

theorem p_sepCost {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ sepCost scale (t u)) :=
  nat_mul.comp
    (RootC.powP.comp (const 2) (size_p.comp (nat_add.comp ht (const 14))))
    (nat_add.comp
      (nat_mul.comp (const 4) (RootC.powP.comp (size_p.comp ht) (const 4)))
      (nat_mul.comp
        (RootC.powP.comp (size_p.comp (nat_add.comp ht (const 5))) (size_p.comp ht))
        (nat_add.comp (const 1) (nat_mul.comp (size_p.comp ht) (size_p.comp ht)))))

theorem p_slopeCost {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ slopeCost scale (t u)) :=
  nat_add.comp
    (nat_mul.comp
      (p_sepCost (nat_add.comp ht (const 2)))
      (nat_add.comp (nat_mul.comp (const 2) (nat_mul.comp (const 6) (size_p.comp ht))) (const 1)))
    (const 1)

theorem p_logCut {α : Type} [Primcodable α] {D : α → ℕ}
    (hD : Primrec D) :
    Primrec (fun u ↦ logCut (D u)) :=
  RootC.powP.comp (const 2) (size_p.comp (nat_add.comp hD (const 5)))

theorem p_buffer {α : Type} [Primcodable α] {C T : α → ℕ}
    (hC : Primrec C) (hT : Primrec T) :
    Primrec (fun u ↦ buffer (C u) (T u)) :=
  nat_mul.comp
    (const 4)
    (nat_add.comp
      (nat_add.comp
        (nat_add.comp
          (nat_mul.comp hC (nat_add.comp (nat_mul.comp (const 4) hC) (const 1)))
          (nat_mul.comp (nat_mul.comp (const 4) hC) (nat_mul.comp (const 4) hC)))
        hT)
      (const 1))

theorem p_approxCut {α : Type} [Primcodable α] {C T : α → ℕ}
    (hC : Primrec C) (hT : Primrec T) :
    Primrec (fun u ↦ approxCut (C u) (T u)) :=
  p_logCut (nat_mul.comp (p_buffer hC hT) (nat_mul.comp (const 4) hC))

theorem p_evalCap {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ evalCap scale (t u)) :=
  RootC.powP.comp (const 2) (nat_add.comp (size_p.comp (nat_add.comp ht (const 2))) (const 1))

theorem p_evalCut {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ evalCut scale (t u)) :=
  nat_add.comp
    (nat_mul.comp
      (nat_mul.comp (nat_add.comp (dim_p.comp ht) (const 2)) (p_evalCap ht))
      (p_evalCap ht))
    (const 1)

theorem p_offsetCap {α : Type} [Primcodable α] {t B : α → ℕ}
    (ht : Primrec t) (hB : Primrec B) :
    Primrec (fun u ↦ offsetCap scale (t u) (B u)) :=
  nat_mul.comp
    (nat_mul.comp
      (RootC.powP.comp (const 2) (const 16))
      (RootC.powP.comp (size_p.comp (nat_add.comp ht (const 1))) (const 3)))
    (nat_mul.comp hB (nat_mul.comp (const 2) (size_p.comp ht)))

theorem p_speed {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ speed scale (t u)) :=
  nat_mul.comp (const 4) (p_slopeCost (nat_add.comp ht (const 35)))

theorem p_sepCut {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ sepCut scale (t u)) :=
  p_approxCut (p_slopeCost (nat_add.comp ht (const 35))) (p_evalCut ht)

theorem p_rayCap {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ rayCap scale (t u)) :=
  nat_add.comp
    (nat_add.comp
      (nat_add.comp (p_offsetCap ht (p_speed ht)) (nat_mul.comp (p_speed ht) (p_speed ht)))
      (p_speed ht))
    (p_sepCut ht)

theorem p_combineAt {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ combineAt scale (t u)) :=
  nat_add.comp (nat_add.comp ht (const 61)) (nat_mul.comp (dim_p.comp ht) (dim_p.comp ht))

theorem p_matchedAt {α : Type} [Primcodable α] {t : α → ℕ}
    (ht : Primrec t) :
    Primrec (fun u ↦ matchedAt scale (t u)) :=
  nat_add.comp (p_combineAt ht) (const 11)
end OrbitMeet

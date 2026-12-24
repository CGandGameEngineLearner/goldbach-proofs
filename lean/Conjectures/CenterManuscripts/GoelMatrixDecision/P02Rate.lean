import Conjectures.CenterManuscripts.GoelMatrixDecision.P01Rate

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

theorem p_growth {α : Type} [Primcodable α] {d H k : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hk : Primrec k) :
    Primrec (fun u ↦ growth (d u) (H u) (k u)) :=
  RootC.powP.comp (nat_add.comp (nat_mul.comp hd hH) (const 1)) hk

theorem p_charCost {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ charCost (d u) (H u)) :=
  nat_mul.comp (factorial_p.comp hd) (RootC.powP.comp (nat_add.comp hH (const 1)) hd)

theorem p_firstCost {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ firstCost (d u) (H u)) :=
  nat_add.comp
    (p_charCost hd hH)
    (nat_mul.comp (nat_mul.comp hd hH) (nat_mul.comp (nat_mul.comp hd (p_growth hd hH hd)) hH))

theorem p_repeatStep {α : Type} [Primcodable α] {d : α → ℕ}
    (hd : Primrec d) :
    Primrec (fun u ↦ repeatStep (d u)) :=
  factorial_p.comp (nat_mul.comp (const 2) (RootC.powP.comp hd (const 4)))

theorem p_zeroThreshold {α : Type} [Primcodable α] {N H : α → ℕ}
    (hN : Primrec N) (hH : Primrec H) :
    Primrec (fun u ↦ zeroThreshold (N u) (H u)) :=
  nat_mul.comp
    (nat_mul.comp
      (RootC.powP.comp (const 2) (size_p.comp (nat_add.comp hN (const 119))))
      (RootC.powP.comp
        (nat_add.comp hH (const 1))
        (nat_mul.comp
          (nat_mul.comp (const 2) hN)
          (factorial_p.comp (nat_mul.comp (const 2) (RootC.powP.comp hN (const 4)))))))
    (factorial_p.comp (nat_mul.comp (const 2) (RootC.powP.comp hN (const 4))))

theorem p_startAt {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ startAt (d u) (H u)) :=
  nat_add.comp (p_zeroThreshold hd (p_firstCost hd hH)) hd

theorem p_searchAt {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ searchAt (d u) (H u)) :=
  nat_add.comp (p_startAt hd hH) (p_repeatStep hd)

theorem p_limb {α : Type} [Primcodable α] {B r : α → ℕ}
    (hB : Primrec B) (hr : Primrec r) :
    Primrec (fun u ↦ limb (B u) (r u)) :=
  RootC.powP.comp (nat_add.comp hB (const 1)) (nat_add.comp hr (const 1))

theorem p_raySize {α : Type} [Primcodable α] {d H B : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hB : Primrec B) :
    Primrec (fun u ↦ raySize (d u) (H u) (B u)) :=
  nat_add.comp
    (nat_add.comp (p_growth hd hH hB) (nat_mul.comp (nat_mul.comp hd (p_growth hd hH hB)) hH))
    (const 1)

theorem p_rayLength {α : Type} [Primcodable α] {d H B : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hB : Primrec B) :
    Primrec (fun u ↦ rayLength (d u) (H u) (B u)) :=
  p_searchAt (nat_add.comp hd hd) (nat_add.comp (p_raySize hd hH hB) (p_raySize hd hH hB))

theorem p_raySearch {α : Type} [Primcodable α] {d H B : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hB : Primrec B) :
    Primrec (fun u ↦ raySearch (d u) (H u) (B u)) :=
  nat_add.comp (nat_mul.comp hB (p_rayLength hd hH hB)) hB

theorem p_prep {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ prep (d u) (H u)) :=
  nat_add.comp
    (nat_add.comp
      (nat_add.comp
        (nat_add.comp (p_charCost hd hH) (p_raySize hd hH (nat_add.comp hd (p_repeatStep hd))))
        (nat_mul.comp (nat_mul.comp hd (p_growth hd hH (nat_add.comp hd hd))) hH))
      hd)
    (p_repeatStep hd)

theorem p_stage {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ stage (d u) (H u)) :=
  nat_add.comp (p_prep hd hH) (const 45)

theorem p_stepSize {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ stepSize (d u) (H u)) :=
  p_raySize hd hH (nat_add.comp hd (p_repeatStep hd))

theorem p_exponentialSize {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ exponentialSize (d u) (H u)) :=
  p_raySearch hd (p_stepSize hd hH) (p_rayCap (p_matchedAt (p_stage hd hH)))
end OrbitMeet

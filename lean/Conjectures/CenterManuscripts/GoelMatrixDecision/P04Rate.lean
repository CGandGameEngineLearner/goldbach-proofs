import Conjectures.CenterManuscripts.GoelMatrixDecision.P03Rate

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

theorem p_changeCap {α : Type} [Primcodable α] {d H B : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hB : Primrec B) :
    Primrec (fun u ↦ changeCap (d u) (H u) (B u)) :=
  nat_mul.comp
    hH
    (nat_add.comp
      (nat_add.comp
        (nat_mul.comp hd (nat_mul.comp (nat_mul.comp (nat_mul.comp hd hH) hB) hH))
        (nat_mul.comp hH hH))
      (nat_mul.comp hH (const 1)))

theorem p_lineWidth {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ lineWidth (d u) (H u) (R u)) :=
  p_modWindow hd hH (p_obsPeriod hd hR)

theorem p_lineStart {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ lineStart (d u) (H u) (R u)) :=
  nat_add.comp (nat_add.comp (p_obsStart hd hH hR) (RootC.powP.comp hH hd)) (p_lineWidth hd hH hR)

theorem p_valueCap {α : Type} [Primcodable α] {d H N : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hN : Primrec N) :
    Primrec (fun u ↦ valueCap (d u) (H u) (N u)) :=
  nat_add.comp (nat_mul.comp (nat_mul.comp hd hH) (p_samples hd hH hN)) hH

theorem p_firstBound {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ firstBound (d u) (H u) (R u)) :=
  p_firstCap
    (nat_add.comp hR (const 1))
    (p_changeCap hd hH (p_growth hd hH (p_lineWidth hd hH hR)))
    (p_valueCap hd hH (p_lineStart hd hH hR))

theorem p_lineCap {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ lineCap (d u) (H u) (R u)) :=
  nat_add.comp (p_lineStart hd hH hR) (nat_mul.comp (p_lineWidth hd hH hR) (p_firstBound hd hH hR))

theorem p_chartSearch {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ chartSearch (d u) (H u) (R u)) :=
  nat_add.comp (p_valueCap hd hH (p_lineCap hd hH hR)) (p_lineCap hd hH hR)

theorem p_polySearch {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ polySearch (d u) (H u) (R u)) :=
  nat_add.comp (p_chartSearch hd (p_chartCap hd hH hR) hR) (p_raySearch hd hH (const 1))

theorem p_tailBound {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ tailBound (d u) (H u)) :=
  nat_add.comp
    (p_exponentialSize hd hH)
    (p_polySearch hd (p_stepSize hd hH) (dim_p.comp (p_stage hd hH)))

theorem p_orbitBound {α : Type} [Primcodable α] {d H : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ orbitBound (d u) (H u)) :=
  nat_add.comp
    (p_raySearch hd hH (nat_add.comp hd (const 1)))
    (nat_add.comp
      (nat_add.comp (nat_mul.comp (p_repeatStep hd) (p_tailBound hd hH)) (p_repeatStep hd))
      hd)
end OrbitMeet

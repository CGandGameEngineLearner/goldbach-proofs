import Conjectures.CenterManuscripts.GoelMatrixDecision.P02Rate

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

theorem p_firstCap {α : Type} [Primcodable α] {R H B : α → ℕ}
    (hR : Primrec R) (hH : Primrec H) (hB : Primrec B) :
    Primrec (fun u ↦ firstCap (R u) (H u) (B u)) :=
  nat_add.comp
    (nat_add.comp
      (nat_add.comp hB hH)
      (nat_mul.comp
        (nat_mul.comp (nat_add.comp hR (const 1)) hH)
        (RootC.powP.comp (nat_add.comp hH (const 1)) hR)))
    (const 1)

theorem p_modWindow {α : Type} [Primcodable α] {d H L : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hL : Primrec L) :
    Primrec (fun u ↦ modWindow (d u) (H u) (L u)) :=
  nat_mul.comp (RootC.powP.comp hH hd) hL

theorem p_basisCap {α : Type} [Primcodable α] {R H : α → ℕ}
    (hR : Primrec R) (hH : Primrec H) :
    Primrec (fun u ↦ basisCap (R u) (H u)) :=
  RootC.powP.comp (nat_add.comp (nat_mul.comp hH hR) (const 1)) hR

theorem p_nodeCap {α : Type} [Primcodable α] {R H : α → ℕ}
    (hR : Primrec R) (hH : Primrec H) :
    Primrec (fun u ↦ nodeCap (R u) (H u)) :=
  nat_mul.comp
    (nat_mul.comp (nat_add.comp hR (const 1)) (p_basisCap hR hH))
    (RootC.powP.comp (nat_add.comp (nat_mul.comp hH hR) (const 1)) hR)

theorem p_commonCap {α : Type} [Primcodable α] {R H : α → ℕ}
    (hR : Primrec R) (hH : Primrec H) :
    Primrec (fun u ↦ commonCap (R u) (H u)) :=
  RootC.powP.comp (p_nodeCap hR hH) (nat_add.comp hR (const 1))

theorem p_interpCap {α : Type} [Primcodable α] {R H B : α → ℕ}
    (hR : Primrec R) (hH : Primrec H) (hB : Primrec B) :
    Primrec (fun u ↦ interpCap (R u) (H u) (B u)) :=
  nat_mul.comp
    (nat_add.comp hR (const 1))
    (nat_mul.comp (nat_mul.comp hB (RootC.powP.comp (p_nodeCap hR hH) hR)) (p_basisCap hR hH))

theorem p_samples {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ samples (d u) (H u) (R u)) :=
  nat_mul.comp (nat_mul.comp hd (p_growth hd hH hR)) hH

theorem p_diffCap {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ diffCap (d u) (H u) (R u)) :=
  nat_add.comp
    (p_growth hd (nat_add.comp hH (const 1)) hR)
    (p_samples hd (nat_add.comp hH (const 1)) hR)

theorem p_linearCap {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ linearCap (d u) (H u) (R u)) :=
  nat_mul.comp (p_diffCap hd hH hR) (p_diffCap hd hH hR)

theorem p_chartCap {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ chartCap (d u) (H u) (R u)) :=
  nat_add.comp
    (nat_add.comp
      (nat_add.comp (nat_add.comp hH (p_linearCap hd hH hR)) (p_commonCap hR (p_linearCap hd hH hR)))
      (p_interpCap hR (p_linearCap hd hH hR) (p_samples hd hH hR)))
    (const 1)

theorem p_obsDim {α : Type} [Primcodable α] {d R : α → ℕ}
    (hd : Primrec d) (hR : Primrec R) :
    Primrec (fun u ↦ obsDim (d u) (R u)) :=
  nat_add.comp (p_limb (nat_add.comp hd (const 1)) hR) (nat_mul.comp (const 1) hd)

theorem p_obsBound {α : Type} [Primcodable α] {H R : α → ℕ}
    (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ obsBound (H u) (R u)) :=
  nat_add.comp (p_limb (nat_add.comp hH hH) hR) (nat_mul.comp hH hH)

theorem p_obsStart {α : Type} [Primcodable α] {d H R : α → ℕ}
    (hd : Primrec d) (hH : Primrec H) (hR : Primrec R) :
    Primrec (fun u ↦ obsStart (d u) (H u) (R u)) :=
  p_startAt (p_obsDim hd hR) (p_obsBound hH hR)

theorem p_obsPeriod {α : Type} [Primcodable α] {d R : α → ℕ}
    (hd : Primrec d) (hR : Primrec R) :
    Primrec (fun u ↦ obsPeriod (d u) (R u)) :=
  p_repeatStep (p_obsDim hd hR)
end OrbitMeet

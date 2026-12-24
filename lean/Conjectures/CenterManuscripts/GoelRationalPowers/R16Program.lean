import Conjectures.CenterManuscripts.GoelRationalPowers.R15Tests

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
namespace SparseRat.Power

open Computable RootC FieldSysCommon

theorem agreesC : Computable₂ (fun t : Data × ℕ ↦ agrees t.1 t.2) := by
  have z : Computable (fun p : (Data × ℕ) × Terms ↦ sample p.1.1 p.2) :=
    sampleC.comp (fst.comp fst) snd
  have a := seqC.comp (fst.comp (fst.comp fst)) (indexC.comp fst z)
  have b := qpowC.comp (seqC.comp snd z) (snd.comp (fst.comp fst))
  exact (Primrec.and.to_comp.comp (allPosC.comp snd)
    (Primrec.eq.decide.to_comp.comp a b)).to₂

theorem rowC : Computable₂ row := by
  change Computable (fun t : Data × ℕ ↦ row t.1 t.2)
  apply (Primrec.list_head?.to_comp.comp
    (filterC (candidatesC.comp (spaceC.comp fst)) agreesC)).of_eq
  intro t
  rw [List.head?_filter]
  rfl

theorem tableC : Computable table :=
  mapC (Primrec.list_range.to_comp.comp widthC) rowC

theorem earlyC : Computable early :=
  filterC (Primrec.list_range.to_comp.comp boundC)
    (powerTestC.comp (snd.comp fst) (seqC.comp (fst.comp fst) snd)).to₂

theorem solveC : Computable solve := widthC.pair (boundC.pair (tableC.pair earlyC))
end SparseRat.Power

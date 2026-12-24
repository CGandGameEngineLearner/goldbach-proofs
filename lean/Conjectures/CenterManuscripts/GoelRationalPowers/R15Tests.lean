import Conjectures.CenterManuscripts.GoelRationalPowers.R14Costs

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

open RootC FieldSysCommon Computable

theorem numCostC : Computable numCost :=
  Primrec.nat_add.to_comp.comp (primrec_int_natAbs.to_comp.comp (fst.comp qcodeC))
    (snd.comp qcodeC)

theorem powerTestC : Computable₂ powerTest := by
  have h : Computable₂ (fun (t : ℕ × ℚ) (y : ℚ) ↦ decide (t.2 = y^t.1)) :=
    (Primrec.eq.decide.to_comp.comp (snd.comp fst) (qpowC.comp snd (fst.comp fst))).to₂
  exact (anyC (ratiosC.comp (powP.to_comp.comp (const 3) (numCostC.comp snd))) h).to₂

theorem posTestC : Computable posTest := by
  have h : PrimrecPred (fun x : ℤ ↦ (x.natAbs:ℤ) = x ∧ x ≠ 0) :=
    PrimrecPred.and (Primrec.eq.comp (primrec_int_ofNat.comp primrec_int_natAbs) Primrec.id)
      (PrimrecPred.not (Primrec.eq.comp Primrec.id (Primrec.const 0)))
  exact h.decide.to_comp.comp (fst.comp qcodeC)

theorem allPosC : Computable allPos :=
  allC Computable.id (posTestC.comp (snd.comp snd)).to₂

theorem productP : Primrec (fun l : List ℚ ↦ l.product l) :=
  Primrec.list_flatMap Primrec.id (Primrec.list_map Primrec.fst
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂

theorem candidatesC : Computable candidates :=
  wordsP.to_comp.comp (productP.to_comp.comp ratiosC) Computable.id

theorem widthC : Computable width := Primrec.nat_mul.to_comp.comp (const 2) snd

theorem baseCostC : Computable₂ baseCost :=
  (p_baseCost Primrec.fst Primrec.snd).to_comp.to₂

theorem measureC : Computable measure := baseCostC.comp (massC.comp fst) snd

theorem rootCutC : Computable₂ rootCut :=
  (p_rootCut Primrec.fst Primrec.snd).to_comp.to₂

theorem boundC : Computable bound :=
  Primrec.nat_mul.to_comp.comp widthC (rootCutC.comp measureC snd)

theorem rootSizeC : Computable₂ rootSize :=
  (p_rootSize Primrec.fst Primrec.snd).to_comp.to₂

theorem spaceC : Computable space :=
  rootSizeC.comp ((p_collectCost Primrec.id).to_comp.comp measureC) snd

theorem powerCostC : Computable₂ powerCost :=
  (p_powerCost Primrec.fst Primrec.snd).to_comp.to₂

theorem sampleC : Computable₂ sample :=
  ((p_uniqueAt Primrec.id).to_comp.comp (Primrec.nat_add.to_comp.comp (measureC.comp fst)
    (powerCostC.comp (massC.comp snd) (snd.comp fst)))).to₂

theorem indexC : Computable₂ (fun t : Data × ℕ ↦ index t.1 t.2) :=
  (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (widthC.comp (fst.comp fst)) snd) (snd.comp fst)).to₂

end SparseRat.Power

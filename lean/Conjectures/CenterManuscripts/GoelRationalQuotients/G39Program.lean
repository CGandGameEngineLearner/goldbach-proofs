import Conjectures.CenterManuscripts.GoelRationalQuotients.G34Table
import Conjectures.CenterManuscripts.GoelRationalQuotients.G38Decide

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

open Computable Classical FieldSysCommon

theorem rowsC : Computable₂ (fun x i ↦ rowG (horizon x) (stride x) i) := by
  have c : Primrec (fun t : (ℕ × ℕ) × ℕ ↦ rowG t.1.1 t.1.2 t.2) :=
    Primrec.snd.pair (Primrec.ite
      (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.const 0) (Primrec.snd.comp Primrec.fst))
  exact (c.to_comp.comp (((horizonC.pair strideC).comp fst).pair snd)).to₂

theorem resultC : Computable result := by
  have step : Computable₂ (fun (x : Input) (p : ℕ × List AP) ↦
      bif decide (event x p.1) then rowG (horizon x) (stride x) p.1 :: p.2 else p.2) :=
    (Computable.cond (eventC.comp fst (fst.comp snd))
      (Primrec.list_cons.to_comp.comp (rowsC.comp fst (fst.comp snd)) (snd.comp snd))
      (snd.comp snd)).to₂
  have c := Primrec.list_range.to_comp.comp (Primrec.nat_add.to_comp.comp horizonC strideC)
  apply (foldC c (const []) step).of_eq
  intro x
  simp only [result,resultG,tableG,Bool.cond_decide]
end SparseRat

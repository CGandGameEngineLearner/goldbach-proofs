import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U03

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzIdx.
-/
/-!
# MzIdx
Shim over `Conjectures.CenterManuscripts.FieldMordellWeil.MathlibSelmerGroup`
adding `AddMonoidHom.card_ker_mul_card_range` and `AddMonoidHom.index_range_eq_card_ker`.

Adapted from Vilin97/MazurTheorem (Apache-2.0, `9327963d4ec14fba49c7b14b004fd00707ffc2e9`).
-/

theorem AddMonoidHom.card_ker_mul_card_range {G H : Type*}
    [AddGroup G] [AddGroup H] (φ : G →+ H) :
    Nat.card φ.ker * Nat.card φ.range = Nat.card G := by
  rw [Nat.card_congr
      (QuotientAddGroup.quotientKerEquivRange φ).toEquiv.symm,
    mul_comm]
  exact
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm

theorem AddMonoidHom.index_range_eq_card_ker {G : Type*}
    [AddGroup G] [Finite G] (φ : G →+ G) :
    φ.range.index = Nat.card φ.ker := by
  have h1 : φ.range.index * Nat.card φ.range = Nat.card G :=
    φ.range.index_mul_card
  exact
    Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (h1.trans φ.card_ker_mul_card_range.symm)

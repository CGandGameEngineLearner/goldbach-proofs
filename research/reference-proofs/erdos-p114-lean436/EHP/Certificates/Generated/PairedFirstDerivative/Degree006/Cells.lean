module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree006.Data

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

private theorem valid6_0_0 : ∀ y : Fin 36, valid6 0 y.val 0 := by
  decide +kernel

private theorem valid6_0_1 : ∀ y : Fin 36, valid6 0 y.val 1 := by
  decide +kernel

private theorem valid6_1_0 : ∀ y : Fin 36, valid6 1 y.val 0 := by
  decide +kernel

private theorem valid6_1_1 : ∀ y : Fin 36, valid6 1 y.val 1 := by
  decide +kernel

private theorem valid6_2_0 : ∀ y : Fin 36, valid6 2 y.val 0 := by
  decide +kernel

private theorem valid6_2_1 : ∀ y : Fin 36, valid6 2 y.val 1 := by
  decide +kernel

private theorem valid6_3_0 : ∀ y : Fin 36, valid6 3 y.val 0 := by
  decide +kernel

private theorem valid6_3_1 : ∀ y : Fin 36, valid6 3 y.val 1 := by
  decide +kernel

private theorem valid6_4_0 : ∀ y : Fin 36, valid6 4 y.val 0 := by
  decide +kernel

private theorem valid6_4_1 : ∀ y : Fin 36, valid6 4 y.val 1 := by
  decide +kernel

private theorem valid6_5_0 : ∀ y : Fin 36, valid6 5 y.val 0 := by
  decide +kernel

private theorem valid6_5_1 : ∀ y : Fin 36, valid6 5 y.val 1 := by
  decide +kernel

private theorem valid6_6_0 : ∀ y : Fin 36, valid6 6 y.val 0 := by
  decide +kernel

private theorem valid6_6_1 : ∀ y : Fin 36, valid6 6 y.val 1 := by
  decide +kernel

private theorem valid6_7_0 : ∀ y : Fin 36, valid6 7 y.val 0 := by
  decide +kernel

private theorem valid6_7_1 : ∀ y : Fin 36, valid6 7 y.val 1 := by
  decide +kernel

private theorem valid6_8_0 : ∀ y : Fin 36, valid6 8 y.val 0 := by
  decide +kernel

private theorem valid6_8_1 : ∀ y : Fin 36, valid6 8 y.val 1 := by
  decide +kernel

private theorem valid6_9_0 : ∀ y : Fin 36, valid6 9 y.val 0 := by
  decide +kernel

private theorem valid6_9_1 : ∀ y : Fin 36, valid6 9 y.val 1 := by
  decide +kernel

private theorem valid6_10_0 : ∀ y : Fin 36, valid6 10 y.val 0 := by
  decide +kernel

private theorem valid6_10_1 : ∀ y : Fin 36, valid6 10 y.val 1 := by
  decide +kernel

private theorem valid6_11_0 : ∀ y : Fin 36, valid6 11 y.val 0 := by
  decide +kernel

private theorem valid6_11_1 : ∀ y : Fin 36, valid6 11 y.val 1 := by
  decide +kernel

theorem heightsChecked6 (x y j : ℕ) : valid6 x y j := by
  apply PairedHeightTable.valid_of_cells
  change ∀ x : Fin 12, ∀ j : Fin 2, ∀ y : Fin 36, valid6 x.val y.val j.val
  rintro ⟨x,hx⟩ ⟨j,hj⟩ y
  interval_cases x <;> interval_cases j
  · exact valid6_0_0 y
  · exact valid6_0_1 y
  · exact valid6_1_0 y
  · exact valid6_1_1 y
  · exact valid6_2_0 y
  · exact valid6_2_1 y
  · exact valid6_3_0 y
  · exact valid6_3_1 y
  · exact valid6_4_0 y
  · exact valid6_4_1 y
  · exact valid6_5_0 y
  · exact valid6_5_1 y
  · exact valid6_6_0 y
  · exact valid6_6_1 y
  · exact valid6_7_0 y
  · exact valid6_7_1 y
  · exact valid6_8_0 y
  · exact valid6_8_1 y
  · exact valid6_9_0 y
  · exact valid6_9_1 y
  · exact valid6_10_0 y
  · exact valid6_10_1 y
  · exact valid6_11_0 y
  · exact valid6_11_1 y

end EHP.Certificates.PairedFirstDerivative

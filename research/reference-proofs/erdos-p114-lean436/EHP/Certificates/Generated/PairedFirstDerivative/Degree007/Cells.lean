module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree007.Data

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

private theorem valid7_0_0 : ∀ y : Fin 42, valid7 0 y.val 0 := by
  decide +kernel

private theorem valid7_0_1 : ∀ y : Fin 42, valid7 0 y.val 1 := by
  decide +kernel

private theorem valid7_1_0 : ∀ y : Fin 42, valid7 1 y.val 0 := by
  decide +kernel

private theorem valid7_1_1 : ∀ y : Fin 42, valid7 1 y.val 1 := by
  decide +kernel

private theorem valid7_2_0 : ∀ y : Fin 42, valid7 2 y.val 0 := by
  decide +kernel

private theorem valid7_2_1 : ∀ y : Fin 42, valid7 2 y.val 1 := by
  decide +kernel

private theorem valid7_3_0 : ∀ y : Fin 42, valid7 3 y.val 0 := by
  decide +kernel

private theorem valid7_3_1 : ∀ y : Fin 42, valid7 3 y.val 1 := by
  decide +kernel

private theorem valid7_4_0 : ∀ y : Fin 42, valid7 4 y.val 0 := by
  decide +kernel

private theorem valid7_4_1 : ∀ y : Fin 42, valid7 4 y.val 1 := by
  decide +kernel

private theorem valid7_5_0 : ∀ y : Fin 42, valid7 5 y.val 0 := by
  decide +kernel

private theorem valid7_5_1 : ∀ y : Fin 42, valid7 5 y.val 1 := by
  decide +kernel

private theorem valid7_6_0 : ∀ y : Fin 42, valid7 6 y.val 0 := by
  decide +kernel

private theorem valid7_6_1 : ∀ y : Fin 42, valid7 6 y.val 1 := by
  decide +kernel

private theorem valid7_7_0 : ∀ y : Fin 42, valid7 7 y.val 0 := by
  decide +kernel

private theorem valid7_7_1 : ∀ y : Fin 42, valid7 7 y.val 1 := by
  decide +kernel

private theorem valid7_8_0 : ∀ y : Fin 42, valid7 8 y.val 0 := by
  decide +kernel

private theorem valid7_8_1 : ∀ y : Fin 42, valid7 8 y.val 1 := by
  decide +kernel

private theorem valid7_9_0 : ∀ y : Fin 42, valid7 9 y.val 0 := by
  decide +kernel

private theorem valid7_9_1 : ∀ y : Fin 42, valid7 9 y.val 1 := by
  decide +kernel

private theorem valid7_10_0 : ∀ y : Fin 42, valid7 10 y.val 0 := by
  decide +kernel

private theorem valid7_10_1 : ∀ y : Fin 42, valid7 10 y.val 1 := by
  decide +kernel

private theorem valid7_11_0 : ∀ y : Fin 42, valid7 11 y.val 0 := by
  decide +kernel

private theorem valid7_11_1 : ∀ y : Fin 42, valid7 11 y.val 1 := by
  decide +kernel

theorem heightsChecked7 (x y j : ℕ) : valid7 x y j := by
  apply PairedHeightTable.valid_of_cells
  change ∀ x : Fin 12, ∀ j : Fin 2, ∀ y : Fin 42, valid7 x.val y.val j.val
  rintro ⟨x,hx⟩ ⟨j,hj⟩ y
  interval_cases x <;> interval_cases j
  · exact valid7_0_0 y
  · exact valid7_0_1 y
  · exact valid7_1_0 y
  · exact valid7_1_1 y
  · exact valid7_2_0 y
  · exact valid7_2_1 y
  · exact valid7_3_0 y
  · exact valid7_3_1 y
  · exact valid7_4_0 y
  · exact valid7_4_1 y
  · exact valid7_5_0 y
  · exact valid7_5_1 y
  · exact valid7_6_0 y
  · exact valid7_6_1 y
  · exact valid7_7_0 y
  · exact valid7_7_1 y
  · exact valid7_8_0 y
  · exact valid7_8_1 y
  · exact valid7_9_0 y
  · exact valid7_9_1 y
  · exact valid7_10_0 y
  · exact valid7_10_1 y
  · exact valid7_11_0 y
  · exact valid7_11_1 y

end EHP.Certificates.PairedFirstDerivative

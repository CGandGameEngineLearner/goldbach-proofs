import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55

namespace WattDS

open Erdos287.KuznetsovRadial Erdos287.BesselTransform

/-- The logarithmic diagonal estimate for the source test at a fixed level and index. -/
def DiagonalBound : Prop :=
  ∀ {N : ℕ} [NeZero N] (_hN : 0 < N) {n : ℕ} (hn : 0 < n),
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (hY : 1 ≤ Y),
      ‖ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (n : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY))
        (sourceLogTest Y hY).physical‖ ≤ C * (1 + Real.log (2 * Y))

end WattDS

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
 
theorem Conjectures.GeneralizedRamanujan.JordanTrace : (by
  classical
  exact ∀ (n : ℕ) (A N : Matrix (Fin n) (Fin n) ℂ), IsNilpotent N → Commute A N → ∀ k : ℕ, 0 < k → (A*N^k).trace=0) := by
  intro n A N hN hAN k hk
  exact (Matrix.isNilpotent_trace_of_isNilpotent
    ((hAN.pow_right k).isNilpotent_mul_left (hN.pow_of_pos hk.ne'))).eq_zero

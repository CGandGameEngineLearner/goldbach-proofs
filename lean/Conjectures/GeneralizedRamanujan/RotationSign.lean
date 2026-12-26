import Mathlib

theorem Conjectures.GeneralizedRamanujan.RotationSign : (by
  classical
  exact ∀ (d j : ℤ), 0 < d → (-1:ℤ)^(d*j).natAbs * (-1:ℤ)^((d-1)*j).natAbs = (-1:ℤ)^j.natAbs) := by
  intro d j hd
  have h : (d*j).natAbs = ((d-1)*j).natAbs + j.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, ← Nat.succ_mul]
    congr 1
    omega
  rw [h, pow_add, mul_right_comm, ← mul_pow]
  simp

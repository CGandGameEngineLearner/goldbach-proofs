import Mathlib
import Main
import Conjectures.TriangleLogSaving.Dy16.LiouvilleAPCore
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

/-!
The twisted Moebius estimate is GoldbachQuasiRh.q9r from
Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift, Apache-2.0.
The critical line input is LFunction_eq_zero_re from Main.
-/

namespace TriangleDensity

theorem liouville_progression : ∃ C : ℝ, 0 < C ∧
    ∀ q b l r : ℕ, 1 ≤ q → b.Coprime q → 1 ≤ l → l ≤ r →
    |∑ n ∈ (Finset.Icc l r).filter (fun n => n ≡ b [MOD q]),
      (-1 : ℝ) ^ n.primeFactorsList.length| ≤ C * (q : ℝ) ^ (2 : ℕ) * (r : ℝ) ^ (9 / 10 : ℝ) := by
  have hQ : GoldbachQuasiRh.q7f (1 / 2) := by
    intro q _ χ z _ hz₀ hz₁ hz
    exact (LFunction_eq_zero_re q χ z hz₀ hz₁ hz).le
  obtain ⟨C, hC, hM⟩ := GoldbachQuasiRh.q9r (Θ := 1 / 2) (eps := 1 / 20)
    le_rfl (by norm_num) hQ (by norm_num)
  apply liouville_progression_of_moebius C hC
  intro q X _ hX χ
  have he : GoldbachQuasiRh.q0a (1 / 2) + 1 / 20 = (4 / 5 : ℝ) := by
    norm_num [GoldbachQuasiRh.q0a]
  have hcop (n : ℕ) [Decidable (n.Coprime 1)] :
      (if n.Coprime 1 then (1 : ℂ) else 0) = 1 := ite_eq_left (Nat.coprime_one_right n)
  simpa only [hcop, mul_one, Complex.ofReal_zero,
    zero_mul, Complex.cpow_zero, Nat.cast_one, abs_zero, add_zero, he] using hM q 1 X hX χ 0

end TriangleDensity

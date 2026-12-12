import GbCommonPoissonAggregation
import GbActualFarGramShift

namespace GoldbachFiniteDualScaleFacts

open OAI OAI.ActualEisensteinCubic
open GoldbachActualSmallCommonFrequencyTail
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open scoped BigOperators

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- The exact cutoff belongs to the bounded frequency range uniformly for
every small common ideal and every one of its row divisors. -/
theorem finite_prefix_scales {Z k y : ℝ} (hZ : 1 < Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 1) (hy : 249 / 250 ≤ y) (hy' : y ≤ 1)
    (G E : Id) (hG : G ≠ 0) (hNG : N[G] ≤ Z ^ (17 / 20000 : ℝ)) (hE : E ∈ idealDivisors G) :
    let g := Real.logb Z N[G]
    let e := Real.logb Z N[E]
    let y₀ := y - g
    let x := 2 * y₀ - (k - e) + 1 / 500
    0 ≤ g ∧ g ≤ 17 / 20000 ∧ 0 ≤ e ∧ e ≤ g ∧
      Z ^ g = N[G] ∧ Z ^ e = N[E] ∧
      199 / 200 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ x ∧ x ≤ 2 * y₀ - k + 3 / 1000 ∧
      1 ≤ factoredDualCap Z k y G E ∧ factoredDualCap Z k y G E ≤ Z ^ 2 := by
  let g := Real.logb Z N[G]
  let e := Real.logb Z N[E]
  let y₀ := y - g
  let x := 2 * y₀ - (k - e) + 1 / 500
  have hz := zero_lt_one.trans hZ
  have hE0 : E ≠ 0 := by
    obtain ⟨A, h⟩ := (mem_idealDivisors hG).mp hE
    intro h0
    exact hG (by simpa [h0] using h)
  have hG1 := OAI.CompletedGauss.norm_at_least_one G hG
  have hE1 := OAI.CompletedGauss.norm_at_least_one E hE0
  have hEG : N[E] ≤ N[G] := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => hG (Ideal.absNorm_eq_zero_iff.mp h)))
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp ((mem_idealDivisors hG).mp hE)))
  have hg0 : 0 ≤ g := Real.logb_nonneg hZ hG1
  have he0 : 0 ≤ e := Real.logb_nonneg hZ hE1
  have heG : e ≤ g := Real.logb_le_logb_of_le hZ (zero_lt_one.trans_le hE1) hEG
  have hgP : Z ^ g = N[G] := Real.rpow_logb hz hZ.ne' (zero_lt_one.trans_le hG1)
  have heP : Z ^ e = N[E] := Real.rpow_logb hz hZ.ne' (zero_lt_one.trans_le hE1)
  have hg : g ≤ 17 / 20000 := (Real.rpow_le_rpow_left_iff hZ).mp (hgP.symm ▸ hNG)
  have hy0 : 199 / 200 ≤ y₀ := by unfold y₀; linarith only [hy, hg]
  have hy1 : y₀ ≤ 1 := by unfold y₀; linarith only [hy', hg0]
  have hx0 : 0 ≤ x := by unfold x; linarith only [hy0, hk', he0]
  have hx1 : x ≤ 2 * y₀ - k + 3 / 1000 := by unfold x; linarith only [heG, hg]
  have hx2 : x ≤ 2 := by linarith only [hx1, hy1, hk]
  exact ⟨hg0, hg, he0, heG, hgP, heP, hy0, hy1, hx0, hx1,
    Real.one_le_rpow hZ.le hx0, by
      change Z ^ x ≤ Z ^ (2 : ℕ)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hZ.le (by simpa using hx2)⟩

/-- For the actual shift f² e q², with e q generating G, the averaging
label acquires only the original label and common-ideal powers. -/
theorem physical_shift_power {Z ν g F E Q A : ℝ} (hZ : 1 ≤ Z)
    (hF : 0 ≤ F) (hE : 1 ≤ E) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hFcap : F ≤ Z ^ ν) (hG : E * Q = Z ^ g) (hAcap : A ≤ Z ^ (1 / 4000 : ℝ)) :
    A * (F ^ 2 * E * Q ^ 2) ≤ Z ^ (2 * ν + 2 * g + 1 / 4000) := by
  have hz := zero_lt_one.trans_le hZ
  have hE0 := zero_le_one.trans hE
  have hq : E * Q ^ 2 ≤ (E * Q) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hE hE0]) (by positivity)
  have hF2 := pow_le_pow_left₀ hF hFcap 2
  calc
    _ = A * (F ^ 2 * (E * Q ^ 2)) := by ring
    _ ≤ Z ^ (1 / 4000 : ℝ) * ((Z ^ ν) ^ 2 * ((E * Q) ^ 2)) := by
      gcongr
    _ = _ := by
      rw [hG, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hz.le,
        ← Real.rpow_mul hz.le, ← Real.rpow_add hz, ← Real.rpow_add hz]
      congr 1
      push_cast
      ring

#print axioms finite_prefix_scales
#print axioms physical_shift_power

end GoldbachFiniteDualScaleFacts

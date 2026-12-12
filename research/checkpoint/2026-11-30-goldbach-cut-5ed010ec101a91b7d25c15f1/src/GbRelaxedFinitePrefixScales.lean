import GbCommonPoissonAggregation
import GbActualFarGramShift

namespace GoldbachRelaxedFinitePrefixScales

open OAI OAI.ActualEisensteinCubic
open GoldbachActualSmallCommonFrequencyTail
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open scoped BigOperators

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- The exact cutoff belongs to the bounded frequency range uniformly for
every small common ideal and every one of its row divisors. -/
theorem relaxed_finite_prefix_scales {Z k y : ℝ} (hZ : 1 < Z)
    (hk : 7 / 8 ≤ k) (hk' : k ≤ 1) (hy : 181 / 200 ≤ y) (hy' : y ≤ 1)
    (G E : Id) (hG : G ≠ 0) (hNG : N[G] ≤ Z ^ (3 / 100 : ℝ)) (hE : E ∈ idealDivisors G) :
    let g := Real.logb Z N[G]
    let e := Real.logb Z N[E]
    let y₀ := y - g
    let x := 2 * y₀ - (k - e) + 1 / 500
    0 ≤ g ∧ g ≤ 3 / 100 ∧ 0 ≤ e ∧ e ≤ g ∧
      Z ^ g = N[G] ∧ Z ^ e = N[E] ∧
      7 / 8 ≤ y₀ ∧ y₀ ≤ 1 ∧ 0 ≤ x ∧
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
  have hg : g ≤ 3 / 100 := (Real.rpow_le_rpow_left_iff hZ).mp (hgP.symm ▸ hNG)
  have hy0 : 7 / 8 ≤ y₀ := by unfold y₀; linarith only [hy, hg]
  have hy1 : y₀ ≤ 1 := by unfold y₀; linarith only [hy', hg0]
  have hx0 : 0 ≤ x := by unfold x; linarith only [hy0, hk', he0]
  have hx2 : x ≤ 2 := by unfold x; linarith only [heG, hg, hy1, hk]
  exact ⟨hg0, hg, he0, heG, hgP, heP, hy0, hy1, hx0,
    Real.one_le_rpow hZ.le hx0, by
      change Z ^ x ≤ Z ^ (2 : ℕ)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hZ.le (by simpa using hx2)⟩

#print axioms relaxed_finite_prefix_scales

end GoldbachRelaxedFinitePrefixScales

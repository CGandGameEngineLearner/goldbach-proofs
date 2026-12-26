import Conjectures.Goldbach.SurplusAffineHingeMove.HPLowBound
import Conjectures.Goldbach.SurplusAffineHingeMove.HHarmonic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace NianAffineMove
open Filter Finset
noncomputable section

theorem integratedLow : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (s : ℕ) (S : Finset ℕ) (b : Bool) (h : ℝ),
    1 ≤ s → (s:ℝ)^2 ≤ Real.log N → |h| ≤ 1 →
    (∀ w ∈ S, 1 ≤ w ∧ w ≤ N ∧ smooth N s w ∧ w.primeFactors.card ≤ 2) →
    (∑ w ∈ S, harmonic N s w * ∫ t in (-4:ℝ)..4, swing b h (G N w) t) ≤ C * gain b h := by
  obtain ⟨C,hC,he⟩ := harmonic_third
  refine ⟨32*C, by positivity, ?_⟩
  filter_upwards [he] with N hN
  intro s S b h hs hs' hh hS
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hL : 0 < Real.log N := by nlinarith
  have hnn := Peel.gain_nn b h
  calc
    _ ≤ (∑ w ∈ S, harmonic N s w * (∏ p ∈ w.primeFactors, (u N p)^(1/3:ℝ))) *
        (32 * gain b h) := by
      rw [sum_mul]
      refine sum_le_sum fun w hw => ?_
      obtain ⟨hw1,hwn,_,hc⟩ := hS w hw
      have ht : 0 ≤ harmonic N s w :=
        mul_nonneg (oddEuler_positive _).le (by positivity)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht
      let D : ℝ := 4*gain b h*(∏ p ∈ w.primeFactors, (u N p)^(1/3:ℝ))
      calc
        _ ≤ ∫ _t in (-4:ℝ)..4, D := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((swing_G_cont b h N w).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) ?_
          intro z hz
          rw [Peel.left_eq N hw1]
          refine Peel.low_bound hL hc (Subset.rfl) ?_ hz.1 hh b
          intro p hp
          exact ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
            (Nat.le_of_dvd hw1 (Nat.dvd_of_mem_primeFactors hp)).trans hwn⟩
        _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; unfold D; ring
    _ ≤ C * (32 * gain b h) := mul_le_mul_of_nonneg_right
      (hN s S hs hs' (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1,(hS w hw).2.2.1⟩)) (by positivity)
    _ = _ := by ring

end
end NianAffineMove

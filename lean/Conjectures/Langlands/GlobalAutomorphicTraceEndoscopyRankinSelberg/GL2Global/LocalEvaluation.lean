
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.LocalCauchy
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace LanglandsAutomorphic.GL2Global.Local
open PowerSeries

def value (P : ℂ⟦X⟧) (u z : ℂ) : Prop :=
  HasSum (fun n => coeff n P * u^n) z

theorem value.linear {P : ℂ⟦X⟧} {u z : ℂ} (h : value P u z) (a : ℂ) :
    value (P * lin a) u (z * (1 - a*u)) := by
  unfold value at *
  have ht : HasSum (fun n => coeff (n+1) P * u^(n+1)) (z - coeff 0 P) := by
    apply (hasSum_nat_add_iff (f := fun n => coeff n P * u^n) 1).mpr
    simpa using h
  have hd := ht.sub (h.mul_right (a*u))
  have he : HasSum (fun n => coeff (n+1) (P * lin a) * u^(n+1))
      (z - coeff 0 P - z * (a*u)) := by
    apply hd.congr_fun
    intro n
    rw [lin_succ, pow_succ]
    ring
  have hsum := (hasSum_nat_add_iff (f := fun n => coeff n (P * lin a) * u^n) 1).mp he
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, lin_zero] at hsum
  convert hsum using 1
  ring

theorem correction_value (a b c d u : ℂ) :
    value (correction a b c d) u (1 - a*b*c*d*u^2) := by
  refine ((hasSum_ite_eq 0 (1 : ℂ)).sub (hasSum_ite_eq 2 (a*b*c*d*u^2))).congr_fun ?_
  intro n
  simp only [correction, map_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  split_ifs with h k <;> simp_all

def denominator {R : Type*} [CommRing R] (a b c d u : R) :=
  (1-a*c*u) * (1-a*d*u) * (1-b*c*u) * (1-b*d*u)

theorem evaluated {a b c d u z : ℂ}
    (h : HasSum (fun n => chi a b n * chi c d n * u^n) z) :
    z * denominator a b c d u = 1 - a*b*c*d*u^2 := by
  have hv : value (series a b c d) u z := by simpa [value, series] using h
  have e := (((hv.linear (a*c)).linear (a*d)).linear (b*c)).linear (b*d)
  rw [mul_assoc (series a b c d), mul_assoc (series a b c d),
    mul_assoc (series a b c d), ← den, cauchy] at e
  simpa only [denominator, mul_assoc] using
    HasSum.unique e (correction_value a b c d u)

theorem bound_chi (a b : ℂ) (n : ℕ) :
    ‖chi a b n‖ ≤ ((n : ℝ) + 1) * max ‖a‖ ‖b‖ ^ n := by
  unfold chi
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), max ‖a‖ ‖b‖ ^ n := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow, norm_pow]
      have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖a‖ ‖b‖) i)
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖a‖ ‖b‖) (n-i))
        (by positivity) (by positivity)).trans_eq (by rw [← pow_add, Nat.add_sub_of_le h])
    _ = _ := by simp

theorem converges (a b c d u : ℂ)
    (hr : max ‖a‖ ‖b‖ * max ‖c‖ ‖d‖ * ‖u‖ < 1) :
    Summable fun n => chi a b n * chi c d n * u^n := by
  let r := max ‖a‖ ‖b‖ * max ‖c‖ ‖d‖ * ‖u‖
  have hr' : ‖r‖ < 1 := by rw [Real.norm_of_nonneg (by unfold r; positivity)]; exact hr
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 2 hr').add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr').mul_left 2)).add
      (summable_geometric_of_norm_lt_one hr')
  apply Summable.of_norm_bounded h
  intro n
  rw [norm_mul, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (bound_chi a b n) (bound_chi c d n) (norm_nonneg _) (by positivity))
    (by positivity)).trans_eq ?_
  simp only [r, mul_pow]
  ring

theorem unramified (a b c d u : ℂ)
    (hr : max ‖a‖ ‖b‖ * max ‖c‖ ‖d‖ * ‖u‖ < 1)
    (hd : denominator a b c d u ≠ 0) :
    (∑' n, chi a b n * chi c d n * u^n) = (1 - a*b*c*d*u^2) / denominator a b c d u :=
  (eq_div_iff hd).mpr (evaluated (converges a b c d u hr).hasSum)

end LanglandsAutomorphic.GL2Global.Local

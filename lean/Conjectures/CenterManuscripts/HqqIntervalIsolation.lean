import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

theorem Conjectures.CenterManuscripts.HqqIntervalIsolation : (by
  classical
  exact let G := fun x : ℚ => (x^2-1)*(x^2-9)*(x^2-25); let M : ℚ → ℕ := fun x : ℚ => ∏ p ∈ ((G x).num.natAbs.primeFactors.filter fun p => 25 < p ∧ Odd ((G x).num.natAbs.factorization p)), p; let bound := fun H : ℝ => ∀ x : ℚ, G x ≠ 0 → Real.log (max (x.num.natAbs : ℝ) x.den) ≤ H * (M x : ℝ)^24; ∀ H : ℝ, 0 < H → bound H → ∀ B : ℕ, 1 < B → H + Real.log 16 < Real.log B → ∀ q u a b : ℚ, u ≠ 0 → G (16*q+8) ≠ 0 → M (16*q+8) ∣ u.num.natAbs → a ≤ q → q ≤ b → b-a < ((B:ℚ)^(u.num.natAbs^24))⁻¹ → ∀ z : ℤ, a ≤ (z:ℚ) → (z:ℚ) ≤ b → q = (z:ℚ)) := by
  intro G M bound H hH hh B hB hlog q u a b hu hg hm haq hqb hw z haz hzb
  let x : ℚ := 16*q+8
  let n := u.num.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hu)
  have hd := x.den_pos
  have hr : (16 : ℝ)*x.den < (B:ℝ)^(n^24) := by
    have hd' : (0 : ℝ) < x.den := by positivity
    have hl : Real.log x.den ≤ H * (n:ℝ)^24 := by
      have hm' : M x ≤ n := Nat.le_of_dvd hn hm
      calc
        _ ≤ Real.log (max (x.num.natAbs : ℝ) x.den) :=
          Real.log_le_log hd' (le_max_right _ _)
        _ ≤ H * (M x : ℝ)^24 := hh x hg
        _ ≤ _ := by gcongr
    have h1 : (1:ℝ) ≤ (n:ℝ)^24 := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 24 hn.ne')
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) hd'.ne', Real.log_pow, Nat.cast_pow]
    have ht := mul_lt_mul_of_pos_left hlog (show 0 < (n:ℝ)^24 by positivity)
    have hl' := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (show (1:ℝ) ≤ 16 by norm_num))
    linarith
  have hq : (16 : ℚ)*x.den < (B:ℚ)^(n^24) := by exact_mod_cast hr
  let w : ℤ := x.num - (16*z+8)*x.den
  have he : (w:ℚ) = (q-z)*(16*x.den) := by
    unfold w
    push_cast
    rw [← x.mul_den_eq_num]
    unfold x
    ring
  have hw' : |q-z| * (B:ℚ)^(n^24) < 1 := by
    apply (lt_div_iff₀ (by positivity : 0 < (B:ℚ)^(n^24))).mp
    rw [one_div]
    exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨by linarith only [hqb, haz],
      by linarith only [haq, hzb]⟩) hw
  have hw0 : w = 0 := by
    by_contra hw0
    have h1 : (1 : ℚ) ≤ |(w:ℚ)| := by exact_mod_cast Int.one_le_abs hw0
    rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 16*x.den)] at h1
    exact hw'.not_ge (h1.trans (mul_le_mul_of_nonneg_left hq.le (abs_nonneg _)))
  rw [hw0, Int.cast_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (by positivity))

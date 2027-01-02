import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.Sparsej4DyadicRestriction : ∀ (s : Finset ℕ) (x : ℕ → ℝ) (v C : ℝ), 0 < v → v ≤ 1 → 0 ≤ C →
  let f := fun t : ℝ => t^(1/5 : ℝ) * Real.log (3/t)^(4/5 : ℝ)
  (∀ i : ℕ, ∑ j ∈ s with v/2^(i+1) < |x j| ∧ |x j| ≤ v/2^i, x j^2 ≤ C * f (v/2^i)) →
  ∑ j ∈ s with |x j| ≤ v, x j^2 ≤ C * f v / (1-(1/2:ℝ)^(1/5:ℝ))^2 := by
  intro s x v C hv hv1 hC f hL
  have hv0 : v ≠ 0 := hv.ne'
  simp only [Finset.sum_filter] at hL ⊢
  set r : ℝ := (1/2:ℝ)^(1/5:ℝ) with hr
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.log 2 ≤ Real.log (3/v) := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hv]; linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : ∀ i : ℕ, f (v/2^i) ≤ f v * (((i:ℝ)+1) * r^i) := by
    intro i
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have e0 : v/2^i = v*(1/2:ℝ)^i := by rw [one_div_pow]; ring
    have e1 : ((1/2:ℝ)^i)^(1/5:ℝ) = r^i := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      ring_nf
    have e3 : 3/(v*(1/2:ℝ)^i) = 3/v*2^i := by
      rw [one_div_pow]; field_simp; try ring
    have e2 : Real.log (3/(v*(1/2:ℝ)^i)) = Real.log (3/v) + i * Real.log 2 := by
      rw [e3, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h3 : 0 ≤ Real.log (3/v) + i * Real.log 2 := by nlinarith [mul_nonneg hi h2.le]
    have h4 : Real.log (3/v) + i * Real.log 2 ≤ ((i:ℝ)+1) * Real.log (3/v) := by
      nlinarith [mul_le_mul_of_nonneg_left hA hi]
    have h5 : ((i:ℝ)+1)^(4/5:ℝ) ≤ (i:ℝ)+1 := by
      calc ((i:ℝ)+1)^(4/5:ℝ) ≤ ((i:ℝ)+1)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left hi) (by norm_num)
        _ = _ := Real.rpow_one _
    simp only [f]
    rw [e0, Real.mul_rpow (x := v) (y := (1/2:ℝ)^i) hv.le (by positivity), e1, e2]
    have h6 := Real.rpow_le_rpow h3 h4 (by norm_num : (0:ℝ) ≤ 4/5)
    rw [Real.mul_rpow (x := (i:ℝ)+1) (y := Real.log (3/v)) (by positivity) (by linarith)] at h6
    have h7 : 0 ≤ Real.log (3/v) ^ (4/5:ℝ) := Real.rpow_nonneg (by linarith) _
    have h8 : 0 ≤ v^(1/5:ℝ) * r^i := by positivity
    calc v^(1/5:ℝ) * r^i * (Real.log (3/v) + i * Real.log 2)^(4/5:ℝ) ≤ v^(1/5:ℝ) * r^i * (((i:ℝ)+1)^(4/5:ℝ) * Real.log (3/v)^(4/5:ℝ)) := mul_le_mul_of_nonneg_left h6 h8
      _ ≤ v^(1/5:ℝ) * r^i * (((i:ℝ)+1) * Real.log (3/v)^(4/5:ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 h7) h8
      _ = _ := by ring
  have hg : ∀ n : ℕ, (∑ i ∈ Finset.range n, ((i:ℝ)+1) * r^i) * (1-r)^2 = 1 - ((n:ℝ)+1) * r^n + n * r^(n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have hg2 : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i:ℝ)+1) * r^i ≤ 1/(1-r)^2 := by
    intro n
    rw [le_div_iff₀ (pow_pos (by linarith : (0:ℝ) < 1 - r) 2), hg]
    have h1 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : 0 ≤ r^n := by positivity
    have h3 := mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr r1.le)
    rw [pow_succ]; nlinarith
  have hfv : 0 ≤ f v := by
    simp only [f]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hv]; linarith)) _)
  have hS : ∀ n : ℕ, ∑ i ∈ Finset.range n, C * f (v/2^i) ≤ C * f v / (1-r)^2 := by
    intro n
    calc ∑ i ∈ Finset.range n, C * f (v/2^i) ≤ ∑ i ∈ Finset.range n, C * f v * (((i:ℝ)+1) * r^i) :=
          Finset.sum_le_sum (fun i _ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hk i) hC)
      _ = C * f v * ∑ i ∈ Finset.range n, ((i:ℝ)+1) * r^i := by rw [Finset.mul_sum]
      _ ≤ C * f v * (1/(1-r)^2) := mul_le_mul_of_nonneg_left (hg2 n) (mul_nonneg hC hfv)
      _ = _ := by ring
  have hT : ∀ n : ℕ, ∑ j ∈ s, (if |x j| ≤ v/2^n then x j^2 else 0) ≤ s.card * (1/2:ℝ)^n := by
    intro n
    have e0 : v/2^n = v*(1/2:ℝ)^n := by rw [one_div_pow]; ring
    have t0 : 0 ≤ (1/2:ℝ)^n := by positivity
    have t1 : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc _ ≤ ∑ j ∈ s, (1/2:ℝ)^n := Finset.sum_le_sum (fun j _ => by
          split_ifs with h
          · rw [e0] at h
            have ha := abs_nonneg (x j)
            have h' : |x j| ≤ (1/2:ℝ)^n := by nlinarith
            nlinarith [sq_abs (x j), ha, h', t1, t0]
          · exact t0)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hD : ∀ n : ℕ, ∑ j ∈ s, (if |x j| ≤ v then x j^2 else 0) ≤ ∑ i ∈ Finset.range n, ∑ j ∈ s, (if v/2^(i+1) < |x j| ∧ |x j| ≤ v/2^i then x j^2 else 0) + ∑ j ∈ s, (if |x j| ≤ v/2^n then x j^2 else 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine ih.trans ?_
      rw [add_assoc]
      apply add_le_add_right
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have q := sq_nonneg (x j)
      by_cases h1 : |x j| ≤ v/2^(n+1)
      · rw [if_pos h1]; split_ifs <;> linarith
      · rw [if_neg h1]; push_neg at h1
        by_cases h2 : |x j| ≤ v/2^n
        · rw [if_pos h2, if_pos ⟨h1, h2⟩]; linarith
        · rw [if_neg h2]; split_ifs <;> linarith
  have hmain : ∀ n : ℕ, ∑ j ∈ s, (if |x j| ≤ v then x j^2 else 0) ≤ C * f v / (1-r)^2 + s.card * (1/2:ℝ)^n :=
    fun n => (hD n).trans (add_le_add ((Finset.sum_le_sum (fun i _ => hL i)).trans (hS n)) (hT n))
  refine le_of_forall_pos_lt_add (fun e he => ?_)
  have hc : (0:ℝ) < s.card + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hc) (by norm_num : (1/2:ℝ) < 1)
  rw [lt_div_iff₀ hc] at hn
  have h1 := hmain n
  nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

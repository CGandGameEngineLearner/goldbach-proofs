import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi

/-!
Cut `L-goldbach-cut-6b830de51527ff5f7d222ea5` (route `linnik-all-range`).

Under the Dirichlet GRH hypothesis, every von Mangoldt initial-segment discrepancy
`∑_{n ≤ m} Λ(n) − m` with `m ≤ N` is at most `N / 100000` in absolute value, for every
even `N` above the route threshold.

Method: the GRH hypothesis is specialised to the trivial character modulo `1`, where
`DirichletCharacter.LFunction` is `riemannZeta`, so it becomes the Riemann hypothesis in the
half-plane form required by the accepted module `Conjectures.Goldbach.RhSchoenfeldPsi`
(Schoenfeld 1976, Theorem 10): `|ψ(x) − x| ≤ √x (log x)² / (8π)` for `x ≥ 73.2`.
For `74 ≤ m ≤ N` the right-hand side is bounded by `√N (log N)² / (8π)`, and the numeric
step (`log y ≤ 12 y^{1/12}`, then `y^{1/12} ≥ 70`) shows that this is at most `N / 100000`
for `N ≥ 70^12`, which the route threshold implies.  For `m ≤ 73` the elementary bound
`Λ n ≤ log n ≤ n` gives a discrepancy below `5402`, far below `N / 100000`.

The numeric step is adapted from the fleet proof of `L-goldbach-cut-bc46ba566725330f7755fcc9`.
-/

open scoped BigOperators

namespace Conjectures.Cuts.Task6b830de51527ff5f7d222ea5_aux

/-- `log x ≤ 12 x^{1/12}` for `x > 0` (adapted from the fleet proof of
`L-goldbach-cut-bc46ba566725330f7755fcc9`). -/
lemma log_le_twelve_mul_rpow (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 12 * x ^ (1 / 12 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 12 : ℝ))
  rw [Real.log_rpow hx] at h
  linarith

/-- The explicit Schoenfeld error is below `y / 100000` once `y ≥ 70^12`. -/
lemma sqrt_log_sq_div_le {y : ℝ} (hy : (70 : ℝ) ^ 12 ≤ y) :
    Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤ y / 100000 := by
  have hpos : (0 : ℝ) < y := by
    linarith [show (0 : ℝ) < (70 : ℝ) ^ 12 by positivity]
  have h1 : (1 : ℝ) ≤ y := by
    linarith [show (1 : ℝ) ≤ (70 : ℝ) ^ 12 by norm_num]
  set t : ℝ := y ^ (1 / 12 : ℝ) with ht
  have htpos : 0 < t := Real.rpow_pos_of_pos hpos _
  have ht12 : t ^ (12 : ℕ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  have ht70 : (70 : ℝ) ≤ t := by
    by_contra hlt
    have hlt' : t < 70 := lt_of_not_ge hlt
    have hp : t ^ (12 : ℕ) < (70 : ℝ) ^ 12 := pow_lt_pow_left₀ hlt' htpos.le (by norm_num)
    linarith
  have hlog : Real.log y ≤ 12 * t := by
    rw [ht]
    exact log_le_twelve_mul_rpow y hpos
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg h1
  have hsq : (Real.log y) ^ 2 ≤ (12 * t) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  have hsqrt : √y = t ^ (6 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  have hmul : Real.sqrt y * (Real.log y) ^ 2 ≤ t ^ (6 : ℕ) * (12 * t) ^ 2 := by
    rw [← hsqrt]
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg y)
  have hprod : Real.sqrt y * (Real.log y) ^ 2 ≤ 144 * t ^ (8 : ℕ) := by
    have heq : t ^ (6 : ℕ) * (12 * t) ^ 2 = 144 * t ^ (8 : ℕ) := by ring
    linarith
  have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
  have ht4 : (70 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht70 4
  have ht4' : (24010000 : ℝ) ≤ t ^ 4 := by
    have : (70 : ℝ) ^ 4 = 24010000 := by norm_num
    linarith
  have hpi : (24 : ℝ) ≤ 8 * Real.pi := by
    have := Real.pi_gt_three
    linarith
  have hprod4 : (24 : ℝ) * 24010000 ≤ 8 * Real.pi * t ^ 4 :=
    mul_le_mul hpi ht4' (by norm_num) (by positivity)
  have hkey : (14400000 : ℝ) ≤ 8 * Real.pi * t ^ 4 := by linarith
  have hkey' : 144 * t ^ (8 : ℕ) * 100000 ≤ t ^ (12 : ℕ) * (8 * Real.pi) := by
    have hmul := mul_le_mul_of_nonneg_right hkey (show (0 : ℝ) ≤ t ^ (8 : ℕ) by positivity)
    linear_combination hmul
  have hdiv : 144 * t ^ (8 : ℕ) / (8 * Real.pi) ≤ t ^ (12 : ℕ) / 100000 := by
    rw [div_le_div_iff₀ h8pi (by norm_num)]
    exact hkey'
  have hstep : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤
      144 * t ^ (8 : ℕ) / (8 * Real.pi) :=
    div_le_div_of_nonneg_right hprod h8pi.le
  linarith

end Conjectures.Cuts.Task6b830de51527ff5f7d222ea5_aux

theorem Conjectures.Cuts.Task6b830de51527ff5f7d222ea5 :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → ∀ x5 ≤ x2, |∑ x7 ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt x7 - ↑x5| ≤ ↑x2 / (100000 : ℝ) := by
  intro hGRH x2 hx2 _hEven x5 hx5
  have hRH : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    have h := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  have h70 : (70 : ℕ) ^ 12 ≤ x2 := by
    have h : (70 : ℕ) ^ 12 ≤ ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) +
        (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) + 1 := by norm_num
    omega
  have h70r : (70 : ℝ) ^ 12 ≤ (x2 : ℝ) := by exact_mod_cast h70
  by_cases hsmall : x5 ≤ 73
  · have hΛ : ∀ n ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt n ≤ (73 : ℝ) := by
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have h2 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hnpos
      have h3 : (n : ℝ) ≤ 73 := by exact_mod_cast (by omega : n ≤ 73)
      linarith
    have hsumle : (∑ n ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt n) ≤ 73 * 73 := by
      calc (∑ n ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt n)
          ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) x5, (73 : ℝ) := Finset.sum_le_sum hΛ
        _ = ((Finset.Icc (1 : ℕ) x5).card : ℝ) * 73 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 73 * 73 := by
            have hcard : (Finset.Icc (1 : ℕ) x5).card = x5 := by
              rw [Nat.card_Icc]; omega
            rw [hcard]
            have hx : (x5 : ℝ) ≤ 73 := by exact_mod_cast hsmall
            nlinarith
    have hsum0 : 0 ≤ (∑ n ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt n) :=
      Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
    have hx5r : (x5 : ℝ) ≤ 73 := by exact_mod_cast hsmall
    have hbig : (5402 : ℝ) * 100000 ≤ (x2 : ℝ) := by
      have : (70 : ℝ) ^ 12 = 13841287201 * 1000000000000 := by norm_num
      linarith
    have habs : |(∑ n ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt n) - (x5 : ℝ)| ≤
        5402 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  · have h74 : (74 : ℕ) ≤ x5 := by omega
    have h73 : (73.2 : ℝ) ≤ (x5 : ℝ) := by
      have h74r : (74 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast h74
      norm_num
      linarith
    have hsch := Conjectures.Goldbach.RhSchoenfeldPsi hRH (x5 : ℝ) h73
    rw [Nat.floor_natCast] at hsch
    have hx5le : (x5 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast hx5
    have hsqrtle : √(x5 : ℝ) ≤ √(x2 : ℝ) := Real.sqrt_le_sqrt hx5le
    have hlogle : Real.log (x5 : ℝ) ≤ Real.log (x2 : ℝ) := Real.log_le_log (by positivity) hx5le
    have hlog0 : 0 ≤ Real.log (x5 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ x5))
    have hsq : (Real.log (x5 : ℝ)) ^ 2 ≤ (Real.log (x2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog0 hlogle 2
    have hprod : Real.sqrt (x5 : ℝ) * (Real.log (x5 : ℝ)) ^ 2 ≤
        Real.sqrt (x2 : ℝ) * (Real.log (x2 : ℝ)) ^ 2 :=
      mul_le_mul hsqrtle hsq (by positivity) (by positivity)
    have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
    have hdiv : Real.sqrt (x5 : ℝ) * (Real.log (x5 : ℝ)) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt (x2 : ℝ) * (Real.log (x2 : ℝ)) ^ 2 / (8 * Real.pi) :=
      div_le_div_of_nonneg_right hprod h8pi.le
    have hnum := Conjectures.Cuts.Task6b830de51527ff5f7d222ea5_aux.sqrt_log_sq_div_le h70r
    linarith

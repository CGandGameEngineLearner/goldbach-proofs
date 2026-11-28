import Mathlib

/-!
# 拆题：L-goldbach-mertens-tail-js32（Mertens 素数倒数和尾项，Johnston–Starichkova 3.2）

把 `x > 10¹²` 上的双侧估计按尺度切成两段，各自成为可以独立攻克的闭命题：

* 中段 `10¹² < x ≤ exp 100`：用显式 Chebyshev 界/数值表逐段验证，下界与上界分开处理；
* 尾段 `x > exp 100`：用渐近展开（`log log x + M₀` 加小余项）一次性给出双侧估计。

两段拼起来恰好覆盖 `x > 10¹²`，再对 `x ≤ exp 100` 做一次分情形即得父题。
-/

-- child 1 zh: 中段（10¹² < x ≤ exp 100）上 Mertens 素数倒数和的单侧下界。
-- child 1 en: One-sided lower bound for the Mertens prime-reciprocal sum on the middle range 10¹² < x ≤ exp 100.
-- child 2 zh: 中段（10¹² < x ≤ exp 100）上 Mertens 素数倒数和的单侧上界。
-- child 2 en: One-sided upper bound for the Mertens prime-reciprocal sum on the middle range 10¹² < x ≤ exp 100.
-- child 3 zh: 尾段（x > exp 100）上 Mertens 尾项的双侧估计。
-- child 3 en: Two-sided Mertens tail estimate on the far range x > exp 100.

theorem Conjectures.Cuts.Cutf616588198ccc73de3337613
    (hMidLower : ∀ x : ℝ, (10 : ℝ) ^ 12 < x → x ≤ Real.exp 100 →
      Real.log (Real.log x) +
          (Real.eulerMascheroniConstant +
            ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) -
          (2.964e-6 : ℝ) / Real.log x
        ≤ ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hMidUpper : ∀ x : ℝ, (10 : ℝ) ^ 12 < x → x ≤ Real.exp 100 →
      (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ Real.log (Real.log x) +
            (Real.eulerMascheroniConstant +
              ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) +
            (6.836e-6 : ℝ) / Real.log x)
    (hTail : ∀ x : ℝ, Real.exp 100 < x →
      Real.log (Real.log x) +
          (Real.eulerMascheroniConstant +
            ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) -
          (2.964e-6 : ℝ) / Real.log x
        ≤ ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
      (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ Real.log (Real.log x) +
            (Real.eulerMascheroniConstant +
              ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) +
            (6.836e-6 : ℝ) / Real.log x) :
    (let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ));
      ∀ x : ℝ, (10 : ℝ) ^ 12 < x →
        Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤
            (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
          (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
            Real.log (Real.log x) + M0 + (6.836e-6 : ℝ) / Real.log x) := by
  dsimp only
  intro x hx
  by_cases h : x ≤ Real.exp 100
  · exact ⟨hMidLower x hx h, hMidUpper x hx h⟩
  · exact hTail x (lt_of_not_ge h)

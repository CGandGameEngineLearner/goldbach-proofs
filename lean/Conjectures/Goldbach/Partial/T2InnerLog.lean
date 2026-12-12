import Mathlib
import Conjectures.Goldbach.TypeI.T2Reduction

/-!
# T2 内层除子和的 `τ · log` 界

`T2` 的内层因子（`T2mainTerm` / `T2tailTerm` 共有的第二个因子）：

`In(U,V,n) = ∑_{d ∣ n, d ≤ U} μ(d) · ∑_{l ∣ n/d, l ≤ V} Λ(l)`。

本文件证 `|In| ≤ τ(n) · log n`。

**为什么不是 `≤ log n`**：逐项 `|ϖ_q| ≤ log q` 后要对 `∑_{q ∣ n} log q` 收口，而
`∑_{q ∣ n} log q = log ∏_{q ∣ n} q`；`n = 12` 时 `∏ = 1728`，早已大于 `12`。
精确式子是 `∑_{q ∣ n} log q = (τ(n)/2)·log n`（`q ↦ n/q` 配对），
但取 `τ(n)/2` 需要 `∏_{q ∣ n} q = n`，Mathlib 没有这条（`Nat.prod_divisors` 不存在），
所以这里只用更松的 `τ(n)`。常数非紧但邻域正确：`τ(n)` 因子在 Rankin 计数里本来就有
（`_work/typeI/T1Reduction-HANDOFF.md` L222）。
-/

namespace Conjectures.Goldbach.TypeI

open Finset

/-- `T2` 的内层除子和（`T2mainTerm` / `T2tailTerm` 共用的第二个因子）。 -/
noncomputable def T2inner (U V n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) *
      ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ V),
        ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) l)

/-- 内层和 = `∑_{q ≤ UV, q ∣ n} ϖ_q`（S1 的重排，直接消费 `T2inner_eq_sum_vaughanW`）。 -/
theorem T2inner_eq_sum_vaughanW' (U V n : ℕ) :
    T2inner U V n = ∑ q ∈ n.divisors.filter (fun q => q ≤ U * V), vaughanW U V q := by
  rw [T2inner]
  exact T2inner_eq_sum_vaughanW U V n

/-- **T1**：`|T2inner U V n| ≤ τ(n) · log n`（`n ≥ 1`）。 -/
theorem abs_T2inner_le_tau_mul_log (U V n : ℕ) (hn : 1 ≤ n) :
    |T2inner U V n| ≤ ((n.divisors.card : ℕ) : ℝ) * Real.log (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℕ) < n := hn
  rw [T2inner_eq_sum_vaughanW']
  -- `q ∈ n.divisors` ⇒ `1 ≤ q ≤ n`
  have hq_ge_one : ∀ q ∈ n.divisors, (1 : ℝ) ≤ (q : ℝ) := by
    intro q hq
    have hdvd : q ∣ n := (Nat.mem_divisors.mp hq).1
    have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hdvd hnpos
    exact_mod_cast hqpos
  have hq_le_n : ∀ q ∈ n.divisors, (q : ℝ) ≤ (n : ℝ) := by
    intro q hq
    have hdvd : q ∣ n := (Nat.mem_divisors.mp hq).1
    exact_mod_cast Nat.le_of_dvd hnpos hdvd
  have hlog_q_nonneg : ∀ q ∈ n.divisors, 0 ≤ Real.log (q : ℝ) := by
    intro q hq
    exact Real.log_nonneg (hq_ge_one q hq)
  calc |∑ q ∈ n.divisors.filter (fun q => q ≤ U * V), vaughanW U V q|
      ≤ ∑ q ∈ n.divisors.filter (fun q => q ≤ U * V), |vaughanW U V q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ n.divisors.filter (fun q => q ≤ U * V), Real.log (q : ℝ) :=
        Finset.sum_le_sum (fun q _ => abs_vaughanW_le_log U V q)
    _ ≤ ∑ q ∈ n.divisors, Real.log (q : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro q hq
          exact Finset.mem_of_mem_filter q hq
        · intro q hq _
          exact hlog_q_nonneg q hq
    _ ≤ ∑ q ∈ n.divisors, Real.log (n : ℝ) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        exact Real.log_le_log (by linarith [hq_ge_one q hq]) (hq_le_n q hq)
    _ = ((n.divisors.card : ℕ) : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end Conjectures.Goldbach.TypeI
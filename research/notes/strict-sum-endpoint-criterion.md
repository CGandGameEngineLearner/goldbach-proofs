# 严格素数和的端点判据 · Endpoint checks for strict prime sums

设 $S(x)=\sum_{p<x}w(p)$，其中 $p$ 为素数，权重可正可负。取自然数 $a<b$。若 $L,U$ 在 $[a,b]$ 上单调不减，且 $U$ 在该区间连续，则 $(a,b]$ 上的 $L(x)\le S(x)\le U(x)$ 等价于以下检查。

- 下界在 $a<p\le b$ 的素数点检查 $L(p)\le S(p)$，并在右端点检查 $L(b)\le S(b)$。
- 上界在 $a\le p<b$ 的素数点检查 $S(p)+w(p)\le U(p)$，并在左端点检查 `primePrefix w (a + 1) ≤ U a`。

在素数点 $p$，$S(p)$ 排除 $p$，而 $S(p^+)$ 包含 $p$。例如权恒为 1 时，$S(2)=0$，$S(2^+)=1$。在两个相邻素数之间，和保持常数。

## Mertens 素数倒数和

`mertens_intervals_iff` 将判据用于 $w(p)=1/p$。记 $A(x)=\log\log x+M$，其中 $M$ 可取 Meissel–Mertens 常数。取 $16\le a\le t\le b$，使用以下界函数。

| 区间 | 下界 | 上界 |
| --- | --- | --- |
| $(a,t]$ | $A(x)-2.964\times10^{-6}/\log x$ | $A(x)+2/(\sqrt{x}\log x)$ |
| $(t,b]$ | $A(x)-2.964\times10^{-6}/\log x$ | $A(x)+6.836\times10^{-6}/\log x$ |

证明给出这三个函数在 $[16,\infty)$ 上的单调性和连续性。取 $a=10^{10}$、$t=10^{12}$、$b=10^{15}$ 后，证明这个中段还需要两组素数端点估计。$x=10^{12}$ 处使用表中第一行的上界。[项目的 Mertens 母题](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/711b7b40132406e66c728fce4133eca342acce4a/research/problems/goldbach/routes/explicit-sieve-analytic-inputs/tasks/L-goldbach-mertens-premise-assembly.json) · [Johnston–Starichkova 引理 3.2 中的对数误差界](https://arxiv.org/html/2208.01229v3#S3.Thmtheorem2)

`Conjectures.Goldbach.StrictSumEndpointCriterion` reduces a bound over every real cutoff to the lower check before each prime enters the sum and the upper check immediately after it enters. `cells_iff` works with all integer cells. `support_iff` works with any marked indices outside which the sum is constant. `EndpointChecks` packages the prime and boundary inequalities. These declarations are in `StrictSumEndpointCriterion_aux`, except for the main theorem. The module uses Mathlib and has zero community dependencies.

## Lean 用例

```lean
import Conjectures.Goldbach.StrictSumEndpointCriterion

open Set Conjectures.Goldbach.StrictSumEndpointCriterion_aux

example (M : ℝ) :
    let w := fun p : ℕ => (1 : ℝ) / p
    let L := fun x : ℝ => Real.log (Real.log x) + M - 2964e-9 / Real.log x
    let U₁ := fun x : ℝ => Real.log (Real.log x) + M + 2 / (√x * Real.log x)
    let U₂ := fun x : ℝ => Real.log (Real.log x) + M + 6836e-9 / Real.log x
    (∀ x ∈ Ioc ((10^10 : ℕ) : ℝ) ((10^15 : ℕ) : ℝ), L x ≤ primePrefix w ⌈x⌉₊ ∧
      primePrefix w ⌈x⌉₊ ≤ (if ((10^12 : ℕ) : ℝ) < x then U₂ x else U₁ x)) ↔
      EndpointChecks w (10^10) (10^12) L U₁ ∧ EndpointChecks w (10^12) (10^15) L U₂ :=
  mertens_intervals_iff (10^10) (10^12) (10^15) (by norm_num) (by norm_num) (by norm_num) M

example : primePrefix (fun _ => (1 : ℝ)) 2 = 0 ∧
    primePrefix (fun _ => (1 : ℝ)) 3 = 1 := by
  have h₂ : primePrefix (fun _ => (1 : ℝ)) 2 = 0 := by
    unfold primePrefix
    rw [Finset.sum_filter]
    rw [show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ,
      show (1 : ℕ) = 0 + 1 by rfl, Finset.sum_range_succ]
    simp [Nat.not_prime_one, Nat.not_prime_zero]
  refine ⟨h₂, ?_⟩
  unfold primePrefix at h₂ ⊢
  rw [Finset.sum_filter] at h₂ ⊢
  rw [show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_range_succ, h₂]
  simp [Nat.prime_two]
```

## 核验

从仓库根目录运行下列命令。提交时本模块尚待纳入[线上受信模块索引](https://www.goldbach.tech/verified-imports.json)。

```sh
(cd lean && lake build Conjectures.Goldbach.StrictSumEndpointCriterion)
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.StrictSumEndpointCriterion --smoke
```

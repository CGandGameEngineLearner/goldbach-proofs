# Endpoint parameter bounds / 端点参数界

## Scope / 范围

This note documents the importable Lean module
`Conjectures.Goldbach.EndpointParameterBounds`. It packages the elementary range
calculation already used implicitly by the Pan–Ding endpoint reduction:

```text
τ(a, ε) = (a - 1) / a - ε
```

for `3/2 < a < 2` and
`0 < ε < (1/3) * ((a - 1) / a)`.

本说明记录可导入的 Lean 模块
`Conjectures.Goldbach.EndpointParameterBounds`。该模块把潘承洞–丁夏畦端点归约中
反复使用的参数区间计算整理成独立接口：在 `3/2<a<2` 且
`0<ε<(1/3)·((a−1)/a)` 时研究 `τ(a,ε)=(a−1)/a−ε`。

## Main theorem / 主定理

For the displayed range, the module proves

```text
2/9 < τ(a, ε) < 1/2
0 < (1 - τ(a, ε)) / τ(a, ε)
0 < log ((1 - τ(a, ε)) / τ(a, ε))
```

因此 `τ` 为正、严格小于 `1/2`，且对数比 `log((1−τ)/τ)` 不需要额外正性假设。
注意：潘–丁参数只保证 `τ>2/9`，并不能推出 Chen 任务中更宽自由变量范围的
`τ>1/3`。这两个量词范围不应混用。

## Reusable declarations / 可复用声明

Namespace `Conjectures.Goldbach.EndpointParameterBounds_aux`:

- `tau`: the parameter definition.
- `base_bounds`: `1/3 < (a-1)/a < 1/2`.
- `tau_gt_one_sub_mul`: the parameterized lower bound
  `(1-c)((a-1)/a) < τ` whenever
  `ε < c((a-1)/a)`.
- `tau_bounds`: the endpoint range `2/9 < τ < 1/2`.
- `ratio_pos`: positivity of `(1-τ)/τ`.
- `log_ratio_pos`: positivity of its logarithm.

The root theorem `Conjectures.Goldbach.EndpointParameterBounds` combines the
range and logarithmic positivity into one stable interface.

## Usage / 用法

```lean
import Conjectures.Goldbach.EndpointParameterBounds

example {a ε : ℝ} (ha1 : 3 / 2 < a) (ha2 : a < 2)
    (hε0 : 0 < ε) (hε : ε < (1 / 3 : ℝ) * ((a - 1) / a)) :
    let τ := Conjectures.Goldbach.EndpointParameterBounds_aux.tau a ε
    2 / 9 < τ ∧ τ < 1 / 2 ∧ 0 < Real.log ((1 - τ) / τ) :=
  Conjectures.Goldbach.EndpointParameterBounds ha1 ha2 hε0 hε
```

## Verification / 核验

```text
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.EndpointParameterBounds --smoke
```

Verification passed under pinned Lean 4.36.0 with zero community-module
dependencies, the allowed axiom set, and a successful import smoke test.

Status: source and proof are ready for public review. The module is not yet in
the deployed trusted-import snapshot.

# Ordered representations as a sum of powers / 幂和的有序表示数

`Conjectures.Goldbach.OrderedPowerSumFibers` depends only on Mathlib. Its community module dependency count is zero. It has been submitted for review. The activity's trusted module catalogue controls availability on the proof desk.

模块只依赖 Mathlib，社区依赖数为零。其他参与者可在含有本文件的检出版本中导入。研究台的可导入状态由受信模块目录决定。

## Bound / 计数界

Fix integers $b\ge 2$, $r\ge 0$ and $s\ge 0$. Count ordered lists of $r$ nonnegative exponents, allowing repetitions, with $\sum_i b^{e_i}=s$. Their number is at most
\[
r!\prod_{j=1}^r(1+\lfloor\log_b j\rfloor).
\]
For a nonempty list with largest exponent $m$, the total lies between $b^m$ and $r b^m$. This leaves at most $1+\lfloor\log_b r\rfloor$ choices for $m$. Remove one occurrence, choose its original position, and apply induction to the remaining list. The empty list represents precisely zero.

对六个二幂，这个与目标 $s$ 无关的上界为 $77{,}760$。先前的六幂位移证明使用 $518{,}400$。本模块把可能的最大指数数目缩减到 $1+\lfloor\log_b r\rfloor$，并直接给出任意底数与任意长度的精确表示集合。有限集 $D$ 中的目标因此总共最多排除 $|D|$ 乘以此界的有序列表。[Earlier six-power calculation / 此前的六幂证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6810#discussioncomment-20038808)

## Use / 用法

```lean
import Conjectures.Goldbach.OrderedPowerSumFibers

open Conjectures.Goldbach.OrderedPowerSumFibers_aux

example (s : ℕ) : (representations 2 6 s).card ≤ 77760 := by
  simpa only [six_binary_bound] using card_representations_le 2 6 s

example {b r s : ℕ} (hb : 1 < b) (l : List ℕ) :
    l ∈ representations b r s ↔ l.length = r ∧ total b l = s :=
  mem_representations hb l
```

The main theorem constructs the finite set using only standard library types in its statement. The `_aux` namespace exposes `representations`, `mem_representations`, `card_representations_le` and `card_targets_le` for direct use in proofs.

主定理的陈述只使用标准库类型。需要从一批列表中排除指定目标集时，可直接调用 `card_targets_le`。

## Verification / 核验

From the repository root, run the following commands with the pinned Lean and Mathlib versions.

```sh
(cd lean && lake build Conjectures.Goldbach.OrderedPowerSumFibers)
python3 .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.OrderedPowerSumFibers --smoke
```

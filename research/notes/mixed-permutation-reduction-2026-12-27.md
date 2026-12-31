<!-- Research note (AI-generated, 2026-12-27). NOT a proof submission. -->
<!-- This note records a formal reduction of the frozen task
     L-goldbach-li-liu-mixed-permutation to a single analytic inequality,
     the numerical evidence collected, and the routes already ruled out. -->

# `L-goldbach-li-liu-mixed-permutation`：归约、待证引理、数值证据、已排除路线

> 状态：**未解决**。归约已在 Lean 中编译通过；剩下的是一条解析估计 (S)。
> 本文档是 2026-12-27 这一轮工作的汇总，方便之后接着看。

---

## 0. 冻结目标

模块 `Conjectures.Goldbach.LiLiuMixedPermutation`（1423 分，open/ready）。

```
∀ t : ℕ, 3 ≤ t → ∃ σ : Equiv.Perm (Fin (t ^ 2)),
  (∑ i : Fin (t ^ 2), C t i (σ i)) < (t : ℝ) ^ 2
```

其中 `H := t ^ 4`，`p i j := 2 * (i.val * H + j) + 1`，

```
a j := if (p i j).Prime then 1 else 0
b j := if (2*m - p i j).Prime then 1 else 0
M   := (Σ j ∈ range H, a j) * (Σ j ∈ range H, b j)
R   := Σ j ∈ range H, a j * b j
D t m i := if M = 0 then 1 else max 0 (1 - 4*H*R / M)
C t i j := Σ m ∈ Ico (t^6) ((t+1)^6), D t m i ^ 2 * D t m j ^ 2
```

文字版：把 p 的取值区间 [1, 2t⁶) 切成 q = t² 个块，每块 H = t⁴ 个奇数。
`A_i = Σ a`、`B_i(m) = Σ b`、`R_i(m) = Σ a b`（`A_i` 与 m 无关）。
`D` 是“局部亏损”：`D>0 ⟺ R_i(m) < A_i B_i(m)/(4H)`。
要找置换 σ 使 `Σ_i C(i,σ(i)) < t²`。

---

## 1. 已在 Lean 中形式化的归约（编译通过）

文件：

- `goldbach-proofs-main/lean/Conjectures/Goldbach/LiLiuMixedPermutationReduction.lean`
- 副本 `goldbach-setup/LiLiuMixedPermutationReduction.lean`

命名空间 `Conjectures.Goldbach`，定理：

| 定理 | 陈述 |
|---|---|
| `LiLiuMixedPermutationD_nonneg` | `0 ≤ D t m i` |
| `LiLiuMixedPermutationD_le_one` | `D t m i ≤ 1` |
| `LiLiuMixedPermutation_cost_le_S` | `∀ σ, ∑ i, C t i (σ i) ≤ S t` |
| `LiLiuMixedPermutation_of_S` | `S t < t² → ∃ σ, ∑ i, C t i (σ i) < t²` |

其中

```
S t := Σ m ∈ Ico (t^6) ((t+1)^6), Σ i : Fin (t^2), (D t m i)^2
```

状态：`lake build` 成功；`#print axioms` 只依赖
`[propext, Classical.choice, Quot.sound]`，无 `sorry`。

编译注意：用 **窄 import**（875 个 Mathlib 缓存文件，而非全量 9117）：

```
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat
```

（`lake exe cache get <这些模块>` 只拉依赖锥。全量 Mathlib 缓存约 7–8 GB、9117 文件。）

---

## 2. 未完成的引理

### (S) —— 最直接的形式

```
(S)   S_t := Σ_{m ∈ [t^6,(t+1)^6)} Σ_{i<t^2} D(t,m,i)^2  <  t^2
```

由 `LiLiuMixedPermutation_of_S`，若 (S) 对某个 t 成立，则冻结目标对该 t 成立
（恒等置换就行）。t=3 是唯一例外（`S_3 = 89.16 > 9`），但显式置换
σ(i)=i+1 (mod 9) 的代价是 `0.06303 < 9`，可由有限核查处理。

### (T) —— 更弱的充分条件（用"随机置换"平均）

```
(T)   T_t := Σ_m (Σ_i D(t,m,i)^2)^2  <  t^4
```

因为对均匀随机置换 σ，`E[cost(σ)] = T_t/q`（`q=t²`）。所以 (T) 成立即存在
σ 使 cost < t²。**数值上 (T) 对 t=3 也成立**（68.79 < 81），所以 (T)
不需要 t=3 的特判。关系：`T ≤ t²·S`，且实测 t≥4 时 `a_m := Σ_i D² ≤ 1`
（t=3 时 max `a_m`=2），故 t≥4 时 `T ≤ S`。因此 (S) 是比 (T) 强的条件。

### 数值证据

| t | S_t | t² | S_t<t² | T_t | t⁴ | T_t<t⁴ | 缺陷块数 | 密度 | shift-1 代价 |
|---:|---:|---:|---|---:|---:|---|---:|---:|---:|
| 3 | 89.16 | 9 | 否 | 68.79 | 81 | 是 | 513 | 1.69e-2 | 0.0630 |
| 4 | 11.15 | 16 | 是 | 2.256 | 256 | 是 | 235 | 1.27e-3 | 0.000188 |
| 5 | 1.608 | 25 | 是 | 0.278 | 625 | 是 | 45 | 5.80e-5 | 0 |
| 6 | 0.0240 | 36 | 是 | 0.000573 | 1296 | 是 | 2 | 7.83e-7 | 0 |
| 7 | 0 | 49 | 是 | 0 | 2401 | 是 | 0 | 0 | 0 |
| 8 | 0 | 64 | 是 | 0 | 4096 | 是 | 0 | 0 | 0 |
| 9 | 0 | 81 | 是 | 0 | 6561 | 是 | 0 | 0 | 0 |
| 10 | 0 | 100 | 是 | 0 | 10000 | 是 | 0 | 0 | 0 |

- t=7,8,9,10 是**全 m 全 i 逐对枚举**（不是抽样）：分别 7,080,255；
  17,235,008；37,953,279；77,156,100 个 (m,i) 对，`D≡0`。
- 其他数据见 §4 程序文件。
- t=3 的 best（爬山）代价 0.00445；`shift-1` = 0.06303 < 9。
- t=4,5,6 存在代价恰为 0 的置换；`shift-1` 在 t=3..10 全是见证。

### (S) 的算术含义

由 Guth–Maynard 短区间素数定理（θ=2/3 > 17/30，对**所有** x），
`A_i ~ B_i(m) ~ 2H/log(2m)`，于是阈值

```
τ ≈ H/log²(2m),   而 E[R_i] ≈ 4 C_2 σ(m) H/log²(2m) ≈ 2.64 σ(m) τ .
```

所以 `D>0 ⟺ R_i < τ`，即：**某窗口内 2m 的哥德巴赫表示数掉到其局部均值的
约 38% 以下**。(S) 是要求这类“下尾”的总质量 `< t²`。

数值上最差的块：`min 4HR/(AB)` = 0.3152 (t=4)、0.3531 (t=5)；
最大的可到 ~12，说明 R_i 跨块波动超过一个数量级。
Poisson 模型会给 ~1% 的缺陷率，实际 t=5 只有 5.8e-5——真实表示数远比
Poisson 集中。

---

## 3. 已排除的路线

1. **均值 / 凸性**：只知道 `Σ_i R_i = G(2m)` 时，可以让少数块取 0、其余补偿，
   得到不了 `Σ D²` 的上界。（结构性自由度，不是估计粗糙。）
2. **一阶/二阶矩 + Chebyshev**：即使按 Poisson 的二阶矩也只能得到
   `#{R_i<τ} ≤ O(q)`，差一个数量级（需要 < t²/(6t⁷) 的密度）。
   更高阶矩需要 4 线性型相关，更难。
3. **反射结构**（`i ↦ m/H − i − 1`）：t=5 的 2 个有向共坏对都是反射对，
   但 t=4 的 22 个有向共坏对里只有 8 个是反射对。被数据否掉。
4. **共坏图 / 组合匹配**：已算出 co-bad 图（每点度数：t=4 最大 5，t=5 最大 2），
   存在完美匹配给出 cost-0 置换；但“为什么 co-bad 图稀疏”没有证明。
   Hall 条件：`|∩_{i∈S} B(i)| ≤ q − |S|`。
5. **按小素数余类分层**：t=4 的坏块计数在 mod 2/3/5 下没有规律
   （t=5 的 mod3 差 4 vs 20/21 是小样本噪声）。
6. **短区间素数定理 / 几乎处处型 Goldbach**（Baker–Harman–Pintz 等）：
   只给平均/几乎处处，挡不住“某个窗口全坏”；不重合。
7. **条件式**（SI-BV_θ、EH、uniform HL）：能一行推出 D=0，但题面是无条件、
   不可能加假设提交。并且 Huang–Li 的 EH⇒Goldbach 还要 μ-扭曲 EH，水平之和 >1。
8. **“窗口筛”预印本**（Zenodo 18567817）声称无条件正下界：
   其式 (77)「1_{n±m both prime} ≥ S⁻S⁺」把 sieve 下界误当作 prime 下界
   （奇偶障碍所在），**错**。
9. **换排列**：`shift-1`、`mul k`（t=4：k=2 可行）等查过；`shift-1` 数值上
   一直是最优候选之一（t≥5 代价 0）。
10. **"任意置换都行"的强条件**：就是 `S_t<t²` 本身。
11. **直接找 T_t<t⁴ 的反例**：没找到。
12. **有限情形**：t=3 的显式 σ=shift-1（0.06303<9）可单独由有限核查处理。
    尚未写成 Lean（需对 3367 个 m × 9 × 81 的无理权重求和，成本高）。

---

## 4. 文件索引（goldbach-setup/）

- `mixed-permutation-progress.md` — 逐轮尝试的原始记录（240 行）
- `LiLiuMixedPermutationReduction.lean` — 已编译的 Lean 归约
- `mixedperm_sbound.cpp` — S_t / T_t / 随机置换 / 缺陷块 统计（t=3..6）
- `mixedperm_full.cpp` — t=9,10 全量扫描（D≡0）
- `mixedperm_match.cpp` — hill-climbing 找最小代价置换
- `mixedperm_hall.cpp` — co-bad 图度数 / Hall 相关统计
- `mixedperm_reflpair*.cpp` — 反射结构验证（被否）
- `mixedperm_cands.cpp` — 各种 shift / mul 置换的代价
- `mixedperm_arith.cpp` — 缺陷 m 的 σ(m) 分布（平均 1.03 vs 全体 1.51）
- `v3-mixedperm.json`, `prepare-mixedperm.json` — 冻结题干
- 其余早期程序：mixedperm_test.py / mixedperm_check.cpp / mixedperm_ibins.cpp /
  mixedperm_am.cpp / mixedperm_posdump.cpp / mixedperm_support.cpp ...

---

## 5. 若要回来，第一步做什么

1. 读 `mixed-permutation-progress.md` 与本文档；
2. 目标 **只需证一个**：`S_t<t²`（强）或 `T_t<t⁴`（弱，且 t=3 也 hold）；
3. 数值复现：`mixedperm_sbound.cpp`；
4. 若要 Lean：`lake exe cache get <窄 import 的模块>`，再 `lake build ...`；
5. 若要写 t=3 有限证书：用小 `t` 的显式 σ=shift-1，先把 3367×9 个 `D` 值
   用有理区间估计做出来（目前没做）。

---

*生成于 2026-12-27（晚）。当前没有提交过任何 proof；该题保持 open。*

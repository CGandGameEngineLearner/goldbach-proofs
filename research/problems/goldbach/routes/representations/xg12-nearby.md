# XG12 的同余平移与新增出界 / Shifts and new exits for XG12

这里提议两项独立的有限命题，关联主台动态题 [L-goldbach-explorep-g-escape-density](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-explorep-g-escape-density)。两项均沿用 XG12 的集合 V 和出界数 E。变更集中的父题哈希来自研究台目录快照 `944da691d2d02f918c8112399310a7a406da20d1` 的题面，目录改动的基线则取本次上游 Git 提交。两条联系均为探索性质，父题不作为依赖。

## 审阅要点

- [同余邻域内的出界数](tasks/L-goldbach-dyn-nearby-exit.json)。T(v) 只按大素数 q 与 v 的模 3 余数是否不同来筛选，E(v) 保留全部出界边，包括小端为 3 的情形。前提在小端上要求每个长 h 的区间满足四个余类的下界。结论的同一个 m 必须同时控制 T(n) 和 T(m)，并且 E(m)≥E(n)。若 T(n)>0 则这样的 m 必有出界边。m 可以位于 n 的任一侧，也可以等于 n。
- [来自原先失配成员的出界数](tasks/L-goldbach-dyn-fresh-exit.json)。固定 F 后，先检查起点的补数非素及最大位移的上限，再数同一大素数在各位置的配对。b 为正整数，起点不计入 G。总使用次数的上界可用于限制成功次数过度集中在少数位置的情形。求这一总量的算术下界仍需独立输入。

## 核对例子

取 n = 63274。在第一题取 h = 120、k = 16、D = 30，小端检查范围到 255。在所有相应区间和指定余类上取最小值，得到 4。在第二题取 a = 2、H = 3、b = 4，固定 F = {63059, 63113, 63131, 63149, 63179, 63197}。

| v | T(v) | E(v) | 来自 F 的配对 A(i) |
| ---: | ---: | ---: | ---: |
| 63274 | 7 | 0 | 0 |
| 63286 | 7 | 6 | 5 |
| 63298 | 7 | 5 | 4 |

这组数用来核对下标与候选范围。例如 q = 63029 的补数从 245 变成素数 257，但 257 超过 63286 的平方根，不能计入 E。该 q 也不符合 F 的上限条件。起点零出界仅涉及有限输入，XG12 允许充分大之前存在例外。

## Scope and relationship to the route

Both statements use the original least-prime-factor exit test. The first asks for one nearby endpoint in the same residue class modulo 12, given lower bounds for primes in short intervals at the small end. The second bounds total uses of a fixed set of initially unpaired primes in terms of how many distinct positive shifts have at least b new pairs. Natural subtraction truncates at zero. The numerical check separates the full count E from contributions by this fixed set.

The dynamic parent is linked for exploration only. Neither task assumes its conclusion. A nearby hit leaves open the uniform lower bound at the prescribed even integer. The square-root cutoff here also differs from the two-sided square-root band in [dynamical hitting](dynamical-hitting.md). For analytic context, see [Koukoulopoulos, Primes in short arithmetic progressions, Theorem 1.1](https://arxiv.org/abs/1405.6592). No asymptotic prime-distribution theorem is part of either submitted statement.

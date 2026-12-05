# GRH 零点链的边界与推论

[中文研究路线](https://www.movan.tech/goldbach/?lang=zh#route=frontier-grh-and-zero-chains) · [English research route](https://www.movan.tech/goldbach/?lang=en#route=frontier-grh-and-zero-chains)

本路线只收**由本站已核验模块直接推出的推论命题**：冻结声明不含新的解析估计，只把已经核验的
GRH 零点链、三区分割与弧预算转移组合成可直接引用的命题。每题的冻结声明已在固定工具链
（Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）下用 `lake exe checklemma`
核验通过。

## 已核验的输入

| 任务 | 内容 | 在本路线中的用途 |
| --- | --- | --- |
| `L-goldbach-frontier-three-zone-split` | `minor n = (medCore n + medSkirt n) + deepMinor n`（对充分大的 n） | 把次弧拆成中带与深弧两部分 |
| `L-goldbach-frontier-grh-medium-zones` | GRH ⇒ 中带下界 `−εn ≤ (medCore n + medSkirt n).re` | 提供 GRH 下的中带控制 |
| `L-goldbach-frontier-grh-deep-equivalence` | GRH ⇒（分割 ⇒ 中带 ⇒ 深带 ⇒ 次弧总下界） | 把中带与深带合成为次弧总下界 |
| `L-goldbach-arc-major-floor` | `∃ c > 0, c·n ≤ (major n).re`（无条件） | 主弧的正比例下界 |
| `L-goldbach-arc-budget-transfer` | 主弧下界 ⇒ 次弧下界 ⇒ 二元哥德巴赫 | 把次弧下界换成素数对 |

## 本路线新增的推论题

| 任务 | 冻结声明 | 用途 |
| --- | --- | --- |
| `L-goldbach-frontier-grh-minor-floor` | GRH ⇒ 深带下界 ⇒ 次弧总下界 | GRH 下次弧下界只剩深弧一个输入 |
| `L-goldbach-frontier-grh-medium-residual-floor` | GRH ⇒ 次弧去掉深弧部分后仍有 `−εn` 下界 | 说明 GRH 下中带已完全受控 |
| `L-goldbach-frontier-grh-goldbach-transfer` | GRH ⇒ 深带下界 ⇒ 充分大偶数可写成两个素数之和 | 把整条 GRH 链压缩到深弧一个输入 |

## 尚未闭合的缺口

三题都停在同一处：**深弧（`deepMinor`）的无条件下界**。已证的 `L-goldbach-frontier-moment-antispike-bridge`
仍把「反尖峰转移」与「四阶矩」作为前提，而 `L-goldbach-frontier-antispike-shift-transfer`
与 `L-goldbach-frontier-deep-three-quarters-saving` 仍是开放任务。中带一侧同理：
`L-goldbach-frontier-skirt-medium-moduli`（`remSkirt` 下界）仍开放，它是无条件中带下界的
唯一缺口。因此本路线的三题都是 GRH 条件下的结论，**不构成**无条件次弧下界
`L-goldbach-arc-minor-saving` 的证明；反向推导正是在「GRH 前提」与「深弧下界」两处中断。

## 文献接口

GRH 条件写作全站统一的零点陈述
`∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2`，与 `L-goldbach-frontier-grh-medium-zones`
和 `L-goldbach-frontier-grh-deep-equivalence` 的冻结声明逐字一致，因此三题与既有 GRH 链共享
同一前提，可直接导入本站已核验模块。

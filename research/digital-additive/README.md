# 数字受限加法表示：局部障碍与精确计数

给定有限候选集，可以问两件事：模某个整数缺一类，会在傅里叶变换中留下多大的峰？从模 `b^j` 提升到模 `b^(j+1)`，有多少目标第一次失去全部候选配对？本工具包给出两个可直接调用的 Lean 入口，仅依赖 Mathlib。两者来自[数字集中心表示的研究](../../lean/Conjectures/Goldbach/DigitalCentralRepresentations.lean)，抽取来源为本地提交 `d572a0651c84`。这里的两个工具均无须 GRH。

| 要解决的问题 | 可调用的结果 | 最小示例 |
|---|---|---|
| 有限集 `P` 避开模 `d ≥ 2` 的零类 | [`RationalResonance.missing_class_peak`](NumberTheory/RationalResonance.lean) 给出某个非零模频率，其振幅至少为 `P.card / (d−1)`（实数除法）。 | `modThreePeak` 取 `P = {1,2,4,5}` 和 `d = 3`，得到振幅至少为 2。 |
| 计算某一层首次失去配对的目标数 | [`PairedDigitLoss.paired_level_exact`](Combinatorics/PairedDigitLoss.lean) 对按单元取奇素数窗口的模型成立。它把下一位相邻数字配对、分别取整后累加，所得数目恰等于损失目标数。若手头是任意有限候选集 `P` 和单个父剩余类，则用同文件的 `paired_charge_exact`。 | `firstDigitLoss` 用十进制数字表 `{0,2}` 的完整两位正目标 `{20,22}`，比较模 1 与模 10 的配对。 |

两个模块的完整命名空间以 `DigitalCentralArchive.` 开头。[两个调用例的 Lean 源码](Examples.lean) 展示了导入和参数。第二例取窗口参数 `L = 2`，两个目标共用窗口 `[8,11]`，其中只有奇素数 11。唯一的候选和 22 在模 1 时与两个目标都相容，模 10 时只与 22 相容。因此直接枚举的损失数为 1，示例证明分组公式也给出 1。

## 本地复验

从仓库根目录运行：

```sh
python research/digital-additive/verify.py
```

默认使用仓库的 `lean/` 及其中已缓存的 Mathlib。其他布局可传入 `--project <含有锁文件的Lean项目目录>` 和 `--lake <lake可执行文件的绝对路径>`。脚本从规范源码重建两个模块，在新的 Lean 进程中编译调用例，再核对三个入口和两个例子的公理。构建产物放在包内临时目录，运行结束后自动清理。

2026-12-01 本地复验通过，Lean 4.36.0，Mathlib `fc4f59e577fe`，退出码 0。上述五条声明的公理均为 `propext`、`Classical.choice`、`Quot.sound`。

## 适用范围

两份模块只导入 Mathlib。共振定理适用于避开零剩余类的任意有限自然数集。逐层计数定理给出损失的精确恒等式；将它用于例外集幂节省时，还需针对实际候选集估计右侧的损失数。

**English.** These Mathlib-only lemmas detect a nonzero rational Fourier peak when a finite set misses the zero residue class, and count exactly which targets lose all compatible pairs upon lifting the modulus by one digit. Run the command above with the repository’s pinned Lean and Mathlib cache to rebuild the two modules and examples and inspect their axiom dependencies.

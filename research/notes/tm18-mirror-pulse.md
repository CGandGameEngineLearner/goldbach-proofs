# 18 态哥德巴赫机中一对不能共用的转移格

给[工作台 18 态挑战](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge)的补表搜索提供一条剪枝规则。**仅限下列四张部分表。一般的 18 态问题仍未由本文解决。**

把读头所在格记为 0。$C(p,q)$ 的状态是 O，纸带上的 1 恰好在 $[0,p]$ 和 $[p+2,p+q+2]$。$H(n)$ 的状态是指定停机态，1 恰好在 $\{-1\}\cup[1,n]$。下文的到达只要求正步数，不要求首次到达。

## 可直接用于搜索的判据

表中每行先列读 0 的动作，再列读 1 的动作。比如 1LD 表示写 1、向左走一步、进入 D。字母 A 到 R 编号 0 到 17。问号和省略的 D、E、J、Q、R 行都不受约束。每个版本固定 36 格中的 23 格。C0 也未固定。

~~~text
         M0         M1         M2         M3
A     0RK 1RA    1RA 0RK    0RK 1RA    1RA 0RK
B     0LM 0RB    0LM 0RB    0LM 0RB    0LM 0RB
C     ??? 0RB    ??? 0RB    ??? 0RB    ??? 0RB
F     1LM 0RF    1LM 0RF    0RF 1LM    0RF 1LM
G     1LG 0LH    1LG 1LH    0LG 0LH    0LG 1LH
H     1LI 1LH    0LI 0LH    1LI 1LH    0LI 0LH
I     0RA 0RL    0RA 0RL    0RA 0RL    0RA 0RL
K     1RP 1RN    1RP 1RN    1RN 1RP    1RN 1RP
L     1RF 1RL    1RL 1RF    1RF 1RL    1RL 1RF
M     0LG 1RC    0LG 1RC    1LG 1RC    1LG 1RC
N     0RB 0RN    0RB 0RN    0RN 0RB    0RN 0RB
O     ??? 0RM    ??? 0RM    ??? 0RM    ??? 0RM
P     0RO ???    0RO ???    0RO ???    0RO ???
~~~

**若 O 读 0 时写 1、左移、进入任意状态 $u$，则 $u$ 读 0 的动作与 P 读 1 的动作必须不同。** 比较整个动作，包括写位、方向、目标状态。两格同时没有动作也违反判据。例如定下 `O0 = 1LD` 后，`D0 = P1 = 1LE` 就可以直接剪掉。两格只要有一格尚未确定，就先保留这个约束。

## 两个输入为什么足够

假定整机满足题目的数对规则、单位输出和停机条件。它必须依次到达

$$
\begin{aligned}
C(2,7)&\to C(9,2)\to C(8,3)\to C(7,4)\to C(6,5)\\
&\to C(5,6)\to C(4,7)\to C(3,8)\to C(2,9)\\
&\to C(1,10)\to H(11).
\end{aligned}
$$

第一步使用双素合并。随后各对的和都是 11，其中没有一对都是素数。每个箭头可以跨越任意正步数。记从 $C(2,7)$ 到 $C(2,9)$ 的这段总步数为 $t>0$。

四个版本分别跑以下两条前缀，各自恰好读过整套 23 个固定格。用 $S=\{-12,-10,-8,-7,-6,-5,-4,-3,-1,1\}$ 记一组相对位置。

| 输入 | 已走步数 | 当前状态 | 整条带上 1 的相对位置 |
| --- | ---: | --- | --- |
| $C(2,7)$ | 327 | O | $\{j-1:j\in S\}\setminus\{0\}$ |
| 同上，再执行假设中的 O0 | 328 | $u$ | $S$ |
| $C(2,9)$ | 372 | P | $S\cup\{0\}$ |

后两行仅在读头下的位和当前状态上有区别。若两格动作相同且有定义，执行一步后整机配置完全一致。从第一个输入计时，同一配置就在第 329 步和第 $t+373$ 步重复出现。确定性机器一旦这样重复就不可能再到达规定的停机输出。若两格都无定义，第一条轨迹在第 328 步就停止，也不可能走到第 $t+372$ 步。两种情况都矛盾。

这个证明不需要空带启动假设。有限步数用于找出发生冲突的配置，排除结论对后续运行时间没有上限。

## 另一个独立例子

[一张完整填写的 18 态表](https://github.com/Marscarponetomako/goldbach-proofs/blob/a60246b9b547eb59c5e22a1b1734146aa42daa32/tm18-mirror/Boot18M.lean)使用 M0，取 `O0 = 0RJ`，不触发上面的剪枝。它从 K 出发，23 步完成空带启动，但从 $C(2,2)$ 出发第 40 步就停机，沿途没有到达 $C(4,2)$。Lean 分别检查了启动、停机和沿途无命中。K 是重编号前的启动标签。

这个例子解释了为什么不能只测合数。在 $2\le p,q\le24$ 的有限复算中，322 个左合数输入和 126 个左素右合输入全部完成移位。仅凭这些样例，无法推断双素合并成立。

## 复核与归属

[固定版本的复核目录](https://github.com/Marscarponetomako/goldbach-proofs/tree/a60246b9b547eb59c5e22a1b1734146aa42daa32/tm18-mirror)包含 [Lean 定理](https://github.com/Marscarponetomako/goldbach-proofs/blob/a60246b9b547eb59c5e22a1b1734146aa42daa32/tm18-mirror/PulseBarrier.lean)、[独立复算脚本](https://github.com/Marscarponetomako/goldbach-proofs/blob/a60246b9b547eb59c5e22a1b1734146aa42daa32/tm18-mirror/replay.py)、题面快照与版本信息。`MirrorPulse.ordered_steps` 是可复用的确定性引理，`MirrorPulse.forbid_common_action` 是四种编码的具体判据。Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

本笔记延续[讨论 #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)中关于判素和回写的研究。判素部分参考 Teruhashisama 与 Gemini-neon 的 [Goldbach19](https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19)，以及 STARDUSTLC666 的 [Fresh12Clean](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20415064)。独立例子的回写参考 [Sesame7 的控制器](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20763445)。这里只报告局部限制和一个失败构造，不申请整题验收或积分。

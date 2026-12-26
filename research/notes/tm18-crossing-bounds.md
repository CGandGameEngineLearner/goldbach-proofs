# 哥德巴赫图灵机最少要几个状态？过界记录给出的限制

[工作台 18 态挑战](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge)仍未由这项工作解决。沿用同一套行为要求，把状态数改为变量，记最小值为 $k_{\min}$。这里有两种证据强度。

| 结论 | 复核范围 |
| --- | --- |
| $5\le k_{\min}\le19$ | [本地 Lean 证明](https://github.com/Marscarponetomako/goldbach-proofs/tree/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence/five)排除至多四态，并复用 [SESZFY 的 19 态构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20562665) |
| $7\le k_{\min}\le19$ | [六态全表搜索](https://github.com/Marscarponetomako/goldbach-proofs/tree/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence/six)还需信任 C 枚举、剪枝和 Python 证书验证，未在 Lean 重放整棵树 |

这两行都没有断言下界可达。以下说明三个可供后续构造或排除工作使用的结论。所有附件是本地研究记录，未作工作台整题验收。

## 比较的是哪一类机器

记 $C(p,q)$ 为入口态下的两个一元块，长度分别为 $p+1$ 和 $q+1$，中间隔一个 0，读头在第一块最左格。记 $H(n)$ 为指定停机态下的输出，读头读 0，左邻为 1，右侧连续 $n$ 个 1，其余为空。

从空带的 0 号状态必须到达 $C(2,2)$。对所有 $p,q\ge2$，若两者都是素数则须到达 $C(p+q,2)$，否则须到达 $C(p-1,q+1)$。对 $q\ge2$，还须从 $C(1,q)$ 到达 $H(q+1)$。每段要求正步可达，终点可以平移，入口态与停机态不同，所有 $H(n)$ 都必须停机。参见[题面快照](https://github.com/Marscarponetomako/goldbach-proofs/blob/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence/five/statement.txt)。

**四态的排除。** 从空带沿规则串起 16 段正步运行，得到至少 16 个有效动作。这里没有给启动时间设上限。从 $H(3)$ 反查前驱，若倒查七步仍有可能则保留。生成器留下 8,096 张表，每张有三个可能入口。对各分支，选一段必需的运行，给出一个包含终点、对每一步的前驱封闭、却不包含起点的正则集合。若这段运行存在，沿路径倒推即得矛盾。Lean 同时核对分支覆盖，结论见 [StateRange.boundsFive](https://github.com/Marscarponetomako/goldbach-proofs/blob/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence/five/BoundsFive.lean)。

## 过界记录的秩可以超过状态数

在纸带上选一条分界线，每次读头越线只记录落入的状态，组成字 $w$。给定任意 $d$，存在一次必停运行和一条分界线，使 $w$ 有两段起始方向相同、连续 $d$ 项相同的记录，紧接着的第 $d+1$ 项不同。两个后继都真实发生。运行和分界线允许随 $d$ 改变。

取两个后继中的一个状态 $c$，令 $u_i$ 表示第 $i$ 项是否为 $c$。对 $0\le a<|w|$、$0\le b\le d$，在下标有效处填入

$$H_{ab}=u_{a+d-b}.$$

其余格任意补全。将从两段起点开始的各 $d+1$ 行对应相减，得到上三角部分为零、对角线为同一个 $\pm1$ 的方阵。因此在任意域上，补全后的矩阵秩都等于 $d+1$。

取 $d=19$，连已知的 19 态机也能产生秩 20 的矩阵。**这个秩不能直接作为控制状态数的下界。** 还有一个更强的现象。即使规定两次过界时头位、状态和任意预先固定半径内的纸带完全相同，未来仍可能分开。首次发出不同状态的那一侧，在两次到达时就有一格远处纸带不同。详见 [CrossRay.unbounded 与 CrossRay.many](https://github.com/Marscarponetomako/goldbach-proofs/tree/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence/crossing)。

## 一个可以直接用来筛选控制器的条件

运行 $C(2,8)$ 和 $C(3,8)$，两者按规则分别停在 $H(10)$、$H(11)$。**至少一次运行中有两个右移步骤落入不同的控制状态。** 这里不要求它们穿过同一条线。

若各次运行都只有一种右移到达状态，第一次右移前所见的纸带相同，故两次用的是同一个状态。对首项为素数的必停输入，读头必须访问整个输入右边的第一格空白。否则把第二项延长成足够大的素数，运行仍会原样停机，末尾四个连续的 1 从未改变，无法实现双素更新所需的末端三个 1。在右移只能进入一个状态的假设下，访问这格空白又迫使终止头位比起点至少靠右三格。于是可对齐两条输入相同的右侧纸带。每次从左边回来都只能带回同一状态，右侧演化会给出相同的终止右侧带，与输出长度相差一冲突。

[East.two](https://github.com/Marscarponetomako/goldbach-proofs/tree/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence/east) 将 8 推广为任意满足 $q,q+1$ 都是合数的 $q\ge2$。它约束的是右移可用的状态，不能直接加到总状态数下界上。

## 两张部分构造各排除了什么

| 参考表 | 程序排除的范围 |
| --- | --- |
| [Sesame7 的 17 态成对更新表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20763445) | 新增一行且两格免费。保留入口 O 至少要改原表 4 格，允许更换入口至少要改 3 格。启动和指定停机状态可任选。[复算](https://github.com/Marscarponetomako/goldbach-proofs/tree/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence/extension17) |
| [Sesame7 的提前一个余数判素表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20769045) | 固定 D0 为 `0RO`，只保留两个额外工作态时，17 态的 64 个分片均排除。剪枝后进入完整检查的赋值有 1,231,128,825 个，附 19,524 份剩余候选证书。[复算](https://github.com/Marscarponetomako/goldbach-proofs/tree/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence/early17) |

两行使用不同的基表。第一行不排除改动更多的解。第二行没有覆盖第三个额外工作态可用的 18 态情形。程序超时不计作反证。后续如要沿第二张表继续，需允许其他指令跳入新增状态，仅在原表末尾追加两格无法覆盖这个范围。

## 复核与归属

[固定版本的复核资料](https://github.com/Marscarponetomako/goldbach-proofs/tree/eb0e9192ec3b095c211c816db522e7e97ee9f5fa/tm18-evidence)包含源码、命令、证书和校验值。Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。检查了 41 个界限证明模块和两份独立的过界与右移证明，公理输出只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。脚本重放剩余证书与重新运行 C 枚举分别给出命令。

19 态上界归 SESZFY 的公开构造，判素部分承接 Teruhashisama、Gemini-neon 和 [Google DeepMind Cryptids](https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19)。过界定义和路径工具沿用 [Sesame7 的工作](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20678728)。两张受限表承接 STARDUSTLC666 的 Fresh12Clean。本文的计算排除不改变这些原构造的归属。

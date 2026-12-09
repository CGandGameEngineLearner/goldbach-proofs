# Erdős 第 963 题的渐近式与有限规模归约

对有限实数集 $S$，令 $D(S)$ 为其子集中所有子集和互异者的最大大小。令 $f(n)$ 为所有 $n$ 元实数集的 $D(S)$ 的最小值。登记题要求 $f(n)/\log_2 n\to1$，同时要求每个 $n\ge1$ 都有 $f(n)\ge\lfloor\log_2 n\rfloor$。下文证明第一项，给出整条冻结命题的二次幂规模归约，并在新的一档证明 $f(n)\ge6$ 对所有 $n\ge62$ 成立。[登记题](https://www.goldbach.tech/problems/erdos/api/task?lemma=L-erdos-p963)

## 渐近式

Plasma AI 的 L22 定理给每个非空有限实数集提供一个子集，所有子集和互异且大小至少为 $\log_2 n-\log_2(1+\log_2 n)$。这里使用其公开的七个 Lean 模块。`Erdos963NearLog.lean` 将它们合为一份可在本项目独立核验的文件，保留原命名空间。原代码采用 Apache-2.0 许可。[L22 证明及复核记录](https://erdosproblems.ai/wiki/theory/number_theory/L22_near_logarithmic_dissociated_subset/_proof) · [固定版本源码](https://github.com/plasma-ai/erdos/tree/5c555a89c6305fa110d3280c5e3561bfaff946da/lean/Erdos/Problem963)

上界使用 $S=\{0,1,\ldots,n-1\}$。若它含有 $k$ 元子集且所有子集和不同，则 $2^k$ 个整数都在 $[0,kn]$ 中。由 $2^k\le kn+1$ 和 $k\le n$ 得 $k\le1+2\log_2 n$。代回原计数式，对 $n\ge2$ 得
$$
 f(n)\le \log_2 n+2+\log_2\log_2 n .
$$
上下界同除以 $\log_2 n$ 后趋于 1。参考证明也验证了冻结题面中两个自然数极值都能达到，以及连续整数例中不同子集到整数和的单射。`first_conjunct` 给出该题面第一项的无条件结论。[参考证明](../reference-proofs/erdos-963/Erdos963Dyadic.lean) · [连续整数例的出处](https://erdosproblems.ai/wiki/problems/number_theory/E0963)

## 二次幂规模

整条登记命题等价于下述断言。对于每个 $k\ge0$，任意 $2^k$ 元实数集都有一个 $k$ 元子集，其所有子集和互异。正向在 $n=2^k$ 处应用精确下界。反向在任意 $n\ge1$ 元集合中取一个 $2^{\lfloor\log_2 n\rfloor}$ 元子集，并使用 $D$ 对包含关系的单调性。`frozen_iff_dyadic` 左端保留完整登记字符串，其 UTF-8 SHA-256 为 `4254a088cbcfe8ce29ea76fd0f1d5e083a86486ce43b450564413a1235aeb671`。

## 任意 62 个实数都含六个子集和互异的数

任意十七个不同的正奇数中都能选出六个数，使其 64 个子集和两两不同。先改变各数的符号，将其分配到模 16 的四个剩余类。相邻两类分别有七点时，六角形及其中心给出互相冲突的正差界。十七点的证明还须排除相邻两类各有六点和七点的两种次序，两个方向分别有独立的计算。[十八点证明](../reference-proofs/erdos-963/OddEighteen.md) · [十七点证明](../reference-proofs/erdos-963/OddSeventeen.md) · [六点在前](../reference-proofs/erdos-963/SixBeforeHexagon.md) · [七点在前](../reference-proofs/erdos-963/HexagonBeforeSix.md)

无六元解的正整数集合除以公共的二次幂后，至多有 16 个奇数。任一偶数耗散子集可以追加一个奇数，故偶数部分的耗散维数至多为四。Plasma 的相应上界是 14 个正数。因此每个无六元解的正数集至多有 30 项。将整数模型分为正数、负数和零可得，对于任意 $n\ge62$ 都有 $f(n)\ge6$，逐点猜想下界已覆盖至 $127$。同一十七点界还把 Plasma 的内在秩结果从秩亏至多三推广到至多四。[整数模型及四维的 14 点界](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch) · [内在秩推论](../reference-proofs/erdos-963/IntrinsicRankDefectFour.md)

Lean 已验证实数与整数在每个基数和目标维数上的双向规约、两个相邻剩余类的六元见证、占用数的有限分类，以及八点中取仿射耗散五点和七点例外的六角形分类。在十七点的整体论证中，这些引理通过上面的数学证明相连。[整数与实数规约](../reference-proofs/erdos-963/Erdos963SixtyFour.lean) · [相邻类及占用数](../reference-proofs/erdos-963/AdjacentClassesReplay.md) · [仿射引理](../reference-proofs/erdos-963/OrderedAffine.md)

## 任意 128 个实数都含七个子集和互异的数

一个正奇数集若没有七元耗散子集，至多含 33 个数。证明按模 16 的四个符号类分别处理。四类均非空时，有限占用表只有 $(5,8,11,10)$ 能达到 34；相邻八点和十一点两部分对同一四元组给出矛盾的平行四边形条件。证明另行覆盖含空类的情形。程序只需整数和有理数运算。Plasma 的八点、十四点以及七点六角形仿射结果给出所用的基础界。[33 个正奇数界](../reference-proofs/erdos-963/thirty-three-odd/OddThirtyThree.md) · [四类占用核查](../reference-proofs/erdos-963/thirty-three-odd/four_cells_final.py) · [Plasma 的十四点证明](https://erdosproblems.ai/wiki/research/erdos_963/affine_fourteen)

结合偶数部分至多 30 项，所得正数上界为 63，实数上界为 127。因此每 128 个不同实数必含七元耗散子集，逐点猜想下界 $f(n)\ge\lfloor\log_2 n\rfloor$ 已连续覆盖 $1\le n\le255$。下一档从 256 个实数中取八个数。此前 136 点的较短论证亦保留可供比较。[较短的 136 点证明](../reference-proofs/erdos-963/SevenBound.md)

上述 128 点结论有完整的数学证明和三份精确复算程序。Lean 核验了任意整数或实数的八取五、十四取六仿射结论，五/六点共同三元和的锐界，后继剩余类的集合表示，以及把正奇数界与正数界推到任意实数的通用定理。全部步骤尚未连成一个无外部数学输入的 128 点 Lean 定理。[实数仿射引理](../reference-proofs/erdos-963/Erdos963RealAffine.lean) · [后继类重放](../reference-proofs/erdos-963/SuccessorReplay.md) · [奇偶规约](../reference-proofs/erdos-963/Erdos963ParityLift.lean)

## 八个正奇数的精确门槛

任意八个不同的正奇数中都有五个，其 32 个子集和互异。七个连续正奇数 $1,3,5,7,9,11,13$ 则没有这样的五元组。因此，维数至多四的正奇数集恰好最多有七项。证明把有序八元组的 56 个五元组化成整系数方程的有限分支，对正间隙和整数整除两项条件逐一核对。配套 Python 程序仅使用标准库，覆盖任意大小的输入。[数学证明与整数证书](../reference-proofs/erdos-963/EightOdd.md) · [复算程序](../reference-proofs/erdos-963/check_eight_odd.py)

结合 Plasma 的正数三维上界 6 以及本稿已证的奇数界 16 和 33，正数维数为四、五、六时的大小上界分别为 13、29、62。因此每 28 个实数含五元耗散子集，每 60 个含六元，每 126 个含七元。五元组的门槛 28 精确可达：对 $P=\{1,2,3,4,5,6,7,8,9,10,12,13,15\}$ 的 1,287 个五子集逐一核对，$P\cup(-P)\cup\{0\}$ 的 27 个实数中没有耗散五元组。[27 点例子与 28 点定理](../reference-proofs/erdos-963/EightOdd.md) Lean 已完整核验七个正数中必有普通耗散四元组及六正数的匹配下例。对仿射耗散，五元和六元的实数门槛又分别恰为 8 和 14；八个实数中还总有两个总和不同的仿射耗散五元组。[普通耗散的三维界](../reference-proofs/erdos-963/Erdos963OrdinarySeven.lean) · [仿射门槛](../reference-proofs/erdos-963/Erdos963ExactThresholds.lean) · [异总和五元组](../reference-proofs/erdos-963/Erdos963RealFiveTotals.lean)

## 64 元集的有限模型

对任意给定的 $k$，完整数学稿给出显式有限的整数和有限域判定。Plasma 的小维数论证涵盖了 $n\le63$。在下一档 $n=64$，以下三个断言等价。

1. 任意 64 个不同实数中都有六个数，其 64 个子集和两两不同。
2. 在 $[1,32199]$ 中取任意 32 个不同正整数，总能找到这样的六个数。
3. 在 $\mathbb F_{157747}$ 中取任意 64 个不同元素，总能找到这样的六个元素，子集和在该域中计算。

整数模型的界来自六个不同三元码字的短关系和行列式估计。有限域模型通过保留有界子式的秩，在两个方向之间传递反例。任意固定维数的模型及两个具体数值的完整推导见数学稿。Lean 文件验证了短关系和有界整数和的模约化，附带的精确算术程序复算五维分析所需的 231 个下闭集。上节的奇偶分类同时解决了这个 32 元正整数判定。[数学稿](../reference-proofs/erdos-963/FiniteModel.md) · [短关系的 Lean 证明](../reference-proofs/erdos-963/ShortRelationTransfer.lean) · [Plasma 的小维数证明](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)

## 复核

在仓库的 `lean/` 目录中，使用锁定的 Lean 4.36.0 和 Mathlib 执行以下命令。

```sh
proof_objects=$(mktemp -d)
lake env sh -eu -c '
  out=$1
  refs=../research/reference-proofs/erdos-963
  export LEAN_PATH="$out:$LEAN_PATH"
  for name in Erdos963NearLog Erdos963Dyadic ShortRelationTransfer Erdos963SixtyFour OddOccupancy Erdos963AdjacentClasses AuditErdos963AdjacentClasses Erdos963OrderedAffine \
    Erdos963Fourteen Erdos963RealAffine Erdos963AffineGrowth Erdos963AffineResidue \
    CommonTripleIntersections IntegerBinaryFibers Erdos963NineAffineTotals \
    SuccessorRepresentation SingleOppositeBound ReverseHexagonCases Erdos963SuccessorBounds \
    AuditErdos963SuccessorBounds Erdos963ParityLift Erdos963OrdinarySigns Erdos963OrdinarySeven \
    Erdos963SharpThresholds Erdos963ExactThresholds Erdos963UnitGrowth Erdos963EightAffineTotals \
    Erdos963RealFiveTotals Erdos963EightTotalsObstruction Erdos963PredecessorEight \
    OrdinaryOddNine CommonTripleFiveExtremal Erdos963EightOddTransfer Erdos963RealCutoffs Erdos963PredecessorSharp Erdos963OrdinaryThirteen
  do
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$refs" \
      -o "$out/$name.olean" "$refs/$name.lean"
  done
' sh "$proof_objects"
```

在仓库根目录运行 `python3 research/reference-proofs/erdos-963/check_models.py` 可复算有限模型的数值常量。

贡献账号为 Hachiwii，使用 Codex 辅助形式化。一般的精确下界仍待证明。

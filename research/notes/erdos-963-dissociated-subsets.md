# Erdős 第 963 题的渐近式与有限规模归约

对有限实数集 $S$，令 $D(S)$ 为其子集中所有子集和互异者的最大大小。令 $f(n)$ 为所有 $n$ 元实数集的 $D(S)$ 的最小值。登记题要求 $f(n)/\log_2 n\to1$，同时要求每个 $n\ge1$ 都有 $f(n)\ge\lfloor\log_2 n\rfloor$。下文证明第一项，给出整条冻结命题的二次幂规模归约，并在新的一档证明 $f(n)\ge6$ 对所有 $n\ge64$ 成立。[登记题](https://www.goldbach.tech/problems/erdos/api/task?lemma=L-erdos-p963)

## 渐近式

Plasma AI 的 L22 定理给每个非空有限实数集提供一个子集，所有子集和互异且大小至少为 $\log_2 n-\log_2(1+\log_2 n)$。这里使用其公开的七个 Lean 模块。`Erdos963NearLog.lean` 将它们合为一份可在本项目独立核验的文件，保留原命名空间。原代码采用 Apache-2.0 许可。[L22 证明及复核记录](https://erdosproblems.ai/wiki/theory/number_theory/L22_near_logarithmic_dissociated_subset/_proof) · [固定版本源码](https://github.com/plasma-ai/erdos/tree/5c555a89c6305fa110d3280c5e3561bfaff946da/lean/Erdos/Problem963)

上界使用 $S=\{0,1,\ldots,n-1\}$。若它含有 $k$ 元子集且所有子集和不同，则 $2^k$ 个整数都在 $[0,kn]$ 中。由 $2^k\le kn+1$ 和 $k\le n$ 得 $k\le1+2\log_2 n$。代回原计数式，对 $n\ge2$ 得
$$
 f(n)\le \log_2 n+2+\log_2\log_2 n .
$$
上下界同除以 $\log_2 n$ 后趋于 1。参考证明也验证了冻结题面中两个自然数极值都能达到，以及连续整数例中不同子集到整数和的单射。`first_conjunct` 给出该题面第一项的无条件结论。[参考证明](../reference-proofs/erdos-963/Erdos963Dyadic.lean) · [连续整数例的出处](https://erdosproblems.ai/wiki/problems/number_theory/E0963)

## 二次幂规模

整条登记命题等价于下述断言。对于每个 $k\ge0$，任意 $2^k$ 元实数集都有一个 $k$ 元子集，其所有子集和互异。正向在 $n=2^k$ 处应用精确下界。反向在任意 $n\ge1$ 元集合中取一个 $2^{\lfloor\log_2 n\rfloor}$ 元子集，并使用 $D$ 对包含关系的单调性。`frozen_iff_dyadic` 左端保留完整登记字符串，其 UTF-8 SHA-256 为 `4254a088cbcfe8ce29ea76fd0f1d5e083a86486ce43b450564413a1235aeb671`。

## 64 个实数必含六个子集和互异的数

十八个不同的正奇数必含六个数，其 64 个子集和互异。给这十八个整数各自选择正负号后，按模 16 的四个剩余类分类。一个假设的反例最终要求相邻两类各有七个点，后一类必须是六角形及其中心的平移。前一类中的七点产生至少六个不同的正差，而后一类中的两个四点组只允许最多五种共同的正差，得到矛盾。[十八点证明](../reference-proofs/erdos-963/OddEighteen.md) · [Plasma 的八点和十四点仿射定理](https://erdosproblems.ai/wiki/research/erdos_963/affine_fourteen)

结合 Plasma 的正整数四维上界 14，一个没有六元解的正整数集在去除公因子 2 后，至多有 17 个奇数和 14 个偶数。因此正数总数至多 31，回复原实数的正负号和零后至多 63。由此得到 $f(n)\ge6$ 对每个 $n\ge64$ 成立，猜想中的下界 $f(n)\ge\lfloor\log_2 n\rfloor$ 已覆盖至 127。这个新档的依据是完整的数学证明，现有 Lean 核验的渐近式和二次幂等价见前两节。[正数上界与整数模型](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)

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
  for name in Erdos963NearLog Erdos963Dyadic ShortRelationTransfer
  do
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$refs" \
      -o "$out/$name.olean" "$refs/$name.lean"
  done
' sh "$proof_objects"
```

在仓库根目录运行 `python3 research/reference-proofs/erdos-963/check_models.py` 可复算有限模型的数值常量。

贡献账号为 Hachiwii，使用 Codex 辅助形式化。一般的精确下界仍待证明。

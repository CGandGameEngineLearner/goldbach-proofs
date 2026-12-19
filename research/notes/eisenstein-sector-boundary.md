# Eisenstein 素元二元与三元 Goldbach 的边界

令 $\omega=(1+\sqrt{-3})/2$，只取 $k+x\omega$ 中两个系数都严格为正的素元。记 $B(a,b)$、$T(a,b)$ 为 $a+b\omega$ 分别可写成两个、三个这样的素元之和。Oliver Knill 的二元猜想要求 $a,b\ge4$ 时 $B(a,b)$ 成立。项目另设三元猜想，要求 $a,b\ge3$ 时 $T(a,b)$ 成立。Knill 已指出第一坐标为 4、第二坐标为奇数时必须使用第一列和第三列，并由此联系到 $x^2+x+1$ 的无穷素值。[Knill，第 5 节](https://people.math.harvard.edu/~knill/primes/papers/goldbach.pdf#page=12)

## 内区与边界

设 $Q_k(x)=x^2+kx+k^2$，$C_k=\{x\ge1:Q_k(x)\text{ 是素数}\}$。对 $k,x>0$，$k+x\omega$ 为素元当且仅当其范数 $Q_k(x)$ 为普通素数。全环判据中还有惰性素数 $p$ 的平方范数情形。此时 $p\mid z\bar z$ 推出 $p\mid z$，写作 $z=pw$，便有 $N(w)=1$。开扇区中的 $w$ 两个坐标都是正整数，故 $N(w)\ge3$。扇区内满足 $k\equiv x\pmod3$ 的素元只有 $1+\omega$，其范数为 3。[Lean 证明](../reference-proofs/EisensteinSectorBoundary.lean)

| 边界命题 | 等价的整数表示 |
| --- | --- |
| $B(4,b)$ | $b\in(C_1+C_3)\cup(C_2+C_2)$ |
| $T(3,b)$ | $b\in C_1+C_1+C_1$ |
| $T(4,b)$ | $b\in C_1+C_1+C_2$ |

表中各行来自第一坐标的正整数分拆。交换坐标保持范数，因此每个冻结命题都等价于其 $a,b\ge5$ 的内区加表中相应的边界。若二元猜想成立，给 $(a-1,b-1)$ 的二元表示加上 $1+\omega$ 即得到整个三元内区。在该假设下，完整三元猜想恰等价于表中两条三元表示均覆盖每个 $b\ge3$。

反向删除 $1+\omega$ 有明确限制。$(4,110)$ 和 $(4,122)$ 都有三元表示，其第二坐标分别分拆为 $2+3+105$ 和 $2+15+105$，第一坐标均为 $1+1+2$。平移后得到的 $(3,109)$ 和 $(3,121)$ 是 Knill 的两个二元例外，其第一坐标低于冻结二元题的下限 4。在内区，$(6,9)=3(2,3)$ 也给出一个三项均为非分歧素元的具体表示。[Knill，第 5 节](https://people.math.harvard.edu/~knill/primes/papers/goldbach.pdf#page=13)

Knill 随后提出增强二元猜想，对所有 $a,b>1$ 要求 $B(a,b)$，仅排除 $(3,109),(109,3),(3,121),(121,3)$。**这个增强猜想蕴含项目的完整三元猜想**。任给 $a,b\ge3$，若 $(a-1,b-1)$ 在四个例外之外，便可取其二元表示再加 $1+\omega$。剩下的四个目标分别由上一段的两个三元表示及其坐标交换给出。形式化定理为 `frozen_ternary_of_knill_enhanced`。[Knill，增强二元猜想原文](https://people.math.harvard.edu/~knill/primes/papers/goldbach.pdf#page=13)

## 奇数边界上的两个素值

$C_2$ 中每个参数都是奇数，因此奇数 $b\ge5$ 的二元表示恰对应 $x+y=b$、$x\in C_1$、$y\in C_3$。固定参数上界 $H$，取

$$
r=2H+5,\qquad M=\prod_{t=0}^{r} Q_1(t)Q_3(t),\qquad b_j=r+2(j+1)M\quad(j\ge0).
$$

对每个 $b_j$，所有这样的表示都满足 $x>H$ 且 $y>H$。若 $x\le H$，令 $t=r-x>0$。整数 $Q_3(t)>1$ 整除严格较大的 $Q_3(y)$，因为 $y\equiv t\pmod M$。交换两列给出另一不等式。二元猜想保证数列中的每个目标都有表示，因此 $Q_1(x)$ 与 $Q_3(y)$ 可在同一表示中同时取得任意大的素值。这里允许两个参数不同。[Lean 证明](../reference-proofs/EisensteinBoundaryPrimeValues.lean)

## 每个三元解给出两个连续的二元目标

若 $T(3,b)$ 成立，写 $b=x+y+z$，三个参数均属于 $C_1$。取最大参数 $t$，则 $\lceil b/3\rceil\le t\le b-2$。把 $(1,t)$ 分别加上 $(3,1)$、$(3,2)$，后二者范数为 13 和 19，故 $B(4,t+1)$ 和 $B(4,t+2)$ 同时成立。完整的三元边界由此在 $[\lceil b/3\rceil+1,b]$ 中给出两个连续可解的二元高度。对于 $b\ge7$，二者均位于冻结二元题的区域。逐高度得到 $B(4,b)$ 仍是更强的结论。

存在任意大的可解高度 $T(3,b)$，当且仅当 $C_1$ 无界。反向只须将任一 $x\in C_1$ 与两个参数 1 相加。存在任意大的可解奇高度 $B(4,b)$，当且仅当 $C_1,C_3$ 中至少一个无界。从一个无界列出发，可用另一列中已知的两个参数 1 和 2 配成奇数和。[Lean 证明](../reference-proofs/EisensteinBoundaryPrimeValues.lean)

## 计数与有限筛

令 $A_k(X)=|C_k\cap[1,X]|$。若二元猜想成立，考察 $5,7,\dots,2m+3$ 得

$$ m\le A_1(2m+3)A_3(2m+3). $$

若三元猜想成立，考察 $3,4,\dots,m+2$ 得 $m\le A_1(m+2)^3$。两个不等式都来自有序参数组向候选目标的求和映射。

有限筛有一个无条件结论。令 $S$ 为有限素数集，$P=\prod_{p\in S}p$。给定非负整数 $L,R$ 及 $b>L+R+P$，存在 $x+y=b$，满足 $L<x\le L+P$、$y>R$，且 $Q_1(x)$、$Q_3(y)$ 均避开 $S$ 中的全部素因子。对 $p\ge5$，两条首一二次多项式 $Q_1(x)$、$Q_3(b-x)$ 至多覆盖四个零点。模 2 时两者恒为奇数。模 3 时只须避开 $x=1,b$。逐素数选剩余类后，中国剩余定理在指定区间给出正整数 $x$。对两个范数同时为素数的要求仍待解决。[Lean 证明](../reference-proofs/EisensteinBoundaryPrimeValues.lean)

## 形式化来源与复核

二元冻结声明的 SHA-256 为 `c36d35754f4b7fce81652e412ab981ff2dec454ae12dd9d84cd51e9d4849600b`，三元声明为 `798de7f4943e189fed87deeabd213001e4a5940957eaf8bc167ab8ed98b79954`。两段原文分别嵌入 `frozenBinary` 和 `frozenTernary`。其内区与边界分解可见 `frozen_binary_iff_interior_and_strip` 和 `frozen_ternary_iff_interior_and_strips`。

在 Lean 4.36.0 与项目锁定的 Mathlib 上，42 条公开定理和两个冻结定义的 `#print axioms` 结果均只使用 `propext`、`Classical.choice`、`Quot.sound` 的子集。

现有 Lean 模块中，parabox11 证明惰性素数判据，shiji-zuo 证明素元范数判据及 $(3,121)$ 例外，laoshucike 证明 $(3,109)$ 例外，后者引用 wwwllz 的素元范数二分定理。[惰性素数](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8489) · [范数判据](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8503) · [$(3,121)$](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8504) · [$(3,109)$](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8505) · [范数二分](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8498)

从仓库根目录使用锁定的 Lean 和 Mathlib 编译，两份参考证明及所需的项目模块会写入临时目录。

```sh
cd lean
proof_objects=$(mktemp -d)
lake env sh -eu -c '
  out=$1
  refs=../research/reference-proofs
  export LEAN_PATH="$out:$LEAN_PATH"
  mkdir -p "$out/Conjectures/Goldbach"
  for m in EisensteinInertPrime EisensteinPrimeNormCriterion EisensteinPrimeNormDichotomy \
           EisensteinBinaryCounterexample3Part109 EisensteinBinaryCounterexample3Part121
  do
    lean -DautoImplicit=false --root=. -o "$out/Conjectures/Goldbach/$m.olean" "Conjectures/Goldbach/$m.lean"
  done
  for m in EisensteinSectorBoundary EisensteinBoundaryPrimeValues
  do
    lean -DautoImplicit=false --root="$refs" -o "$out/$m.olean" "$refs/$m.lean"
  done
' sh "$proof_objects"
```

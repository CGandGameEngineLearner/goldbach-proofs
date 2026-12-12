# 十四个整数中的六元仿射耗散子集

`fourteen_integers_affine_six_set` 证明，对每个含十四个不同整数的集合 `S`，都存在六元素子集 `D ⊆ S`。如果 `D` 的两个子集基数相同且元素和相等，这两个子集就相等。相同的集合形式也由 `eight_integers_affine_five_set` 给出八点中抽取五点的结果。两个定理的命名空间都是 `Erdos963.OrderedAffine`。

## 证明

奇偶两类都非空时，一类的五个仿射耗散元素可以和另一类的任意一个点构成仿射耗散六元组。若六元组不存在，八点抽取定理迫使两类至多各含七点，故二者恰好各含七点。七点分类给出两组六角形，相反中心奇偶的相容三点定理在每组各选三点。模二排除了涉及全部六点的平衡关系，跨组的两对元素不可能同时满足所需的正差或对和等式。

若十四个整数同奇偶，选取最小值 `a` 并将各点 `x` 变为 `(x−a)/2`。点数保持为十四，包含点集的整数区间宽度至少减半。对宽度作强归纳后用 `x ↦ a+2x` 把六点带回原集合。这一证明覆盖任意大小、任意符号的整数。

## 源码和复验

- `Erdos963OrderedAffine.lean`，163,065 字节，SHA-256 为 `ea82bd090628f1d79c8e8e1baeebdfc349471cb7f77ae1f29c40e4f43e677f64`。它只依赖 Mathlib。
- `Erdos963Fourteen.lean`，44,031 字节，SHA-256 为 `4d114a7633e1728e124390d60e404e273a0ed07e01735542af755bc67419605d`。它只导入前一模块。

使用项目固定的 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。[Mathlib 固定版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

在项目 `lean/` 目录下，将两个源文件所在目录的绝对路径传入下列命令。两次检查按序运行，在独立临时目录中存放编译产物。

```sh
source_directory=$(cd ../research/reference-proofs/erdos-963 && pwd -P)
build_directory=$(mktemp -d)
lake env sh -c '
  src=$1
  build=$2
  export LEAN_PATH="$build:$LEAN_PATH"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$src" \
    -o "$build/Erdos963OrderedAffine.olean" "$src/Erdos963OrderedAffine.lean" &&
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$src" \
    -o "$build/Erdos963Fourteen.olean" "$src/Erdos963Fourteen.lean"
' sh "$source_directory" "$build_directory"
```

两个新增入口的本地内核审计均列出 `propext`、`Classical.choice`、`Quot.sound`。十四点补充模块从精确字节重放通过，用时约 9.35 秒。

Plasma 研究笔记给出了七点分类及十四点陈述。这里的 Lean 证明使用有序碰撞证书、纯奇偶区间宽度递降，以及从带标签元组到整数子集的显式桥接。[Plasma 十四点笔记](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_963/affine_fourteen.md)

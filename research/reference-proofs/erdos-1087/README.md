# Erdős 第 1087 题的等价归约

`Erdos1087Equivalence.lean` 从 Mathlib 出发，研究平面 $n$ 点中包含等长边的四元子集数。文件逐字收录项目题目 `L-erdos-p1087` 的冻结命题，正文 SHA-256 为 `9bfa0f91a5a1923623cc050c00be91e90188a4f0cf2ea642447da9687012a5a3`。

主定理 `Erdos1087Scope.frozen_iff_isosceles` 将整道冻结题归约为一个问题。对于每个 $\varepsilon>0$，是否有 $C_\varepsilon>0$，使所有充分大的 $n$ 和所有平面 $n$ 点集 $P$ 都满足

$$
 \#\{(y,z,x)\in P^3:y\ne z,\ d(x,y)=d(x,z)\}
 \ \le\ C_\varepsilon n^{2+\varepsilon}\,?
$$

有序三元组区分两条等长边的端点顺序。三点共线时，等距的顶点可以是另外两点的中点。该近二次上界仍待证明。

| 入口 | 证明内容 |
| --- | --- |
| `Erdos1087Scope.lower_from` | 对 $n\ge65536$，有 $n^3\log n\le 2^{33}f(n)$。 |
| `Erdos1087Scope.upper_all` | 每个 $n$ 都满足 $f(n)\le6n^{7/2}$。 |
| `Erdos1087Scope.isosceles_extensions` | 对每个 $n$ 点集，有序等腰三元组数乘 $n-3$ 至多为退化四元子集数的 $4^4$ 倍。 |
| `Erdos1087Scope.equal_distance_energy` | Guth–Katz 界控制所有有序等长非零线段对。 |
| `Erdos1087Scope.disjointCount_nearly_cubic` | 含有不共端点等长边的四元子集数对每个 $\varepsilon>0$ 为 $O_\varepsilon(n^{3+\varepsilon})$。 |
| `Erdos1087Scope.frozen_iff_isosceles` | 以上结果给出冻结命题和等腰三元组近二次界的双向蕴含。 |
| `Erdos1087Scope.isosceles_seven_thirds` | 统一常数 $C$ 使所有非空平面点集满足 $I(P)\le C\lvert P\rvert^{7/3}$。 |
| `Erdos1087Scope.upper_ten_thirds` | 对充分大的 $n$，有 $f(n)=O(n^{10/3})$。 |
| `Erdos1087Scope.frozen_iff_exponent_below_one_third` | 证明整题只须处理剩余区间 $0<\varepsilon<1/3$ 上的 $f(n)=O_\varepsilon(n^{3+\varepsilon})$。 |

最后三项由 `Erdos1087TenThirds.lean` 核验。该文件用平分线反射和 Szemerédi–Trotter 富直线估计证明经典的 Pach–Sharir 指数，再代回四元组计数。书面说明另列有界共线情形和 Pach–Tardos 更强的文献界。书面证明对同一四元子集数出至多 24 个有序延拓，Lean 主文件采用 256 作上界。[书面证明](Proof.zh.md) · [论文、作者及固定来源](SOURCES.md)

## 重放

本参考使用 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从项目根目录执行下列命令，编译产物写入新建的临时目录。两个源码文件均以单线程核验通过，零错误、零警告。公理检查的各个入口只使用 `propext`、`Classical.choice`、`Quot.sound`。[核验清单与源码摘要](Verification.json)

```sh
cd lean
reference_dir=$(cd ../research/reference-proofs/erdos-1087 && pwd -P)
build_dir=$(mktemp -d)
lake env sh -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  for name in Erdos1087Equivalence Erdos1087TenThirds
  do
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      --root="$1" -o "$2/$name.olean" "$1/$name.lean"
  done
  for name in AuditErdos1087Equivalence AuditErdos1087TenThirds
  do
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      --root="$1" "$1/$name.lean"
  done
' sh "$reference_dir" "$build_dir"
```

源码包括 @Genbox、@senamakel、Ali Uyar、@marcusbuffett、Mario Ullrich 及 Formal Conjectures 的贡献。包内保存上游原始许可证和署名说明。[许可证及归属](SOURCES.md)

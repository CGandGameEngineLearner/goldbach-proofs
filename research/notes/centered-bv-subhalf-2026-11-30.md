# 可导入的 Lean 工具模块：中心化逐类 Bombieri–Vinogradov（低于平方根水平）（2026-11-30）

| 模块 | 主定理 | 社区依赖（直接 + 间接） |
| --- | --- | --- |
| `Conjectures.Goldbach.CenteredBVSubHalf` | 对任意固定 `σ < 1/2`：`∑_{q ≤ X^σ} max_{(a,q)=1} |ψ(X;q,a) − ψ_coprime(X,q)/φ(q)| ≤ C X / (log X)^A` | `Conjectures.TwinPrimes.UnconditionalShort`（1 个） |

主定理与 `L-goldbach-cut-41abc43041f207f79fe32397` 的冻结命题逐字同形，只把截断 `⌊X^(3/5)⌋₊` 换成 `⌊X^σ⌋₊`（剩余类条件写成 `Nat.mod`）。证明：中心化误差至多是 `2 · endpointError X q`（互素均值与 `X/φ(q)` 的偏差是各既约类误差的平均），再用已核验的 `OAI.LargePrimeGaps.roughFifthBVSubHalf`。

`Conjectures.Goldbach.CenteredBVSubHalf_aux` 里的公开引理：

- `classSum_eq_residuePrefix`：剩余类上的 von Mangoldt 和等于 `residuePrefix … (Nat.mod a q)`
- `coprime_mod_iff`、`coprimeSum_eq`（互素和按既约剩余类分解）、`card_coprime_eq_totient`
- `centered_le_two_endpoint`：中心化误差 `≤ 2 · endpointError`
- `centered_subHalf`：主定理的证明
- `threeFifths_of_band σ hσ`：3/5 水平的中心化命题由 `⌊X^σ⌋₊ < q ≤ ⌊X^(3/5)⌋₊` 这一段的同型估计（非负包络）推出。这是组合型结论：剩下的段估计本身就是原题超过平方根的那部分，并没有被减弱。

用法：在证明文件顶部写 `import Conjectures.Goldbach.CenteredBVSubHalf`。

核验：`cd lean && lake build Conjectures.Goldbach.CenteredBVSubHalf`；
`python tools/check_goldbach_tool.py Conjectures.Goldbach.CenteredBVSubHalf`。`#print axioms` 只有 `propext, Classical.choice, Quot.sound`。
状态：尚未进入线上受信模块索引。讨论见 #6729。

## English

`Conjectures.Goldbach.CenteredBVSubHalf` proves, for every fixed `σ < 1/2`, the frozen statement of `L-goldbach-cut-41abc43041f207f79fe32397` with the cutoff `⌊X^(3/5)⌋₊` replaced by `⌊X^σ⌋₊`: the summed worst deviation of reduced-class von Mangoldt sums from their coprime mean is `≤ C X/(log X)^A`. It depends only on the verified module `Conjectures.TwinPrimes.UnconditionalShort` (`roughFifthBVSubHalf`, the OpenAI PrimeGaps port). The helper `threeFifths_of_band` reduces the level-3/5 statement to the band `(X^σ, X^(3/5)]`. This is a glue lemma: the band estimate is exactly the open beyond-square-root part.

# 固定 q=4：有限分支、五坐标与全局能量

本文按现有记录整理；所列内部结果是各自范围内的纸面证明和内部独立复核，未经同行评审。每个顶层结果仍须逐项核原声明、前提与复核；局部 Lean 已验收的范围另看验收记录，不把题面编译当作证明。原问题仍开放。已收录的完整证明见[证明索引](tfc-proof-index.md)。

固定 (N,α,p,q)=(3,1,3/2,4)。目标是比较所有真正全局最低的居中态；拆题先从 TF-076 的真实候选有限性和 TF-077 的全局能量下包络入手，再将原方程缩为五坐标，保留完整高频与原能量。TF-126 是两态格比较的必要界，TF-153 是真实源的存在性严格 HLS 间隙；它们各自不是唯一性。

- Route 251：五模后完整尾部通过至多 17/18 的收缩唯一恢复；任意五元组仍要通过原方程与物理筛选。Route 252 建立原能量谱恒等式。Route 253 在指定七模闭盒排根，残差 <−1/250；这不是全域排除。Route 254 将真基态限制为 0<x₀<41/100，Route 255 给一个正则孤立的物理解；其数值隔离半径和全局最低性未证。
- Route 256 把合格态的真最小值对应到紧集；五个真实极小集坐标宽度全为零得到唯一，任一宽度严格正得到不同基态。有限步倾斜的正差只是宽度上界，不能证非唯一。该路线另给 x₀≥41/100 的局部能量余量，不能冒充整个外域比较。
- 对社区的可执行顺序：先固定参考根的有理隔离盒并对完整尾部给逆和余项，再对 0<x₀<0.41 的盒外每个候选证明无根或严格能差；也可以直接认证真极小集的五个宽度。每个证书保留覆盖域、边界和高频误差。

**反面证据。** Route 252 的谱必要条件允许非零残差；Route 254 有通过全部放宽矩筛却非驻点的连续族。历史 225 的旋转恢复后只重现旧二阶信息，226 的核修正被四点矩阵检验否决，228 的两点模型出现并列极小且旋转不降能；243 的有限矩阵不提供所需严格上界。不要把这些必要条件替换成真实驻点或全局能量证明。

## 精确结果与本地原始入口

- `L-tfc-tf-076`：(3,1,3/2,4) 的真实中心基态集合有限且局部孤立，并控制邻近 q 的基态。 [原来源或索引](tfc-proofs/088-finite-q4-analytic-finiteness-consumer-root-v1.md)
- `L-tfc-tf-077`：上述参数附近，全局最低能量是有限条真实分支能量的下包络，并有单侧导数公式。 [原来源或索引](tfc-proofs/089-finite-q4-finite-global-energy-envelope-root-v1.md)
- `L-tfc-tf-126`：固定四参数，求得格运算产生的两个偏差必须满足的相互作用界，并排除一个开区域。 [原来源或索引](tfc-proofs/092-four-hour-sharp-lattice-finite-pair-20260929.md)
- `L-tfc-tf-153`：(3,1,3/2,4) 的真实基态源项有统一严格的 Hardy–Littlewood–Sobolev 间隙，界为存在性。 [原来源或索引](tfc-proofs/097-finite-q4-qualitative-hls-gap-actual-compactness-shell-sol-v1.md)
- `L-tfc-route-251`：将全部真实基态的方程归到五个低频坐标，高阶部分可唯一恢复。 [原来源或索引](tfc-proofs/065-clipped-slope-five-modes.md)
- `L-tfc-route-252`：得到了含全体高频尾部的作用量恒等式。只满足这些谱约束的集合仍包括非基态。 [原来源或索引](tfc-proofs/067-ground-spectral-action.md)
- `L-tfc-route-253`：排除一个指定的七低频闭盒，普通投影尚不能排除相应的全部辅助参数。 [原来源或索引](tfc-proofs/068-lifted-polynomial-cell.md)
- `L-tfc-route-254`：所有真实基态都落在 0<x₀<41/100 的区间，单靠松弛矩条件还会多收一批候选。 [原来源或索引](tfc-proofs/069-original-source-action-dual.md)
- `L-tfc-route-255`：五坐标方程中的特定物理解是正则孤立零点。 [原来源或索引](tfc-proofs/070-reference-five-chart-isolation.md)
- `L-tfc-route-256`：将真实最小能量及五个宽度对应到紧集上的比较；某个宽度严格为正即可触发非唯一性判断。 [原来源或索引](tfc-proofs/066-five-energy-widths.md)

[逐题依赖、冻结说明及复核索引](tfc-proof-index.md) · 总体路线与失败记录（原记录 roadmap.zh.md） · 历史 key_failures_summary（原记录 working-internal-progress-v3.json）

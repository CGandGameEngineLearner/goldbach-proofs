# 开放题　每组允许参数是否只有一个基态平移类？

## 可以从哪里下手 / Where to start

- **沿低阶核 $p<2$ 的上侧继续。** 扣除已证区间后，缺 $N≥2, q>2p$ 余域上覆盖全部原全局基态的唯一性结论。四次点只提供一个具体入口。
- **沿低阶核 $p>2$ 的下侧继续。** 扣除已证窗口后，缺 $q_c<q<2p$ 的实际余域。若从代表点延拓，缺同时捕获全部最低态及排除其余候选的统一证书。
- **先做什么。** 四次点 1.1 和异半径 3.1 分别有正式题。Remark 1.1 的显式泡和径向指标一工具可按自己的参数与驻点类复用。
- **已试捷径。** 单点唯一或一个分支的局部孤立，只能覆盖该点或该分支，无法保证其它全局分支不出现。

- **Work above $2p$ for low-order kernels and $p<2$.** After the proven windows are removed, uniqueness of all original ground states is still needed in the remaining $N≥2, q>2p$ region. The quartic tuple gives one entry point.
- **Work below $2p$ for low-order kernels and $p>2$.** The remaining region lies in $q_c<q<2p$. Continuation from a representative tuple still needs uniform capture of all minimizers and exclusion of competing branches.
- **Available tasks.** Items 1.1 and 3.1 have formal cards. Reuse the explicit bubble and radial index-one tools from Remark 1.1 within their specified parameter and stationary-class scopes.
- **Shortcut already tested.** Uniqueness at one tuple or local isolation on one branch leaves competing global branches unaccounted for.

**状态。** 全参数唯一性仍未决。已取得的分区范围与代表参数点的论证各按下文及对应路线核对。

**Status.** Uniqueness across the full admissible parameter range remains open. See below for the sector results and the separate representative tuples.

**题号 L-tfc-universal-uniqueness。** 先固定 N≥1、0<α<N、p>1+α/N、q>2Np/(N+α)，再取任意两个非负原基态 u,v。二者须分别是非零 L²∩L^q 解，满足单位系数 Thomas–Fermi 方程及自己的 Pohozaev 约束，而且对每个非零实值原约束函数 w 都有 E(u)≤E(w)、E(v)≤E(w)。要证存在位置 a 使 u(x)=v(x−a) 几乎处处成立。核固定为 Γ((N−α)/2)|x|^(α−N)/(π^(N/2)2^αΓ(α/2))。没有额外固定的质量，没有梯度项，振幅和空间尺度不能替代平移。[GHLM §6.1](https://doi.org/10.1112/jlms.70115)

| 区域 | 在总题中的位置 |
|---|---|
| 所有允许参数 | TF-000 对每个原非负基态给居中径向非增代表。这使得后续同一中心的形状分类足以返回平移唯一。 |
| N≥3，α=2 | TF-002 给完整牛顿核覆盖。邻近 α=2 的若干窗口有独立边界条件。 |
| N≥3，2<α<N | TF-015 覆盖 p<2。TF-016 覆盖 p≥2 和全部许可的有限 q。其自由边界、谱与原态返回由社区接线。 |
| 低阶核，p=2 | 在适用的维数、核阶与幂次范围使用 TF-005、006 等纸面结论。已知高阶剩余段还依赖 TF-016 的 p=2 分支。 |
| 低阶核，p<2 | TF-014 给 q≤2p 的许可区，TF-020 给一维，另有邻域和大 q 结果。N≥2、q>2p 消去已覆盖窗口后的余域仍须全局比较。 |
| 低阶核，p>2 | 有 q≥2p、部分临界端点邻域和低维窗口。在 q_c<q<2p 中扣除这些已证区后，需要控制不同支撑半径的竞争。 |

参数区结果的项目状态为纸面证明和内部独立复核，未经同行评审。已验收的局部 Lean 项按原接口与参数范围使用。验收一个组件和证明整个区域需要分别指明。

## 正向拼合

为每一条分区结果先核三个量词：是所有原基态还是某个构造分支，阈值在固定哪些参数以后选择，比较类是否为全体非零实 own-P 函数。TF-000 把任意两个形状居中，分区结论将两个居中形状识别，再返回原始平移。对于仍空白的域，可以用 [p<2 代表点](tfc-open-q4.md) 或 [p>2 半径比较](tfc-open-radius.md) 检验一个机制。再从单个点推向一片区需有完整参数紧性和所有可能分支的捕获，局部逆只能沿已识别的分支工作。

## 反例需要什么

在任何一个许可参数点构造两个原方程解并分别恢复自己的 P=0。用平移不变观测量或居中剖面的差别将二者区分，再证明它们都达到全比较类的相同最低值。两个驻点的能量曲线相交时还须排除第三个更低的分支。抽象有限模型、正的有限倾斜差及必要矩条件通过，分别在既有记录中出现过；它们都允许真正的极小者仍然唯一。建议的提交附精确分区或严格反例，给出可以直接调用原头部的最后一步。

[高阶核 TF-016 的组件](tfc-main-tf016.md) · [寻找和认证反例候选的不同职责](tfc-main-scan.md)

## 许可参数覆盖

```mermaid
flowchart TD
  A["原 TFC 许可参数与全部原基态"] --> B["α=2<N：TF-002"]
  A --> C["2<α<N：TF-015（p<2），TF-016（p≥2）"]
  A --> D["0<α<min(2,N)"]
  D --> E["p=2：TF-006 与 TF-005，按各自维数和 q 假设"]
  D --> F["p<2：TF-014 至 q≤2p；N=1 的 TF-020"]
  D --> G["p>2：TF-019.01 覆盖 q≥2p；TF-019.02 在其左侧"]
  F --> H["余域：N≥2、q>2p，扣除其他已覆盖窗口"]
  G --> I["余域：q_c<q<2p，扣除其他已覆盖窗口"]
```
TF-000 是共同居中入口。图中的已覆盖区域对应各题在其原假设下的纸面结论或旧版 Lean 证明，精确范围以题面为准。

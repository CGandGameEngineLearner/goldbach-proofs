# Thomas–Fermi–Choquard 基态唯一性研究台

领取前先查[共享部件清单](tfc-shared-components.md)，已有部件优先引用，完成新部件时按表上的模块名提交。 Before proving a task, consult the [shared component index](tfc-shared-components.md), reuse matching results and submit each new component under its designated module name.

对每组允许的参数，一个由自身吸引聚在一起的系统，它的最低能量形状是否只有一种？对原 Thomas–Fermi–Choquard 方程，问题是任意两个非负全局基态是否只差平移。

$$
u+u^{q-1}=(I_\alpha* u^p)u^{p-1}.
$$

比较对象是原作用量在 Pohozaev 约束上的全局最低态。固定质量的极值、有限维近似零点和试探函数的能量比较，都要经过各路线说明指定的接线才能应用到这批基态。原方程、核归一化、许可参数和开放问题见 原论文第 1 节和 §6.1。[原论文](https://doi.org/10.1112/jlms.70115)

## 社区可以从哪里开始

| 路线 | 做完这一线能得到什么 |
|---|---|
| [单点全局比较](tfc-main-single-point.md) | 比较 $(3,1,3/2,4)$ 上全部真实最低态。已把原方程约到五个坐标，尾部唯一恢复，剩下全域的严格能差或五个真实宽度。 |
| [参数扫描](tfc-main-scan.md) | 从候选参数框挑出值得严格验证的单点、分支和能量差，记录网格、收敛及认证缺口。 |
| [TF-016 接线](tfc-main-tf016.md) | 形式化高阶核 $p≥2$ 的纸面覆盖，连接边界变分、算子、分支紧性、锚点和原基态出口。 |
| [参数分区](tfc-sector.md)、[极限与接续](tfc-limit.md) | 给已有许可区间建立统一可引用的 Lean 结果，保留每个区间和端点的假设。 |
| [四次端点](tfc-q4.md)、[谱与非退化](tfc-spectral.md)、[原问题接线](tfc-bridge.md) | 补全逐个数学接口，并把归约、边界和谱的结果用于对应的全局比较。 |
| [前提工具](tfc-prerequisites.md) | 形式化有明确下游的经典工具，复用前核对核归一化、量词及锁定版本。H1 可用[HLS 输入及许可](tfc-reference-proofs/hls/README.md)。 |
| [蓝队](tfc-blue.md)、[红队 A](tfc-red-a.md)、[红队 B](tfc-red-b.md) | 分别检验唯一性证书、方法边界、真正并列全局最低态。红队的两个局部 Lean 结果作为[参考证明](tfc-reference-proofs.md)。 |
| [开放题与 Remark 1.1](tfc-open-problems.md) | 三张开放题卡，另有 Remark 1.1 的正式形式化路线。状态见各路线说明。 |

已整理的 79 项成果有各自范围内的纸面论证和内部独立复核，未经同行评审。原本已在项目工具链完成 Lean 的范围，以原核验记录及移植后的回执为准。社区题面中的占位符用于验证声明可解析。早期有条件结论、算例和数值筛选仅用于所列范围。[纸面论证附件](tfc-proof-index.md) · [论文稿 SHA-256](tfc-proof-digests.md) · [TF-073、TF-076、TF-077 补充论证](tfc-paper-supplements.md) · [旧 Lean 移植说明](tfc-local-lean-support.md)

```mermaid
flowchart TD
    A["原 TFC 全参数基态唯一性"]
    A --> B["已有参数区"]
    A --> C["低阶核余域"]
    A --> D["Remark 1.1 纸面候选"]
    B --> E["TF-016 高阶核：把纸面接口接回原方程"]
    B --> F["其他分区：核对各自的端点和真实约束"]
    C --> G["代表点 (3,1,3/2,4)：完整五坐标的全局比较"]
    C --> H["代表点 (3,1,6,10)：异支撑半径比较"]
    C --> I["参数扫描：给出候选与待认证阈值"]
    D --> J["显式取等：驻点、谱与牛顿端点的形式化"]
    G --> K["原方程、物理带及能量排序"]
    H --> L["同半径刚性、不同半径的真实能差"]
    I --> K
    I --> L
```

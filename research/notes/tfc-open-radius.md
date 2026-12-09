# 开放题　不同物理半径能否同时达到原约束最小值？

## 可以从哪里下手 / Where to start

- **用两条原方程排除负、正、负。** 分别保留两个态在实际边界上的 Maxwell 接触条件；缺能排除 3.1 所示三段号型的完整比较式。
- **做严格降能插值。** 把两态放在同一物理坐标并保留真外壳。缺恢复到原约束后的严格不等式：某个插值的 $C_t^4/D_t^3$ 低于共同端点值，$D_t$ 要计入全部交叉作用。
- **先做什么。** 3.1 是正式题 L-tfc-radius-three-sign-regions。可复用已构建的原核与 Pohozaev 工具；Remark 1.1 的显式剖面和指标类对应的是另外一组幂次。
- **已试捷径。** 随意的两个常密度试探不能给出一般严格凸性；双壳算例也只比较选定试探。不同半径对应的真实接触参数不能预设相同。

- **Rule out the alternating signs with the two original equations.** Keep each state's own Maxwell contact condition. The missing comparison must exclude the three-region pattern from 3.1.
- **Prove strict descent after interpolation.** Work in common physical coordinates and keep the exterior shell. A complete result would give an interpolant whose restored $C_t^4/D_t^3$ is below the common endpoint value, with all cross interactions retained.
- **Available task.** Item 3.1 is L-tfc-radius-three-sign-regions. Reuse the built kernel and Pohozaev inputs. The explicit profile and index class of Remark 1.1 concern different powers.
- **Shortcuts already tested.** Arbitrary constant-density competitors do not give general strict convexity. The finite two-shell tests concern selected competitors, and the two contact parameters cannot be identified in advance.

**近期进展（纸面推导，待独立核验和 Lean）。** 若两个真实居中基态的实际半径分别为 $R<S$，小球态与大球态的平方剖面之差须依次出现负、正、负的三个区域，末段位于外壳 $(R,S)$。这是异半径并列的必要条件。是否存在这样的一对全局最低态仍未决。

**Recent progress (paper derivation, independent and Lean checks pending).** For centered original ground states with actual radii $R<S$, the small-minus-large squared profile must have negative, positive and negative regions in radial order, with the final one in $(R,S)$. This is a necessary condition. Existence of such a minimizing pair remains unsettled.

**题号 L-tfc-unequal-radius-exclusion。** 取 (N,α,p,q)=(3,1,6,10)。此时 q 的许可下界为 9，I₁(x)=1/(2π²|x|²)。对每个实 w，记 C(w)=∫|w|²/2+∫|w|¹⁰/10，D(w)=∫(I₁∗|w|⁶)|w|⁶。E=C−D/12，P=3C−D/3。每个候选要满足原 Euler 方程和自己的 P=0，并使 E 不高于所有非零实 L²∩L¹⁰、P=0 的竞争者。面积、质量和半径都没有预设。

**冻结的答案。** 如果两个这样的原基态的正集分别 a.e. 等于 B(c,R) 与 B(d,S)，那么 R=S。这里球心可以不同，边界球面的取值不影响结论。TF-000 及原有支撑结果给所有基态提供这样的球。TF-078 再给出同半径的居中基态一致。因此只差平移的最终结论在此点恰缺两个不同实际半径能否并列。反驳须展现两个真实最低者，单独的两个不同半径驻点仍需最低性证明。

## 已有边界条件能给什么

TF-001 的内部纸面推导给出内侧跳幅 λ 满足 λ⁸=5。TF-078 将单个态恢复到其真实 Maxwell 接触参数 d，R=6π/(5⁵ᐟ⁴d)。d 相同才会有共同的齐次割线算子。正的余维一间隙、独立负方向与零方向不能同时存在，所以同半径的原居中基态重合。这里引用的项目结果有纸面证明及内部独立复核，未经同行评审。

在 R₁<R₂ 时，中间有真正的壳层。较小半径处的正跳跃产生正的内界面项，外界面项符号相反，中心值还可能不同。把两个支持都画在单位球上，必须把各自接触参数和核作用保留下来。把同半径的齐次差方程直接沿用到两球上会丢一项。

## 一个保留全部交叉作用的候选做法

在源质量分位 z 上同时插值总源质量与占据体积，保持真实内侧边界密度。记中间态的物理半径函数 r_t(z)、总源质量 M_t。D_t 用全积分 M_t²∫∫κ(r_t(z),r_t(w)) dz dw 计算；角核 κ(r,s)=log((r+s)/|r−s|)/(4π²rs)。其中包含两个核心、半径之差的壳层及全部交叉作用，核的对角对数奇性可积。将该态按本身的原 P 约束恢复空间尺度后，和端点比较的量正比于 C_t⁴/D_t³。对不同的真实端点，要严格降能，可尝试证明 D_t/D₀>(C_t/C₀)⁴ᐟ³。既有设计在局部项获得改善，完整 D_t 的这一方向仍缺证明。

两个不同半径的离方程常密度球可使尺度恢复后的比值相同，已排除对任意占据剖面声称普遍严格凸的捷径。双壳试探中十个有理符号可以严格改进选定的均匀球，只比较了这些试探。建议的社区交付是用两个实际端点方程和两个接触条件控制完整 D_t，或给出两个相异真实半径对应的完整全局最低性证书。红队 B 的体积换位有不同的量词，它即使成立也只在某个区间参数给双赢家。[扫描与换位](tfc-main-scan.md) · [GHLM 的原始方程和支撑结论](https://doi.org/10.1112/jlms.70115)

## 后续认证

3.1 单列正式题。3.2 要在真实原方程和各自边界条件下排除该符号型，或在完整两态插值中证明严格降能。

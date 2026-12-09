# 形式化路线　GHLM Remark 1.1 的显式试探函数是否达到尖锐常数？

**近期进展（纸面证明候选，已经内部独立复核，未经同行评审，待 Lean 验证）。** 候选覆盖 Remark 1.1 的整条许可曲线，含允许的 $α=2$ 端点和全部非零实比较函数，依赖项目内 TF-014 与 TF-015 的径向指标一驻点分类。保留原卡，供复核并形式化这一推导。

**Recent progress (paper proof candidate, independently reviewed internally, not peer reviewed, Lean verification pending).** The argument covers the full admissible curve, including the allowed $α=2$ case and all nonzero real competitors. It uses the radial index-one stationary classification in TF-014 and TF-015. The original card remains for verification and formalization.

**题号 L-tfc-remark11-explicit-optimizer。** 给 N≥1、0<α<N，固定 p=(N+α+2)/(N+1)、q=2(N+2)/(N+1)。试探形状是 v(x)=(1+|x|²)⁻⁽ᴺ⁺¹⁾ᐟ²。原题问每个非零实值 L²∩L^q 函数 w 的原商 Q(w) 是否都不超过 Q(v)。Q 的分子是完整 Gamma 归一化核下 |w|^p 的自相互作用，分母是 ‖w‖₂^(2pθ)‖w‖_q^(2p(1−θ))。θ 由 (1.6) 确定。若 A=∫|w|²、B=∫|w|^q，则在这条参数曲线上分母等于 A^(2α/N) B^((N−α)/N)。[GHLM，第 5–6 页 (1.6)、(1.9)、Remark 1.1 及附录 A](https://doi.org/10.1112/jlms.70115)

题面分三件事：v 属于原比较类，Q(v) 等于原论文 (1.13) 右边的显式 Gamma 表达式，所有允许的 w 都满足 Q(w)≤Q(v)。第三项是需要验证的最优性断言。取 v 的振幅与空间尺度均为 1，是因为该商具有两种尺度不变性。外加 Pohozaev 约束会改掉 (1.9) 的比较类；若改走基态路线，必须另证双向缩放和完整比较。

## 读原文时容易改变的参数

1. 第 6 页 Remark 1.1 和 (1.12) 指明的衰减指数是 −(N+1)/2。附录 A 引出积分时的一处文字印作 −(N+2)/2，而紧接着的 L² 与 L^q 积分配合前者。冻结题面按 Remark 的写法。
2. (1.12) 脚注另有一个经缩放的驻点参数组合，其 p 违反许可严格下界，不能混入。Remark 1.2 的 (1.14) 则是密度变量的等价写法。这里直接保留 (1.9)。
3. 在此曲线上 p<2、q<2p。三维 α=1 给 p=3/2、q=5/2，而单点主线取 q=4。对显式函数做数值复现不能代替这两种不同的全局比较。

## 做到哪里

原论文附录 A 计算了试探函数的相互作用及两个范数。按确定的振幅与横向尺度重标，显式态满足原单位系数方程，也满足自己的 P=0。其能量提供一个合法的比较值。项目的分区唯一性结果覆盖整条参数曲线，状态为纸面证明及内部独立复核，未经同行评审。不过基态集合即使只有一个平移类，仍可能有其他驻点处在更高能量层。此前把单位球指示函数代入商，在 (N,α)=(3,3/2) 仅得到 log(Q(球)/Q(v))≈−0.185 的单点诊断，没有推翻此猜想。

## 证明或反驳的途径

可从尖锐积分不等式直接控制所有实 w，并在 v 取等。也可证明固定系数缩放后的显式态属于全部原基态的能量层，再用原商与约束能量之间的精确联系返回。反驳只需一组合规参数和一个有严格误差证书的 w 满足 Q(w)>Q(v)。这会推翻该显式极值猜想；要反驳全参数唯一性还得找到两个彼此不能平移重合的全局基态。[全参数题](tfc-open-universal.md)

## 五个形式化接口

2.1 显式势和原驻点，2.2 立体投影与球谐谱，2.3 径向指标一的二次型证书，2.4 非牛顿阶的驻点识别，2.5 牛顿端点和最优常数。2.4 需要 TF-014、TF-015 纸面证明中更强的驻点类接口。旧卡的基态唯一性题面本身只覆盖极小者。

[修订的纸面候选](tfc-proofs/remark11-explicit-candidate.md)

接回原题时，2.2 的逐模谱还需接径向谐波完备性及真实 Hilbert 空间换元。2.3 的条件二次型证书还需接紧自伴构造和极小极大原理。

The per-mode result in 2.2 still needs the radial completeness and physical Hilbert-space interfaces. The conditional quadratic-form certificate in 2.3 needs the compact self-adjoint construction and min–max step.

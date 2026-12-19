# GSP Round 1–7 研究资料 / GSP Rounds 1–7 research references

[Goldbach Parity Workbench v2.4.0](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/README.md#L138-L151) 由 Goldbach Spectral Program (GSP) Contributors 整理。以下条目是与本站路线的对照入口。论证范围和证据分级随各轮原文保留。[完整研究快照 / Full research snapshot](../../../../checkpoint/gsp-parity-workbench/README.md) · [证据台账](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/data/claim_registry.json) · [Round 8 交接](split-3.md#gsp-round-8)

The entries below pair sections of the archive with related tracks. They give starting points for comparing hypotheses, weights and cutoffs. The archive supplies the evidence labels. [Formalization handoff](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/FORMALIZATION_HANDOFF.md)

## Round 1 · 中央窗与显式公式 / Central weights and explicit formulas

在[移动窗口 GRH 估计](https://www.goldbach.tech/?lang=zh#route=rh-grh-windows)中，可比较单变量等差数列估计与固定中央权 `F0` 的换权过程。需对齐窗口、Mellin 归一化与素数幂处理。原文的单变量估计带 Dirichlet GRH 前提，逐偶数二元相关另有未解关口。[源文 §1](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md#L8-L55)

For [GRH progression estimates on moving windows](https://www.goldbach.tech/?lang=en#route=rh-grh-windows), compare the one-variable progression input after matching the fixed central weight, Mellin normalization, and prime powers. The one-variable estimate assumes Dirichlet GRH. The binary correlation at a prescribed even target remains an open step.

## Round 2 · 单位掩码 Gram 与 Ramanujan 频率 / Masked Gram and Ramanujan frequencies

对照 [Farey 间距与大筛](https://www.goldbach.tech/?lang=zh#route=large-sieve-dispersion)的约化频率及[局部乘积](https://www.goldbach.tech/?lang=zh#route=series)的目标素因子。Round 2 的 Gram 矩阵带目标依赖单位掩码，频率取与目标互素的分母。须核对截断与掩码；原文另列有限 Ramanujan 检查。[源文 §2](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md#L56-L122)

Compare reduced frequencies in [Farey spacing and the analytic large sieve](https://www.goldbach.tech/?lang=en#route=large-sieve-dispersion) and target prime factors in the [local product track](https://www.goldbach.tech/?lang=en#route=series). The archived Gram estimate uses a target-dependent unit mask and moduli coprime to the target. The finite Ramanujan checks are reported separately in the archive.

## Round 3 · Type-I 捕获 / Type-I capture

对照 [Vaughan 恒等式与双线性指数和](https://www.goldbach.tech/?lang=zh#route=vaughan-bilinear)中的乘积截断 Type-I 界，逐项匹配窗口、共振项和投影误差。小模 Type-II 投影捕获在源档案中已撤回。[源文 §3](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md#L123)

Compare the product-truncated Type-I estimate in [Vaughan’s identity and bilinear exponential sums](https://www.goldbach.tech/?lang=en#route=vaughan-bilinear) by matching the window, resonant terms, and projection error. The archive withdraws the small-modulus Type-II capture claim.

## Round 4 · 双变量与单输入信息障碍 / Binary correlation and one-input information

[特征与加宽弧](https://www.goldbach.tech/?lang=zh#route=character-arc-windows)的 CW-8009 检查相同余数数据下的因子奇偶差异，可对照 Round 4 的局部见证和单输入反模型。先列出每个反模型允许看到的输入与要求输出的相关量。单输入结论限于原文指定的信息模型。[局部见证](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R4_local_gauge_and_one_input_barrier_v531_to_v537.md#L92) · [单输入反模型](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R4_local_gauge_and_one_input_barrier_v531_to_v537.md#L210)

CW-8009 in [Characters and extended arcs](https://www.goldbach.tech/?lang=en#route=character-arc-windows) gives a finite residue-data witness. Compare what that witness and the archived one-input countermodel allow an observer to see. The one-input obstruction applies to its stated information model.

## Round 5 · 真实双 Möbius 深区 / Double-Möbius deep remainder

对照[有符号因子与移位窗](https://www.goldbach.tech/?lang=zh#route=signed-factor-windows)的 FW-8001、FW-8005，核对固定目标、全圆与宽弧扣除、双 Möbius 系数和源文乘积带各自的范围。BF、BP、OB、PF 和 GST 的解析传递保留 RH、Dirichlet GRH 和相关 Kloosterman 输入。原双输入深区与 GST 单锚点仍开放。[源文 §§1–5](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md#L8)

FW-8001 and FW-8005 in [Signed factors and shift windows](https://www.goldbach.tech/?lang=en#route=signed-factor-windows) give a concrete place to compare a fixed target, the wide-arc subtraction, and the two sets of arithmetic weights and product cutoffs. The archived analytic transfers retain their RH, Dirichlet GRH, and Kloosterman inputs. The double-input deep region and GST single-anchor step remain open.

## Round 6A · 反射与四点相关 / Reflection and four-point correlation

用[有符号因子与移位窗](https://www.goldbach.tech/?lang=zh#route=signed-factor-windows)的 FW-8007 对照反射纤维上的行列式计算。比较前先对齐步长与公因子；本站的本原步长给出目标除以公因子，源文参数化给出目标本身。Wright I/II 分别受各自的矩形及输入约束；四点 Möbius 抵消仍开放。[源文 §4](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md#L203)

Compare the fiber determinant with FW-8007 in [Signed factors and shift windows](https://www.goldbach.tech/?lang=en#route=signed-factor-windows). Align step sizes and common factors first. The primitive step in FW-8007 gives the target divided by the common factor, while the archived parametrization gives the target. The Wright I/II statements have their own ranges and inputs. Four-point Möbius cancellation remains open.

## Round 6B · 粗糙支撑与四分之一次幂门槛 / Rough support and the quarter-power threshold

对照[粗糙支撑上的素数与三素数乘积](https://www.goldbach.tech/?lang=zh#route=rough-fifth-parity)时，分别写出本站五分之一次幂筛阈值、源文四分之一次幂条件及补因子权重。源文的门槛是补因子权重的结构性质；原系数仍带 Liouville 符号。将原深区约化到平方自由粗糙支撑的解析步骤带条件。[源文 §§1–3](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R6b_multiscale_squarefree_and_quarter_threshold.md#L10)

For the [rough-fifth parity track](https://www.goldbach.tech/?lang=en#route=rough-fifth-parity), put the fifth-root cutoff, the archived quarter-power cutoff, and the complementary-factor weight side by side. The quarter-power statement concerns that weight. The original coefficient carries Liouville signs, and the analytic reduction to squarefree rough support is conditional.

## Round 7 · 加权粗糙矩与筛限 / Weighted rough moments and sieve levels

可从[粗糙支撑上的素数与三素数乘积](https://www.goldbach.tech/?lang=zh#route=rough-fifth-parity)出发，对照 Henriot 加权粗糙矩的权重、支撑和求和范围。给定偶数的带符号相关仍需独立输入。源文把无条件粗糙矩和秩压缩、带条件的筛限扩大及探索性 Vaughan 提升分别记载。[源文 Parts A–E](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R7_enlarged_sieve_henriot_and_triple_log_core.md#L12)

Compare the weights, support and summation ranges of the Henriot rough moments with those in the [rough-fifth parity track](https://www.goldbach.tech/?lang=en#route=rough-fifth-parity). Pointwise signed correlation at a fixed even target needs a separate input. The archive records the unconditional moment and rank estimates, the conditional sieve-level enlargement, and the exploratory Vaughan lift separately.

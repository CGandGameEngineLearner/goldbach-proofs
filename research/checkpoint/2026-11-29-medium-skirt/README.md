# 中模裙边：未完成的研究检查点

目标：`L-goldbach-frontier-skirt-medium-moduli`。本检查点记录尚未完成的研究；原冻结命题尚未证明，也没有提交或获得权威 Lean 裁决。

## 本地通过的结果

- `lean/SkirtNearFloorCheck.lean` 中的 `PEqualNP.Outside.MediumSkirtTransfer.near_floor_from_eleven_twelfths : NearZeroSignedFloor` 在 Lean 4.36.0、项目锁定的 Mathlib 环境中编译通过。它调用实际移植的 `ElevenTwelfths.dirichletL_ne_zero_of_re_gt_elevenTwelfths`，不以 GRH 或无零区作为额外前提。`#print axioms` 仅列出 `propext`、`Classical.choice`、`Quot.sound`。原始输出见 `reports/SkirtNearFloorCheck.lean.txt`。这不是项目权威核验，且它所导入的外部模块尚非项目允许的受信模块。
- `lean/SkirtSignedCutCheck.lean` 给出了 `eventual_floor_of_three_cuts`：三项 cut 同时成立时可推出原裙边下界。它是带前提的组合引理，不是对三项 cut 的证明。
- `lean/SkirtNearHighCheck.lean` 的 `high_spectrum_arc_energy_le` 对真实有限零点集合与谱核给出高虚部平方积分界；该子情形本身不能替代完整的近零点下界。
- `lean/SieveSlice.lean` 中 `OAI.CanonicalQuadraticSieve.highKernelNorm_le_squarePart_sum` 在锁定环境通过，检查时仅列出标准三公理；`reports/SieveSlice.txt` 留有输出。文件末尾的公理打印用于研究检查。
- `lean/ParallelSessionWIP.lean` 是另一会话留下的目标文件快照。该会话报告其在 Lean 4.36.0 下完整编译退出码为 0，但其中 `eventual_floor_of_variance` 明确依赖尚未证明的 `hVariance`，因此原命题仍未完成。`lean/UnitFourierExpansion.lean` 是单独通过编译、尚未并入该文件的角色与 Gauss 和展开。

## 尚缺什么

1. **FiniteFormulaError**：需要对插入实际有限零点和之后的残差证明要求的平方积分小量界。共享轮廓短窗、prime-power 修正与有限分解只是其中的部分步骤，还需处理横向截断、连续与离散核转换、低频截断和导子修正。
2. **FarZeroEnergy**：需要控制实部 `< 13/14` 的实际零点贡献及其平方积分。已有单零点窗口误差和参数预算不足以替代所需的零点密度或零点对均方估计。`lean/MediumSkirtMontgomeryBudget.lean`、`lean/PintzDensityExponent.lean` 与 `lean/DensityAllZerosBinnedCore.lean` 中的假设和范围必须保留。
3. **合规接入近零点证明**：当前外部证明的传递依赖共 305 个模块。编译器记录的声明行覆盖 6,414,920 字节；自动生成的单文件草稿在原 Windows 工作区为 7,477,123 字节，超过正式单文件 2,097,152 字节上限，已被项目 `local_check_proof` 拒绝。草稿本身尚未重新编译。12,633 条闭包记录中有 3,341 个常量没有独立源码范围，重放 tactic 可能还需补充声明。按 `reports/` 和 `slice.py` 可以继续调查；这些报告或大小统计不是正式证明。

[提案 #4279](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4279) 请求评估另一条 7/8 无零区导入路径；开放状态不代表获准。当前 11/12 路线使用实际证明，但仍需要可接受的依赖接入方式或新的短证明。此检查点不重复提出导入申请。

## 文件与重现

`lean/` 中的文件是各自独立的检查快照，不能直接把它们全部作为一个模块同时导入。`reports/` 保存本地输出和闭包记录；`patches/` 保存将固定上游源码适配到本次 Lean 4.36.0 环境的改动。两份补丁已分别对所列上游固定版本执行 `git apply --check --cached`。为避免在 PR 中重复收录大型未编译生成物，7.48 MB 端点草稿和 1.77 MB 密度草稿未加入；对应原文件和 `.olean` 缓存仍保存在原研究工作区。

可在**已有** Lean 4.36.0、Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的 Lake 环境内重现，不需要 `lake update`：

1. 准备干净的 [quasi-rh](https://github.com/AlexKontorovich/quasi-rh) 检出，固定到 `d26d846d6f3129017f06b6fd3f78dd72d361d60b`，并应用 `patches/quasi-rh-lean-4.36.patch`。
2. 准备干净的 [rellich-kondrachov](https://github.com/abenenson/rellich-kondrachov) 检出，固定到 `70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23`，并应用 `patches/rellich-kondrachov-lean-4.36.patch`。此补丁相对原始提交，包含上游兼容修改及本次移植修改。
3. 将环境变量 `SKIRT_QUASI_RH`、`SKIRT_RELLICH` 指向上述两个检出，`SKIRT_PORT_WORKSPACE` 指向新的临时目录；进入项目锁定的 `lean` 目录，执行 `lake env python <本目录>/rebuild.py --dry-run` 检查依赖图，再去掉 `--dry-run` 重建并检查端点。`SKIRT_Z11_BUILD_JOBS=1` 可限制并发。不要把尚未重建的输出当成核验结果。
4. 可将 `SKIRT_SLICE_SOURCE` 指向临时目录的 `z11/src`，用 `python slice.py --help` 查看裁剪参数。裁剪后的文件必须独立编译并通过项目静态守卫。

`rebuild.py` 和 `slice.py` 是将原本依赖本机绝对路径的脚本改为环境变量后的便携副本；依赖遍历已检查，完整重建记录来自原脚本与原工作区。

## 来源和许可

- 11/12 端点及其上游组件：[Alex Kontorovich 的 quasi-rh](https://github.com/AlexKontorovich/quasi-rh/tree/d26d846d6f3129017f06b6fd3f78dd72d361d60b)，Apache-2.0；该项目的 OAI 组件源于 [OpenAI math](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/DirichletL)。
- Rellich–Kondrachov：[Adam Benenson 的仓库](https://github.com/abenenson/rellich-kondrachov/tree/70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23)，Copyright 2026 Adam Benenson，Apache-2.0。
- 项目相关证明的原始作者和 PR 署名保留在对应 Lean 源码注释中。三份上游许可证副本见 `licenses/`。

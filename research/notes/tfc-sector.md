# 参数区与延拓：从实际基态到唯一性

本文按现有记录整理；所列内部结果是各自范围内的纸面证明和内部独立复核，未经同行评审。每个顶层结果仍须逐项核原声明、前提与复核；局部 Lean 已验收的范围另看验收记录，不把题面编译当作证明。原问题仍开放。已收录的完整证明见[证明索引](tfc-proof-index.md)。

目标是覆盖原方程允许参数中已论证的区域。拆法是先给所有真基态统一函数空间、原 Pohozaev 约束及质量/尾部控制，再以零核、严格比较或极限锚点局部分类，最后证明所有候选都进入同一局部图并保持尺度。

- TF-012→013→014：低阶核 p<2，依次扩展 q 范围；TF-011 提供实际权及零核。端点要保留严格余项；不能只证明某条连续分支。
- TF-015/016：高阶核分别处理 p<2 与 p≥2；TF-016 需同时支付边界变分、真实径向算子及全部候选的紧性，才能与牛顿或大 q 锚点接线。
- TF-019.01→019.02 与 TF-021/043：p>2 通过真实界面、密度高度或压力比较，保留严格等号及物理尺度；TF-023 走临界下端邻域。TF-031/032→034 和 TF-035/036→037/038/040 则以固定参数窗口加高 q 一致控制拼合。
- TF-049/050 与 TF-053/054 分别处理小 α 的高 q 与联动斜率两侧；TF-057 系列、073/074、080/081 处理记录中各自不同的参数盒和阈值，不可将其量词合并扩大。

**卡点与指导。** 历史 `key_failures_summary` 指出：已知单核不能直接套隐函数定理，仍须建立带权逆、合法正性锥、伸缩生成元以及真实态进入同一拓扑；固定轮廓的 α 展开也不能代替变动剖面的尾部控制。建议先核对每一步对所有基态是否统一，再处理真实源、两尾和尺度恢复。低阶核余下两片区域仍开放；一个固定点的结论不会自动推广至整片参数区。

## 精确结果与本地原始入口

- `L-tfc-tf-012`：低阶核、p<2、q<p+1 区域上的基态唯一。 [原来源或索引](tfc-proofs/047-uniqueness-proof.md)
- `L-tfc-tf-013`：将前项可容许范围扩大到 q≤(4p+2)/3，含上端点。 [原来源或索引](tfc-proofs/048-extension-proof.md)
- `L-tfc-tf-014`：同一低阶核和 p<2 下扩大到全部可容许 q≤2p。 [原来源或索引](tfc-proofs/072-uniqueness-proof.md)
- `L-tfc-tf-015`：N≥3、2<α<N、p<2 时的基态唯一，覆盖所有可容许的有限 q。 [原来源或索引](tfc-proofs/071-uniqueness-proof.md)
- `L-tfc-tf-016`：N≥3、2<α<N、p≥2 时的基态唯一，覆盖所有可容许的有限 q。 [原来源或索引](tfc-proofs/060-uniqueness-proof.md)
- `L-tfc-tf-017`：低阶核、p<2，在 q=2p 的右侧一个参数小区间上基态仍唯一。 [原来源或索引](tfc-proofs/058-q-threshold-openness-discriminator.md)
- `L-tfc-tf-018`：低阶核、p>2，在 q=2p(p−1)/(p−2) 左侧一个参数小区间上基态仍唯一。 [原来源或索引](tfc-proofs/057-q-minus-proof.md)
- `L-tfc-tf-019-01`：低阶核、p>2，覆盖全部 q≥2p 的基态唯一性。 [原来源或索引](tfc-proofs/029-uniqueness-proof.md)
- `L-tfc-tf-019-02`：低阶核、p>2，唯一性延至 q=2p 的左侧一个小区间，对所有基态共用同一宽度。 [原来源或索引](tfc-proofs/028-q-left-proof.md)
- `L-tfc-tf-020`：N=1、0<α<1、1+α<p<2 时，对所有可容许 q 得到基态唯一性。 [原来源或索引](tfc-proofs/064-uniqueness-proof.md)
- `L-tfc-tf-021`：N=1,2、p>2、p(2−α/N)≤q≤2p 的基态唯一性。 [原来源或索引](tfc-proofs/056-n12-uniqueness-proof.md)
- `L-tfc-tf-023`：低阶核、p>2，q 略高于可容许下端点时的原基态唯一性。 [原来源或索引](tfc-proofs/025-uniqueness-proof.md)
- `L-tfc-tf-026`：N≥3、p<2 时，牛顿核左侧的唯一性邻域可对所有可容许的有限 q 同时选取。 [原来源或索引](tfc-proofs/063-uniform-q-proof.md)
- `L-tfc-tf-030`：N=2，在 α=2−ε、p=2−aε 的联动极限、固定 q>4 及记录的 a 紧区间上，基态存在且唯一。 [原来源或索引](tfc-proofs/015-proof-v1.md)
- `L-tfc-tf-031`：固定低阶核和 4N/(N+α)<q<4，在 p=2 右侧一个邻域上基态唯一。 [原来源或索引](tfc-proofs/054-proof-v1.md)
- `L-tfc-tf-032`：N≥3、0<α<2、q=4 时，基态唯一性从 p=2 进入右侧邻域。 [原来源或索引](tfc-proofs/049-proof-v1.md)
- `L-tfc-tf-034`：低阶核，p=2 右侧可用一个共同的邻域覆盖所有可容许有限 q。 [原来源或索引](tfc-proofs/052-proof-v1.md)
- `L-tfc-tf-035`：N≥2、1<α<min(2,N)，在 p 略小于 2、q 充分大的整个区域上基态唯一。 [原来源或索引](tfc-proofs/035-proof-v1.md)
- `L-tfc-tf-036`：N≥2、0<α≤1 时，高 q 的同类结论延至 p=2 的左侧邻域。 [原来源或索引](tfc-proofs/037-proof-v1.md)
- `L-tfc-tf-037`：N≥2、1<α<min(2,N)，在 p=2 左侧一个共同邻域上覆盖所有可容许有限 q。 [原来源或索引](tfc-proofs/045-proof-v1.md)
- `L-tfc-tf-038`：α<1 时得到受上界约束的 q 窗口。α=1 时覆盖所有可容许的有限 q，均取 p 在 2 左侧。 [原来源或索引](tfc-proofs/041-proof-v1.md)
- `L-tfc-tf-040`：N≥2、0<α<1，p=2 左侧的一个共同邻域上覆盖所有可容许有限 q。 [原来源或索引](tfc-proofs/033-proof-v1.md)
- `L-tfc-tf-043`：N=1,2、p>2，基态唯一性延至压力阈值左侧的一个邻域。 [原来源或索引](tfc-proofs/055-proof-v1.md)
- `L-tfc-tf-049`：N≥2、1<p<2、固定 q>2p 时，充分小 α 的原基态唯一。 [原来源或索引](tfc-proofs/013-root-l1-lattice-uniqueness-t0.md)
- `L-tfc-tf-050`：给定 q₀>2p，α 的阈值可在全部有限 q≥q₀ 上统一选取。 [原来源或索引](tfc-proofs/014-uniform-high-q-t0.md)
- `L-tfc-tf-053`：充分小 α 下，2p≤q<2p+pτα 的下侧斜率区间上，原基态唯一。 [原来源或索引](tfc-proofs/010-pair-screen-t0.md)
- `L-tfc-tf-054`：充分小 α 下，q≥2p+pTα 的上侧斜率区间上，原基态唯一。 [原来源或索引](tfc-proofs/009-large-t-original-pair-t0.md)
- `L-tfc-tf-057-01`：2/p 足够小且 q/p 足够接近 2 时，原基态唯一。 [原来源或索引](tfc-proofs/087-root-proof-candidate-v2.md)
- `L-tfc-tf-057-03`：给出可由参数检验的正平均充分条件，推出原基态唯一，并有一族显式参数例。 [原来源或索引](tfc-proofs/085-explicit-positive-averaging-t0.md)
- `L-tfc-tf-057-05`：近线性参数区紧集上的原基态集合具紧性，为追踪唯一性可能最先失效的位置提供依据。 [原来源或索引](tfc-proofs/086-proof-v1.md)
- `L-tfc-tf-073`：同一三参数下，对高于给定显式阈值的有限 q，任意两个已有原基态互为平移。 [原来源或索引](tfc-proofs/091-finite-q-explicit-anchor-uniqueness-assembly-root-v1.md)
- `L-tfc-tf-074`：同一三参数附近存在一个有限的共同大 q 阈值，给出原方程模平移唯一性。 [原来源或索引](tfc-proofs/090-near-anchor-uniform-original-highq-proof-root-v1.md)
- `L-tfc-tf-080`：三维 α=ε² 的指定联合极限曲线上，每个足够小的固定正斜率给出原基态唯一性。 [原来源或索引](tfc-proofs/078-proof.md)
- `L-tfc-tf-081`：把上一条推广至 α=kε²、1/2≤k≤2，斜率在规定正紧区间上可统一选阈值。 [原来源或索引](tfc-proofs/079-design.md)

[逐题依赖、冻结说明及复核索引](tfc-proof-index.md) · 总体路线与失败记录（原记录 roadmap.zh.md） · 历史 key_failures_summary（原记录 working-internal-progress-v3.json）

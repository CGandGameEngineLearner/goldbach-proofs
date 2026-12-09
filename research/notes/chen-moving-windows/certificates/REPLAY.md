# 远移窗证书复算

以下命令在本目录运行。使用 64 位 Python 3 和 NumPy，本次核验使用 Python 3.12.10、NumPy 2.4.6。保留 Python 断言，按行串行运行全套积分可以降低内存峰值。所有权表均随附。随机数只用于选取有限个互异的小盒，每个入账小盒的贡献均用整数单独验证。没有抽到的小盒对该项下界贡献按零计。

## 临界窗二倍条件

`far_same_certificate.py total` 从已给分项作有理数加总。完整复算还需先运行各个分项命令。

```text
python -B far_same_certificate.py types
python -B far_same_certificate.py other
python -B far_same_certificate.py direct
python -B far_same_certificate.py reference
python -B far_same_certificate.py triples
python -B far_same_certificate.py convexity
python -B far_same_certificate.py trim
python -B far_same_certificate.py boxes
python -B far_same_certificate.py free
python -B far_same_certificate.py total
```

`convexity`、`trim`、`boxes` 也可以加 `--order r` 复算指定阶。三张权表是 `fixed_richert_e.json`、`far_alt_259.json`、`far_same_low6.json`。最后一张由第一张下调 14 项系数得到。好类型最大权为 $8249350/10^7$，标记乘积的指数上端为 $338/1000$。`other` 分别用 12000 格分阶与 8000 格复算原两表的高阶上界。直接项下界是 $20959719711133000/10^{16}$。新表的三因子损失上界是 $652312622021/10^{13}$。

至十因子的总证书给出
$$
0.825 R_2(I)+B_0\ge
\left(\frac{20959719711133000}{10^{16}}-
\frac{1600}{297}\frac{1181799105236429}{10^{16}}+o(1)\right)U.
$$
在假设 $B_0\le(2+o(1))J_0U$ 时，扣除 $2J_0$ 后的下界余量如下。

|计入的节省|允许乘数的有理下界|$0.825R_2/U$ 的主项余量|
|---|---:|---:|
|至八因子|$2407541811581897/1203725646750000$|$90518081897/1650000000000000$|
|至十因子|$21670790929141073/10833530820750000$|$3729287641073/14850000000000000$|

## 同一三因子和的实际上界

```text
python -B verify_fixed_inputs.py upper-sources
python -B verify_fixed_inputs.py upper
```

第一条通过 12000 格有向积分复算两张上界表 `fixed_richert_u1.json` 和 `far_good_y.json` 的高阶费用，分子分别为 $36290592023$、$46718135514$，共同分母为 $10^{13}$。第二条各取一半系数，复算直接项、三因子余量、四至六因子扣项和 $J_0$ 下界，向上取整后得到 $B_0\le(4.696041+o(1))J_0U$。直接运行 `python -B far_upper_mix.py --grid 8000 --order 6` 可查看同一组分项。

## 三组远移窗的直接下界

```text
python -B verify_fixed_inputs.py baseline
python -B verify_fixed_inputs.py windows
```

第一条用 `critical_dispersion_916.json` 在 20000 格、筛函数 1000 格、精度 $10^9$ 复算原切换积分 $4792631429917/10^{13}$，并逐项核对 `ml_pointwise_ml_all.json` 相对于原 685 条权的六项逐点非正修正。第二条使用这张修正表及 `chen_slice_advances.json` 重算三行，核对有理下界。三行也可各自运行。

```text
python -B chen_far_step.py .45675 --multiplier 1893/430 --fine
python -B chen_far_step.py .45650 --multiplier 967/220 --fine
python -B chen_far_step.py .45625 --multiplier 79/18 --fine
```

下表的后三列共同以 $10^{-13}$ 为单位。直接项减去切换积分乘 $K$，再向下取整即得末列。每一行给出 $R_2(I)\ge(\gamma+o(1))U$，其中 $H\ge N^\eta$、$A+H\le N^\alpha$。

|$\eta$|$\alpha$|$K$|直接项下界|切换积分上界|$10^{13}\gamma$|
|---:|---:|---:|---:|---:|---:|
|0.93|0.9465|1893/430|20529279549152|4657200718826|26765686971|
|0.94|0.9670|967/220|20490461796963|4656975938366|20935740599|
|0.95|0.9875|79/18|20451145689727|4656748824943|13192513588|

这些计算核验有限积分和有理数预算。把预算用于素数计数还用到证明正文中的直接短窗分布和短乘积窗切换引理。临界窗实际二倍上界仍待证明。

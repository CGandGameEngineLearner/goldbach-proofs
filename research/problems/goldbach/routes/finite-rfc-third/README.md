# 小偶数覆盖第三批 · Finite-range coverage III

令 \(C=4\cdot10^{18}\)、\(X(a)=\exp(\exp a)\)、\(T=X(32.7)\)。\(G_r(n)\) 要求 \(n=p+s\)，其中 \(p\) 为素数、\(s\ge2\)，且 \(s\) 的素因子按重数不超过 \(r\)。RFC1 要在 \(4\le n<X(50)\) 的全部偶数上得到 \(G_1\)，并在 \(C<n\le T\) 的全部偶数上得到 \(G_2\)。已发表的计算验证包含端点 \(C\)。[RFC1](../../../../RFC1-小偶数上的Goldbach.md) · [Oliveira e Silva、Herzog、Pardi](https://doi.org/10.1090/S0025-5718-2013-02787-1)

## Prime pair certificates

F01–F03 对应 FR-9001、FR-9002。对 \(C-4095\le p<C+32768\) 的大素数锚点，将 \(p-1\) 的完整分解和 Lucas 底数写成 CSV。候选最初由素数筛和整数因数分解产生。复核只用模幂、因子乘积、最大公因数与从 2 开始的归纳。CSV 有 4350 个非基例节点和 858 个锚点。每行是 \(p,a,q_1,\ldots,q_k\)，素因子 \(q_j\) 按重数列出。逐个以 \(\ell\mid p-1\) 检查 \(\gcd(a^{(p-1)/\ell}-1,p)=1\)。Mathlib 的 Lucas 判据只需要该模幂不等于 1。[Lucas 表](lucas.csv) · [Mathlib 判据](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LucasPrimality.lean)

对 \(n=C+130,C+132,\ldots,C+32768\)，从最大的 \(p<n\) 开始倒查，至多回退 28 个锚点，检验较小余数 \(q=n-p\) 的素性。相邻锚点间的偏移 \(t=n-p_i\) 可用 FR-7017 的平移见证语义一次核验。证书使用 767 个不同的大素数，\(q\le1499\)。首尾两对为 \((C+69,61)\)、\((C+32701,67)\)。回放生成的 16,320 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 5d510f2aeac701bce09653cdc8796a07791622f76904636cbebd46c00aaa4870。FR-8001 覆盖 \(C+2\) 至 \(C+128\)，两块相接后的下一个偶数是 \(C+32770\)。[FR-7017](https://www.movan.tech/goldbach/?lemma=L-goldbach-finite-witness-translate-bitset) · [FR-8001](https://www.movan.tech/goldbach/?lemma=L-goldbach-finite-post-boundary-prime-block)

在仓库根目录运行标准库 Python 3。可加上 --pairs PATH 写出供 Lean 消费的见证表。[回放](replay.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay.py
~~~

## Next separate block: through 1048576

`L-goldbach-finite-post-boundary-through-1048576` 把独立区块记录从 \(C+786432\) 推进到 \(C+1048576\)（下一个二幂边界）。F03 的打包筛窗在右端已经用尽：最大小侧补数 \(245771+524290+262142=1032203\) 距窗宽 \(1032204\) 仅余 1，而新块的最小补数 \(786435\) 已在旧窗之外。新模块把小因子筛推进到除数 \(2..1032\)、窗宽 \(1067008<1033^2\)，使补数 \(q=a+786434+2k\) 重新落窗；`survivors_prime` 的复合数论证随之改为「\(q<1067008\) 复合则最小素因子 \(<1033\)，故 \(\le 1031\le 1032\) 且在除数表中」。

58 个新锚点是奇偏移 \(a\le 18249\) 且 \(C-a\) 为素数者，由对 131,072 个目标的贪心集覆盖选出，全部附 Lucas 证书（\(p-1\) 完全分解与本原根由 SymPy 产生，299 个分解另经标准库 Pollard rho 独立复算）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 4d60f219479b2d7f5e8b7f83534e6dd47fa4f7436709ba059bd719ccbbc8d240。[任务](tasks/L-goldbach-finite-post-boundary-through-1048576.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough1048576.lean) · [回放](replay1048576.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay1048576.py --pairs /tmp/f04_pairs.csv
~~~

## Next separate block: through 1310720

`L-goldbach-finite-post-boundary-through-1310720` 把独立区块记录从 \(C+1048576\) 推进到 \(C+1310720\)（下一个二幂边界）。打包筛推进到除数 \(2..1152\)、窗宽 \(1329152<1153^2\)，使补数 \(q=a+1048578+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<1329152\) 复合则最小素因子 \(<1153\)，故 \(\le 1152\) 且在除数表中」。

79 个锚点中 76 个继承自已核验模块：F04 的全部 58 个偏移，加上 F02 的 68 个偏移中 \(\le 18249\) 的 21 个（去重后），素性经两模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 8 个目标，由 3 个新锚点（奇偏移 \(1877,4551,9197\)，\(C-a\) 为素数）经贪心补齐，全部附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 21 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 fe149a06ba5559e6f612d16380ce4aee6f44820548bd5c1557125af8d846985c。[任务](tasks/L-goldbach-finite-post-boundary-through-1310720.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough1310720.lean) · [回放](replay1310720.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay1310720.py --pairs /tmp/f05_pairs.csv
~~~

## Next separate block: through 1572864

`L-goldbach-finite-post-boundary-through-1572864` 把独立区块记录从 \(C+1310720\) 推进到 \(C+1572864\)（宽度 262144 的下一块）。打包筛推进到除数 \(2..1276\)、窗宽 \(1592000<1277^2\)，使补数 \(q=a+1310722+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<1592000\) 复合则最小素因子 \(<1277\)，故 \(\le 1276\) 且在除数表中」。

82 个锚点中 79 个继承自已核验模块：F05 的完整偏移池（含 F04 的全部 58 个偏移与 F02 的 68 个偏移中 \(\le 18249\) 的 21 个），素性经 F05 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 5 个目标，由 3 个新锚点（奇偏移 \(651,1197,12971\)，\(C-a\) 为素数）经贪心补齐，全部附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 18 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 9dd9e0753b447ef5440623c987ac63bd89420a4829ead784b3a1112172b77eed。[任务](tasks/L-goldbach-finite-post-boundary-through-1572864.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough1572864.lean) · [回放](replay1572864.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay1572864.py --pairs /tmp/f06_pairs.csv
~~~

## Next separate block: through 1835008

`L-goldbach-finite-post-boundary-through-1835008` 把独立区块记录从 \(C+1572864\) 推进到 \(C+1835008\)（宽度 262144 的下一块）。打包筛推进到除数 \(2..1362\)、窗宽 \(1856000<1363^2\)，使补数 \(q=a+1572866+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<1856000\) 复合则最小素因子 \(<1363\)，故 \(\le 1362\) 且在除数表中」。

85 个锚点中 82 个继承自已核验模块：F06 的完整偏移池（含 F04/F05 的全部偏移与 F02 的 68 个偏移中 \(\le 18249\) 的 21 个），素性经 F06 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 5 个目标，由 3 个新锚点（奇偏移 \(117,209,419\)，\(C-a\) 为素数）经贪心补齐，全部附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 17 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 c150af116ff55d2ff631e594bd95c4aa03f5b12b37f922a6c2b951464423a957。[任务](tasks/L-goldbach-finite-post-boundary-through-1835008.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough1835008.lean) · [回放](replay1835008.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay1835008.py --pairs /tmp/f07_pairs.csv
~~~

## Next separate block: through 2097152

`L-goldbach-finite-post-boundary-through-2097152` 把独立区块记录从 \(C+1835008\) 推进到 \(C+2097152\)（下一个二幂边界 \(2^{21}\)）。打包筛推进到除数 \(2..1454\)、窗宽 \(2116000<1455^2\)，使补数 \(q=a+1835010+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<2116000\) 复合则最小素因子 \(<1455\)，故 \(\le 1454\) 且在除数表中」。

88 个锚点中 85 个继承自已核验模块：F07 的完整偏移池（含 F04/F05/F06 的全部偏移与 F02 的 68 个偏移中 \(\le 18249\) 的 21 个），素性经 F07 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 6 个目标，由 3 个新锚点（奇偏移 \(239,1367,1461\)，\(C-a\) 为素数）经贪心补齐，全部附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 21 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 c74b2c1840f9c33daa182f9ce2d0f0e459815c78de6dfd0b84f0ccd0f39e6731。[任务](tasks/L-goldbach-finite-post-boundary-through-2097152.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough2097152.lean) · [回放](replay2097152.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay2097152.py --pairs /tmp/f08_pairs.csv
~~~

## Coverage hole: through 262144

\L-goldbach-finite-post-boundary-through-262144\ 填补 FR-9002（右端 \(C+32768\)）与独立区块 F02（左端 \(C+262146\)）之间的覆盖空洞 \([C+32770, C+262144]\)（114,688 个偶数），验收后独立区块记录自 \(C+2\) 起连续。打包筛用除数 \(2..713\)、窗宽 \(508000<714^2\)，使补数 \(q=a+32770+2k\) 落窗；\survivors_prime\ 的复合数论证随之改为「\(q<508000\) 复合则最小素因子 \(<714\)，故 \(\le 713\) 且在除数表中」。

68 个锚点全部继承自已核验的 F02 模块（完整偏移池，\(\le 245771\)），素性经 F02 的 \nchors_prime\ 经内核复核的成员表传递复用，无需任何新证书——F02 池恰好覆盖空洞的全部目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 \decide +kernel\ 复核。回放生成的 114,688 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 f264a67b12be0a4f5145a467771892f48947c735f5db78993b7397a10f456324。[任务](tasks/L-goldbach-finite-post-boundary-through-262144.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough262144.lean) · [回放](replay262144.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay262144.py --pairs /tmp/f09_pairs.csv
~~~

## Next separate block: through 2359296

`L-goldbach-finite-post-boundary-through-2359296` 把独立区块记录从 \(C+2097152\) 推进到 \(C+2359296\)。打包筛推进到除数 \(2..1542\)、窗宽 \(2380000<1543^2\)，使补数 \(q=a+2097154+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<2380000\) 复合则最小素因子 \(<1543\)，故 \(\le 1542\) 且在除数表中」。

91 个锚点中 88 个继承自已核验模块：F08 的完整偏移池（含 F04/F05/F06/F07 的全部偏移与 F02 的 68 个偏移中 \(\le 18249\) 的 21 个），素性经 F08 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 6 个目标，由 3 个新锚点（奇偏移 \(491,1451,4557\)，\(C-a\) 为素数）经贪心补齐，全部附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 15 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 ed873225f0678a2bc260d8dbcd836fab0547812c48bd3d2365e88cb87074952c。[任务](tasks/L-goldbach-finite-post-boundary-through-2359296.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough2359296.lean) · [回放](replay2359296.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay2359296.py --pairs /tmp/f10_pairs.csv
~~~

## Next separate block: through 2621440

`L-goldbach-finite-post-boundary-through-2621440` 把独立区块记录从 \(C+2359296\) 推进到 \(C+2621440\)。打包筛推进到除数 \(2..1626\)、窗宽 \(2647000<1627^2\)，使补数 \(q=a+2359298+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<2647000\) 复合则最小素因子 \(<1627\)，故 \(\le 1626\) 且在除数表中」。

92 个锚点中 91 个继承自已核验模块：F10 的完整偏移池（本身含 F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F10 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 2 个目标，由 1 个新锚点（奇偏移 \(8853\)，\(C-a\) 为素数）补齐，附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 4 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 5b84a9c25b26626971f669f36df802d4b2c4cc5dd024d8f1d08711562e47dd4c。[任务](tasks/L-goldbach-finite-post-boundary-through-2621440.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough2621440.lean) · [回放](replay2621440.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay2621440.py --pairs /tmp/f11_pairs.csv
~~~

## Next separate block: through 2883584

`L-goldbach-finite-post-boundary-through-2883584` 把独立区块记录从 \(C+2621440\) 推进到 \(C+2883584\)。打包筛推进到除数 \(2..1708\)、窗宽 \(2910000<1709^2\)，使补数 \(q=a+2621442+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<2910000\) 复合则最小素因子 \(<1709\)，故 \(\le 1708\) 且在除数表中」。

94 个锚点中 92 个继承自已核验模块：F11 的完整偏移池（本身含 F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F11 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 2 个目标，由 2 个新锚点（奇偏移 \(309\)、\(503\)，\(C-a\) 为素数）各补 1 个，附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 11 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 83c511f3d808e94fd7bbe1e934c4c470914463ec963eb8415127a5c3eb0d47fa。[任务](tasks/L-goldbach-finite-post-boundary-through-2883584.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough2883584.lean) · [回放](replay2883584.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay2883584.py --pairs /tmp/f12_pairs.csv
~~~

## Next separate block: through 3145728

`L-goldbach-finite-post-boundary-through-3145728` 把独立区块记录从 \(C+2883584\) 推进到 \(C+3145728\)。打包筛推进到除数 \(2..1782\)、窗宽 \(3170000<1783^2\)，使补数 \(q=a+2883586+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<3170000\) 复合则最小素因子 \(<1783\)，故 \(\le 1782\) 且在除数表中」。

96 个锚点中 94 个继承自已核验模块：F12 的完整偏移池（本身含 F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F12 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 5 个目标，由 2 个新锚点（奇偏移 \(3159\)、\(4781\)，\(C-a\) 为素数）补足（分别覆盖 3 个与 2 个），附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 10 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 b996097ea8e6e4d266fabb26fb305b5cbad4382fb52bc11b1ef97887d24c922a。[任务](tasks/L-goldbach-finite-post-boundary-through-3145728.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough3145728.lean) · [回放](replay3145728.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay3145728.py --pairs /tmp/f13_pairs.csv
~~~

## Next separate block: through 3407872

`L-goldbach-finite-post-boundary-through-3407872` 把独立区块记录从 \(C+3145728\) 推进到 \(C+3407872\)。打包筛推进到除数 \(2..1860\)、窗宽 \(3435000<1861^2\)，使补数 \(q=a+3145730+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<3435000\) 复合则最小素因子 \(<1861\)，故 \(\le 1860\) 且在除数表中」。

97 个锚点中 96 个继承自已核验模块：F13 的完整偏移池（本身含 F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F13 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 1 个目标，由 1 个新锚点（奇偏移 \(1223\)，\(C-a\) 为素数）补足，附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 5 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 1743486d45697441d3fb85edf90d2c13bc214235733e34c63cee9f57545e0dc0。[任务](tasks/L-goldbach-finite-post-boundary-through-3407872.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough3407872.lean) · [回放](replay3407872.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay3407872.py --pairs /tmp/f14_pairs.csv
~~~

## Next separate block: through 3670016

`L-goldbach-finite-post-boundary-through-3670016` 把独立区块记录从 \(C+3407872\) 推进到 \(C+3670016\)。打包筛推进到除数 \(2..1932\)、窗宽 \(3696000<1933^2\)，使补数 \(q=a+3407874+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<3696000\) 复合则最小素因子 \(<1933\)，故 \(\le 1932\) 且在除数表中」。

98 个锚点中 97 个继承自已核验模块：F14 的完整偏移池（本身含 F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F14 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 2 个目标，由 1 个新锚点（奇偏移 \(4179\)，\(C-a\) 为素数）补足，附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 5 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 c328be7f755693ad5d2c372161eee01186b9c4a176a4c4ecfde74075a78b8c87。[任务](tasks/L-goldbach-finite-post-boundary-through-3670016.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough3670016.lean) · [回放](replay3670016.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay3670016.py --pairs /tmp/f15_pairs.csv
~~~

## Next separate block: through 3932160

`L-goldbach-finite-post-boundary-through-3932160` 把独立区块记录从 \(C+3670016\) 推进到 \(C+3932160\)。打包筛推进到除数 \(2..1992\)、窗宽 \(3960000<1993^2\)，使补数 \(q=a+3670018+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<3960000\) 复合则最小素因子 \(<1993\)，故 \(\le 1992\) 且在除数表中」。

98 个锚点全部继承自已核验的 F15 模块（完整偏移池，本身含 F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F15 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F15 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 b3dbec9cdcb3f9c8426fe71dadaa3fccb34c622ea8606a82ae1e93d45514ec2e。[任务](tasks/L-goldbach-finite-post-boundary-through-3932160.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough3932160.lean) · [回放](replay3932160.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay3932160.py --pairs /tmp/f16_pairs.csv
~~~

## Next separate block: through 4194304

`L-goldbach-finite-post-boundary-through-4194304` 把独立区块记录从 \(C+3932160\) 推进到 \(C+4194304\)。打包筛推进到除数 \(2..2052\)、窗宽 \(4214000<2053^2\)，使补数 \(q=a+3932162+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<4214000\) 复合则最小素因子 \(<2053\)，故 \(\le 2052\) 且在除数表中」。

98 个锚点全部继承自已核验的 F16 模块（完整偏移池，本身含 F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F16 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F16 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 46b097ddd958c043ead1fe2f7f0d01608049d1db76771dcaf6c6a4c5a6dcf9e7。[任务](tasks/L-goldbach-finite-post-boundary-through-4194304.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough4194304.lean) · [回放](replay4194304.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay4194304.py --pairs /tmp/f17_pairs.csv
~~~

## Next separate block: through 4456448

`L-goldbach-finite-post-boundary-through-4456448` 把独立区块记录从 \(C+4194304\) 推进到 \(C+4456448\)。打包筛推进到除数 \(2..2128\)、窗宽 \(4475000<2129^2\)，使补数 \(q=a+4194306+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<4475000\) 复合则最小素因子 \(<2129\)，故 \(\le 2128\) 且在除数表中」。

100 个锚点中 98 个继承自已核验的 F17 模块（完整偏移池，本身含 F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F17 模块的 `anchors_prime` 在 import 链上传递复用；另有 2 个新锚点（113、1167，`4\cdot10^{18}-a` 为素数）覆盖继承池漏掉的 2 个目标，各带全新 Lucas 见证链。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 95c7b4b75989bc700422d89246f789e5fbc5f47fcf2dc885781a633d9d764c1f。[任务](tasks/L-goldbach-finite-post-boundary-through-4456448.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough4456448.lean) · [回放](replay4456448.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay4456448.py --pairs /tmp/f18_pairs.csv
~~~

## Next separate block: through 4718592

`L-goldbach-finite-post-boundary-through-4718592` 把独立区块记录从 \(C+4456448\) 推进到 \(C+4718592\)。打包筛推进到除数 \(2..2178\)、窗宽 \(4737000<2179^2\)，使补数 \(q=a+4456450+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<4737000\) 复合则最小素因子 \(<2179\)，故 \(\le 2178\) 且在除数表中」。

100 个锚点全部继承自已核验的 F18 模块（完整偏移池，本身含 F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F18 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F18 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 83a7801d60dff2bffbf0a77bc78b995b812acb274dd6fc94838d9d8b1ec2bed0。[任务](tasks/L-goldbach-finite-post-boundary-through-4718592.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough4718592.lean) · [回放](replay4718592.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay4718592.py --pairs /tmp/f19_pairs.csv
~~~

## Next separate block: through 4980736

`L-goldbach-finite-post-boundary-through-4980736` 把独立区块记录从 \(C+4718592\) 推进到 \(C+4980736\)。打包筛推进到除数 \(2..2236\)、窗宽 \(5000000<2237^2\)，使补数 \(q=a+4718594+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<5000000\) 复合则最小素因子 \(<2237\)，故 \(\le 2236\) 且在除数表中」。

101 个锚点中 100 个继承自已核验的 F19 模块（完整偏移池，本身含 F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F19 模块的 `anchors_prime` 在 import 链上传递复用；继承池恰好漏掉 2 个目标，由 1 个新锚点 1311（\(C-1311\) 素，带 5 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 ecc9ca220d82eac4d258a103035edf2ce1646228523879d3d06983cece6b046c。[任务](tasks/L-goldbach-finite-post-boundary-through-4980736.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough4980736.lean) · [回放](replay4980736.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay4980736.py --pairs /tmp/f20_pairs.csv
~~~

## Next separate block: through 5242880

`L-goldbach-finite-post-boundary-through-5242880` 把独立区块记录从 \(C+4980736\) 推进到 \(C+5242880\)。打包筛推进到除数 \(2..2296\)、窗宽 \(5270000<2297^2\)，使补数 \(q=a+4980738+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<5270000\) 复合则最小素因子 \(<2297\)，故 \(\le 2296\) 且在除数表中」。

102 个锚点中 101 个继承自已核验的 F20 模块（完整偏移池，本身含 F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F20 模块的 `anchors_prime` 在 import 链上传递复用；继承池恰好漏掉 1 个目标，由 1 个新锚点 777（\(C-777\) 素，带 5 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 3dcbc51a6b01123e113df2bbf7ef918885e61ac4bb2f927b91dae588c7f436ed。[任务](tasks/L-goldbach-finite-post-boundary-through-5242880.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough5242880.lean) · [回放](replay5242880.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay5242880.py --pairs /tmp/f21_pairs.csv
~~~

## Next separate block: through 5505024

`L-goldbach-finite-post-boundary-through-5505024` 把独立区块记录从 \(C+5242880\) 推进到 \(C+5505024\)。打包筛推进到除数 \(2..2350\)、窗宽 \(5525000<2351^2\)，使补数 \(q=a+5242882+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<5525000\) 复合则最小素因子 \(<2351\)，故 \(\le 2350\) 且在除数表中」。

105 个锚点中 102 个继承自已核验的 F21 模块（完整偏移池，本身含 F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F21 模块的 `anchors_prime` 在 import 链上传递复用；继承池漏掉 4 个目标，由 3 个新锚点 509、1059、3041（\(C-a\) 素，分别带 7、5、4 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 42e36abfab25cc92d4aaede3af86fe47f6a331b3814bc38b90cc10e65a3e3588。[任务](tasks/L-goldbach-finite-post-boundary-through-5505024.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough5505024.lean) · [回放](replay5505024.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay5505024.py --pairs /tmp/f22_pairs.csv
~~~

## Next separate block: through 5767168

`L-goldbach-finite-post-boundary-through-5767168` 把独立区块记录从 \(C+5505024\) 推进到 \(C+5767168\)。打包筛推进到除数 \(2..2410\)、窗宽 \(5790000<2411^2\)，使补数 \(q=a+5505026+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<5790000\) 复合则最小素因子 \(<2411\)，故 \(\le 2410\) 且在除数表中」。

106 个锚点中 105 个继承自已核验的 F22 模块（完整偏移池，本身含 F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F22 模块的 `anchors_prime` 在 import 链上传递复用；继承池漏掉 1 个目标，由 1 个新锚点 1133（\(C-a\) 素，带 4 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 4dfe8b8c9eed0b4b8f956dc24cda8a54530614d4aef13fc5a6061ba12035a770。[任务](tasks/L-goldbach-finite-post-boundary-through-5767168.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough5767168.lean) · [回放](replay5767168.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay5767168.py --pairs /tmp/f23_pairs.csv
~~~

## Next separate block: through 6029312

`L-goldbach-finite-post-boundary-through-6029312` 把独立区块记录从 \(C+5767168\) 推进到 \(C+6029312\)。打包筛推进到除数 \(2..2466\)、窗宽 \(6050000<2467^2\)，使补数 \(q=a+5767170+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<6050000\) 复合则最小素因子 \(<2467\)，故 \(\le 2466\) 且在除数表中」。

107 个锚点中 106 个继承自已核验的 F23 模块（完整偏移池，本身含 F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F23 模块的 `anchors_prime` 在 import 链上传递复用；继承池漏掉 1 个目标，由 1 个新锚点 449（\(C-a\) 素，带 5 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 0e3a722052df4dfa7b91e358bcfb2289b3c9b04e0d717431a8460a2d4202cbf5。[任务](tasks/L-goldbach-finite-post-boundary-through-6029312.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough6029312.lean) · [回放](replay6029312.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay6029312.py --pairs /tmp/f24_pairs.csv
~~~

## Next separate block: through 6291456

`L-goldbach-finite-post-boundary-through-6291456` 把独立区块记录从 \(C+6029312\) 推进到 \(C+6291456\)。打包筛推进到除数 \(2..2520\)、窗宽 \(6310000<2521^2\)，使补数 \(q=a+6029314+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<6310000\) 复合则最小素因子 \(<2521\)，故 \(\le 2520\) 且在除数表中」。

108 个锚点中 107 个继承自已核验的 F24 模块（完整偏移池，本身含 F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F24 模块的 `anchors_prime` 在 import 链上传递复用；继承池漏掉 1 个目标，由 1 个新锚点 1829（\(C-a\) 素，带 3 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 91c179bb74d3cd268fbb9e4edb9e73eb0c998f909f669bbe2d1363106d058814。[任务](tasks/L-goldbach-finite-post-boundary-through-6291456.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough6291456.lean) · [回放](replay6291456.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay6291456.py --pairs /tmp/f25_pairs.csv
~~~

## Next separate block: through 6553600

`L-goldbach-finite-post-boundary-through-6553600` 把独立区块记录从 \(C+6291456\) 推进到 \(C+6553600\)。打包筛推进到除数 \(2..2578\)、窗宽 \(6575000<2579^2\)，使补数 \(q=a+6291458+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<6575000\) 复合则最小素因子 \(<2579\)，故 \(\le 2578\) 且在除数表中」。

108 个锚点全部继承自已核验的 F25 模块（完整偏移池，本身含 F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F25 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F25 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 7e7d94a5b6862baac9e9345cb85b8a7469fddfd98a19d3c8cb0955fd9c84a28d。[任务](tasks/L-goldbach-finite-post-boundary-through-6553600.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough6553600.lean) · [回放](replay6553600.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay6553600.py --pairs /tmp/f26_pairs.csv
~~~

## Next separate block: through 6815744

`L-goldbach-finite-post-boundary-through-6815744` 把独立区块记录从 \(C+6553600\) 推进到 \(C+6815744\)。打包筛推进到除数 \(2..2616\)、窗宽 \(6835000<2617^2\)，使补数 \(q=a+6553602+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<6835000\) 复合则最小素因子 \(<2617\)，故 \(\le 2616\) 且在除数表中」。

109 个锚点中 108 个继承自已核验的 F26 模块（完整偏移池，本身含 F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F26 模块的 `anchors_prime` 在 import 链上传递复用；继承池漏掉 2 个目标，由 1 个新锚点 5367（\(C-a\) 素，带 6 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 351fa608b1aec3a8ba0ee12b3dd832eaf10801d8742c8c19552303e2becdf367。[任务](tasks/L-goldbach-finite-post-boundary-through-6815744.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough6815744.lean) · [回放](replay6815744.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay6815744.py --pairs /tmp/f27_pairs.csv
~~~

## Next separate block: through 7077888

`L-goldbach-finite-post-boundary-through-7077888` 把独立区块记录从 \(C+6815744\) 推进到 \(C+7077888\)。打包筛推进到除数 \(2..2666\)、窗宽 \(7100000<2667^2\)，使补数 \(q=a+6815746+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<7100000\) 复合则最小素因子 \(<2667\)，故 \(\le 2666\) 且在除数表中」。

110 个锚点中 109 个继承自已核验的 F27 模块（完整偏移池，本身含 F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F27 模块的 `anchors_prime` 在 import 链上传递复用，无需新证书。继承池漏掉 2 个目标，由 1 个新锚点（奇偏移 \(1443\)，\(C-a\) 为素数）补齐，附全新 Lucas 证书（\(p-1\) 完全分解由试验除法加 Pollard rho 产生，回放脚本独立复算 6 个分解）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 db18332c52b41dd270578f678201cb12a989573ace7024a3ea89104143cf7341。[任务](tasks/L-goldbach-finite-post-boundary-through-7077888.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough7077888.lean) · [回放](replay7077888.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay7077888.py --pairs /tmp/f28_pairs.csv
~~~

## Next separate block: through 7340032

`L-goldbach-finite-post-boundary-through-7340032` 把独立区块记录从 \(C+7077888\) 推进到 \(C+7340032\)。打包筛推进到除数 \(2..2712\)、窗宽 \(7360000<2713^2\)，使补数 \(q=a+7077890+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<7360000\) 复合则最小素因子 \(<2713\)，故 \(\le 2712\) 且在除数表中」。

110 个锚点全部继承自已核验的 F28 模块（完整偏移池，本身含 F27/F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F28 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F28 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 36e5592bdff6e03e9994b57e312249f6e3e0f043f8ee5f124dec514dd8fa76ac。[任务](tasks/L-goldbach-finite-post-boundary-through-7340032.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough7340032.lean) · [回放](replay7340032.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay7340032.py --pairs /tmp/f29_pairs.csv
~~~

## Next separate block: through 7602176

`L-goldbach-finite-post-boundary-through-7602176` 把独立区块记录从 \(C+7340032\) 推进到 \(C+7602176\)。打包筛推进到除数 \(2..2766\)、窗宽 \(7630000<2767^2\)，使补数 \(q=a+7340034+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<7630000\) 复合则最小素因子 \(<2767\)，故 \(\le 2766\) 且在除数表中」。

110 个锚点全部继承自已核验的 F29 模块（完整偏移池，本身含 F28/F27/F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F29 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F29 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 6dc20840c7cc29180240197c0aa8b2eb00884f1b06356f3a9a0c8cdaa5027c85。[任务](tasks/L-goldbach-finite-post-boundary-through-7602176.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough7602176.lean) · [回放](replay7602176.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay7602176.py --pairs /tmp/f30_pairs.csv
~~~

## Next separate block: through 7864320

`L-goldbach-finite-post-boundary-through-7864320` 把独立区块记录从 \(C+7602176\) 推进到 \(C+7864320\)。打包筛推进到除数 \(2..2818\)、窗宽 \(7890000<2819^2\)，使补数 \(q=a+7602178+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<7890000\) 复合则最小素因子 \(<2819\)，故 \(\le 2818\) 且在除数表中」。

110 个锚点全部继承自已核验的 F30 模块（完整偏移池，本身含 F29/F28/F27/F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F30 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F30 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 4a7e79b2fab6c21cbc078625d73127821f727ef1e96435f8e4890251fcf8728f。[任务](tasks/L-goldbach-finite-post-boundary-through-7864320.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough7864320.lean) · [回放](replay7864320.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay7864320.py --pairs /tmp/f31_pairs.csv
~~~

## Next separate block: through 8126464

`L-goldbach-finite-post-boundary-through-8126464` 把独立区块记录从 \(C+7864320\) 推进到 \(C+8126464\)。打包筛推进到除数 \(2..2856\)、窗宽 \(8150000<2857^2\)，使补数 \(q=a+7864322+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<8150000\) 复合则最小素因子 \(<2857\)，故 \(\le 2856\) 且在除数表中」。

110 个锚点全部继承自已核验的 F31 模块（完整偏移池，本身含 F30/F29/F28/F27/F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F31 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F31 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 434e9112112ff76210979cdc26436d3754266cee1e433ceceb5bc2421c1e7e83。[任务](tasks/L-goldbach-finite-post-boundary-through-8126464.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough8126464.lean) · [回放](replay8126464.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay8126464.py --pairs /tmp/f32_pairs.csv
~~~

## Next separate block: through 8388608

`L-goldbach-finite-post-boundary-through-8388608` 把独立区块记录从 \(C+8126464\) 推进到 \(C+8388608\)。打包筛推进到除数 \(2..2902\)、窗宽 \(8410000<2903^2\)，使补数 \(q=a+8126466+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<8410000\) 复合则最小素因子 \(<2903\)，故 \(\le 2902\) 且在除数表中」。

111 个锚点中 110 个继承自已核验的 F32 模块（完整偏移池，本身含 F31/F30/F29/F28/F27/F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F32 模块的 `anchors_prime` 在 import 链上传递复用；继承池漏掉 1 个目标，由 1 个新锚点 701（\(C-a\) 素，带 7 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 2a12eee51456110f04b61bc23aa3a3281a861cb1514318c073b2cba78d7fffa7。[任务](tasks/L-goldbach-finite-post-boundary-through-8388608.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough8388608.lean) · [回放](replay8388608.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay8388608.py --pairs /tmp/f33_pairs.csv
~~~

## Next separate block: through 8650752

`L-goldbach-finite-post-boundary-through-8650752` 把独立区块记录从 \(C+8388608\) 推进到 \(C+8650752\)。打包筛推进到除数 \(2..2952\)、窗宽 \(8700000<2953^2\)，使补数 \(q=a+8388610+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<8700000\) 复合则最小素因子 \(<2953\)，故 \(\le 2952\) 且在除数表中」。

111 个锚点全部继承自已核验的 F33 模块（完整偏移池，本身含 F32/F31/F30/F29/F28/F27/F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F33 模块的 `anchors_prime` 在 import 链上传递复用，无需任何新证书——F33 池恰好覆盖本块全部 131,072 个目标（回放独立复筛确认 0 个漏失）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 f19f05db0a7a3112303b0e82cb2b0b7c1fe2b226178686255b75473af87a2497。[任务](tasks/L-goldbach-finite-post-boundary-through-8650752.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough8650752.lean) · [回放](replay8650752.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay8650752.py --pairs /tmp/f34_pairs.csv
~~~

## Next separate block: through 8912896

`L-goldbach-finite-post-boundary-through-8912896` 把独立区块记录从 \(C+8650752\) 推进到 \(C+8912896\)。打包筛推进到除数 \(2..2998\)、窗宽 \(8935000<2999^2\)，使补数 \(q=a+8650754+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<8935000\) 复合则最小素因子 \(<2999\)，故 \(\le 2998\) 且在除数表中」。

112 个锚点中 111 个继承自已核验的 F34 模块（完整偏移池，本身含 F33/F32/F31/F30/F29/F28/F27/F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F34 模块的 `anchors_prime` 在 import 链上传递复用；继承池漏掉 1 个目标，由 1 个新锚点 3369（\(C-a\) 素，带 5 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 7f6cf5991645bdb595a357ff9ded580a21f75c6007d76dbc69940d0261e733ac。[任务](tasks/L-goldbach-finite-post-boundary-through-8912896.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough8912896.lean) · [回放](replay8912896.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay8912896.py --pairs /tmp/f35_pairs.csv
~~~

## Next separate block: through 9175040

`L-goldbach-finite-post-boundary-through-9175040` 把独立区块记录从 \(C+8912896\) 推进到 \(C+9175040\)。打包筛推进到除数 \(2..3036\)、窗宽 \(9195000<3037^2\)，使补数 \(q=a+8912898+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<9195000\) 复合则最小素因子 \(<3037\)，故 \(\le 3036\) 且在除数表中」。

113 个锚点中 112 个继承自已核验的 F35 模块（完整偏移池，本身含 F34/F33/F32/F31/F30/F29/F28/F27/F26/F25/F24/F23/F22/F21/F20/F19/F18/F17/F16/F15/F14/F13/F12/F11/F10/F08/F04/F05/F06/F07 的全部偏移与 F02 的 21 个 \(\le 18249\) 偏移），素性经 F35 模块的 `anchors_prime` 在 import 链上传递复用；继承池漏掉 1 个目标，由 1 个新锚点 3281（\(C-a\) 素，带 4 段 Lucas 见证链）补齐。目标位图与周期掩码仍由内核 `decide +kernel` 复核。锚链复用 F02 模块的通用位图引理（`lowMask`、`advances`、`unionBy`、`period`）。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 5b847623e0e6908fddcc6fbe040120bbb96ed27fecdb927909d5c93364b7ba12。[任务](tasks/L-goldbach-finite-post-boundary-through-9175040.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough9175040.lean) · [回放](replay9175040.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay9175040.py --pairs /tmp/f36_pairs.csv
~~~

## Next separate block: through 9437184

`L-goldbach-finite-post-boundary-through-9437184` 把独立区块记录从 \(C+9175040\) 推进到 \(C+9437184\)。打包筛推进到除数 \(2..3078\)、窗宽 \(9460000<3079^2\)，使补数 \(q=a+9175042+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<9460000\) 复合则最小素因子 \(<3079\)，故 \(\le 3078\) 且在除数表中」。

**闭包重构（fold）**：F04–F36 的线性依赖链在 F36 到达社区闭包上限 32，F37 起改为自包含偏移池——本模块只依赖 F02 模块（闭包降为 1）。113 个锚点全部继承 F36 池（0 新锚点，池恰好覆盖本块全部目标）：21 个属于 F02 偏移池的锚点继续委托其 `anchors_prime`；其余 92 个锚点在本模块内带新推导的 Lucas 见证链，由 `primality` 内核逐一复核，不再依赖未合并的 F04–F36 模块。锚点分发按 ≤16 元的 `certSlice` 分片（93 路 Or 超出实例解析深度）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 d74031de69d49d06710c59c6bb88e671241c8cc4022e50e59c1d2c47ec89f62c。[任务](tasks/L-goldbach-finite-post-boundary-through-9437184.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough9437184.lean) · [回放](replay9437184.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay9437184.py --pairs /tmp/f37_pairs.csv
~~~

## Next separate block: through 9699328

`L-goldbach-finite-post-boundary-through-9699328` 把独立区块记录从 \(C+9437184\) 推进到 \(C+9699328\)。打包筛推进到除数 \(2..3120\)、窗宽 \(9740000<3121^2\)，使补数 \(q=a+9437186+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<9740000\) 复合则最小素因子 \(<3121\)，故 \(\le 3120\) 且在除数表中」。

113 个锚点全部继承 F37 的折叠偏移池（0 新锚点，池恰好覆盖本块全部 131,072 个目标，回放独立复筛确认 0 个漏失）。沿用 F37 的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 92 个锚点沿用 F37 折叠时新推导的 Lucas 见证链并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 092d4a63eddcdb3df89347e54908124bd3052172be27b4aa44bb4b3fc5ce254b。[任务](tasks/L-goldbach-finite-post-boundary-through-9699328.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough9699328.lean) · [回放](replay9699328.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay9699328.py --pairs /tmp/f38_pairs.csv
~~~

## Next separate block: through 9961472

`L-goldbach-finite-post-boundary-through-9961472` 把独立区块记录从 \(C+9699328\) 推进到 \(C+9961472\)（下一个二幂边界 \(2^{20}\cdot9.5\)）。打包筛推进到除数 \(2..3162\)、窗宽 \(9980000<3163^2\)，使补数 \(q=a+9699330+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<9980000\) 复合则最小素因子 \(<3163\)，故 \(\le 3162\) 且在除数表中」。

113 个锚点全部继承 F38 的折叠偏移池（0 新锚点，池恰好覆盖本块全部 131,072 个目标，回放独立复筛确认 0 个漏失）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 92 个锚点沿用 F37 折叠时新推导的 Lucas 见证链并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界收紧为 \(a\le 18249\)。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 9c0ca5e155a68dfa0b6311423331918d9ae9a9358cb363f63ed709d3265f375f。[任务](tasks/L-goldbach-finite-post-boundary-through-9961472.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough9961472.lean) · [回放](replay9961472.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay9961472.py --pairs /tmp/f39_pairs.csv
~~~

## Next separate block: through 10223616

`L-goldbach-finite-post-boundary-through-10223616` 把独立区块记录从 \(C+9961472\) 推进到 \(C+10223616\)（二幂刻度 \(2^{20}\cdot 9.75\)）。打包筛推进到除数 \(2..3202\)、窗宽 \(10245000<3203^2\)，使补数 \(q=a+9961474+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<10245000\) 复合则最小素因子 \(<3203\)，故 \(\le 3202\) 且在除数表中」。

113 个锚点全部继承 F39 的折叠偏移池（0 新锚点，池恰好覆盖本块全部 131,072 个目标，回放独立复筛确认 0 个漏失）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 92 个锚点沿用 F37 折叠时新推导的 Lucas 见证链并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 21383\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 35ae22113ad6b3b4db04de14e8e2e77f81d0e8f3d58123e691502af56512795a。[任务](tasks/L-goldbach-finite-post-boundary-through-10223616.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough10223616.lean) · [回放](replay10223616.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay10223616.py --pairs /tmp/f40_pairs.csv
~~~

## Next separate block: through 10485760

`L-goldbach-finite-post-boundary-through-10485760` 把独立区块记录从 \(C+10223616\) 推进到 \(C+10485760\)（二幂刻度 \(2^{20}\cdot 10\)）。打包筛推进到除数 \(2..3250\)、窗宽 \(10505000<3251^2\)，使补数 \(q=a+10223618+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<10505000\) 复合则最小素因子 \(<3251\)，故 \(\le 3250\) 且在除数表中」。

115 个锚点 = 113 个继承 F40 的折叠偏移池 + 2 个新锚点（6221、1893，覆盖继承池漏掉的 3 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 94 个锚点沿用 F37 折叠时新推导的 Lucas 见证链并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 19239\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 cf54105a6c5558c6f2548c88dfc10d56b1860aada2c0e2c557b5447029fc997e。[任务](tasks/L-goldbach-finite-post-boundary-through-10485760.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough10485760.lean) · [回放](replay10485760.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay10485760.py --pairs /tmp/f41_pairs.csv
~~~

## Next separate block: through 10747904

`L-goldbach-finite-post-boundary-through-10747904` 把独立区块记录从 \(C+10485760\) 推进到 \(C+10747904\)（右端恰为 \(10485760+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3298\)、窗宽 \(10770000<3299^2\)，使补数 \(q=a+10485762+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<10770000\) 复合则最小素因子 \(<3299\)，故 \(\le 3298\) 且在除数表中」。

116 个锚点 = 115 个继承 F41 的折叠偏移池 + 1 个新锚点（2297，覆盖继承池漏掉的 1 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 95 个锚点携带本地 Lucas 见证链（94 条沿用折叠池、2297 为本块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 22095\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 1354f7339007d983857d51017c2895ebe87ab150da27a239596b7af11af47021。[任务](tasks/L-goldbach-finite-post-boundary-through-10747904.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough10747904.lean) · [回放](replay10747904.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay10747904.py --pairs /tmp/f42_pairs.csv
~~~

## Next separate block: through 11010048

`L-goldbach-finite-post-boundary-through-11010048` 把独立区块记录从 \(C+10747904\) 推进到 \(C+11010048\)（右端恰为 \(10747904+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3322\)、窗宽 \(11030000<3323^2\)，使补数 \(q=a+10747906+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<11030000\) 复合则最小素因子 \(<3323\)，故 \(\le 3322\) 且在除数表中」。

116 个锚点全部继承 F42 的折叠偏移池（0 新锚点，池恰好覆盖本块全部 131,072 个目标，回放独立复筛确认 0 个漏失）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 95 个锚点沿用本地 Lucas 见证链（94 条沿用折叠池、2297 为 F42 块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 19951\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 0ef2e05e5e889e5d882840d604dc6d3b1a4057753f3587056716b494b0554e8b。[任务](tasks/L-goldbach-finite-post-boundary-through-11010048.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough11010048.lean) · [回放](replay11010048.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay11010048.py --pairs /tmp/f43_pairs.csv
~~~

## Next separate block: through 11272192

`L-goldbach-finite-post-boundary-through-11272192` 把独立区块记录从 \(C+11010048\) 推进到 \(C+11272192\)（右端恰为 \(11010048+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3360\)、窗宽 \(11295000<3361^2\)，使补数 \(q=a+11010050+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<11295000\) 复合则最小素因子 \(<3361\)，故 \(\le 3360\) 且在除数表中」。

118 个锚点 = 116 个继承 F43 的折叠偏移池 + 2 个新锚点（4049、699，覆盖继承池漏掉的 3 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 97 个锚点沿用本地 Lucas 见证链（95 条沿用折叠池、4049 与 699 为本块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 22807\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 499a707925f29bd18bbf615198645bd3b19524e48aad3add3d5e4c87a7bc0b2c。[任务](tasks/L-goldbach-finite-post-boundary-through-11272192.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough11272192.lean) · [回放](replay11272192.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay11272192.py --pairs /tmp/f44_pairs.csv
~~~

## Next separate block: through 11534336

`L-goldbach-finite-post-boundary-through-11534336` 把独立区块记录从 \(C+11272192\) 推进到 \(C+11534336\)（右端恰为 \(11272192+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3406\)、窗宽 \(11560000<3407^2\)，使补数 \(q=a+11272194+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<11560000\) 复合则最小素因子 \(<3407\)，故 \(\le 3406\) 且在除数表中」。

118 个锚点全部继承 F44 的折叠偏移池（0 新锚点，池恰好覆盖本块全部 131,072 个目标，回放独立复筛确认 0 个漏失）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 97 个锚点沿用本地 Lucas 见证链（95 条沿用折叠池、4049 与 699 为 F44 块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 25663\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 d2841de16f9e4ccd410e3b4504824de3be1a59160a981d08d561bbf7e7e71cfc。[任务](tasks/L-goldbach-finite-post-boundary-through-11534336.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough11534336.lean) · [回放](replay11534336.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay11534336.py --pairs /tmp/f45_pairs.csv
~~~

## Next separate block: through 11796480

`L-goldbach-finite-post-boundary-through-11796480` 把独立区块记录从 \(C+11534336\) 推进到 \(C+11796480\)（右端恰为 \(11534336+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3448\)、窗宽 \(11820000<3449^2\)，使补数 \(q=a+11534338+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<11820000\) 复合则最小素因子 \(<3449\)，故 \(\le 3448\) 且在除数表中」。

119 个锚点 = 118 个继承 F45 的折叠偏移池 + 1 个新锚点（2007，覆盖继承池漏掉的 1 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 98 个锚点沿用本地 Lucas 见证链（97 条沿用折叠池、2007 为本块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 23519\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 17cc21db8e3a2ca3cd8242a8aece3a5544c00ed607cb580ca550f7ecc2dbece8。[任务](tasks/L-goldbach-finite-post-boundary-through-11796480.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough11796480.lean) · [回放](replay11796480.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay11796480.py --pairs /tmp/f46_pairs.csv
~~~

## Next separate block: through 12058624

`L-goldbach-finite-post-boundary-through-12058624` 把独立区块记录从 \(C+11796480\) 推进到 \(C+12058624\)（右端恰为 \(11796480+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3490\)、窗宽 \(12080000<3491^2\)，使补数 \(q=a+11796482+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<12080000\) 复合则最小素因子 \(<3491\)，故 \(\le 3490\) 且在除数表中」。

120 个锚点 = 119 个继承 F46 的折叠偏移池 + 1 个新锚点（1857，覆盖继承池漏掉的 1 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 99 个锚点沿用本地 Lucas 见证链（98 条沿用折叠池、1857 为本块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 21375\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 73092c2d2bc96a52e19a425b8cddd70423d1a722090a5d41ead8b708db1fff86。[任务](tasks/L-goldbach-finite-post-boundary-through-12058624.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough12058624.lean) · [回放](replay12058624.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay12058624.py --pairs /tmp/f47_pairs.csv
~~~

## Next separate block: through 12320768

`L-goldbach-finite-post-boundary-through-12320768` 把独立区块记录从 \(C+12058624\) 推进到 \(C+12320768\)（右端恰为 \(12058624+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3516\)、窗宽 \(12340000<3517^2\)，使补数 \(q=a+12058626+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<12340000\) 复合则最小素因子 \(<3517\)，故 \(\le 3516\) 且在除数表中」。

121 个锚点 = 120 个继承 F47 的折叠偏移池 + 1 个新锚点（2459，覆盖继承池漏掉的 1 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 100 个锚点沿用本地 Lucas 见证链（99 条沿用折叠池、2459 为本块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 19231\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 94ac157728d27233008421a2c20b7aafa41b1be50e77f26426fab30a4b408018。[任务](tasks/L-goldbach-finite-post-boundary-through-12320768.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough12320768.lean) · [回放](replay12320768.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay12320768.py --pairs /tmp/f48_pairs.csv
~~~

## Next separate block: through 12320768

`L-goldbach-finite-post-boundary-through-12320768` 把独立区块记录从 \(C+12058624\) 推进到 \(C+12320768\)（右端恰为 \(12058624+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3516\)、窗宽 \(12340000<3517^2\)，使补数 \(q=a+12058626+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<12340000\) 复合则最小素因子 \(<3517\)，故 \(\le 3516\) 且在除数表中」。

121 个锚点 = 120 个继承 F47 的折叠偏移池 + 1 个新锚点（2459，覆盖继承池漏掉的 1 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 100 个锚点沿用本地 Lucas 见证链（99 条沿用折叠池、2459 为本块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 19231\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 94ac157728d27233008421a2c20b7aafa41b1be50e77f26426fab30a4b408018。[任务](tasks/L-goldbach-finite-post-boundary-through-12320768.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough12320768.lean) · [回放](replay12320768.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay12320768.py --pairs /tmp/f48_pairs.csv
~~~

## Next separate block: through 12582912

`L-goldbach-finite-post-boundary-through-12582912` 把独立区块记录从 \(C+12320768\) 推进到 \(C+12582912\)（右端恰为 \(12320768+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3556\)、窗宽 \(12610000<3557^2\)，使补数 \(q=a+12320770+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<12610000\) 复合则最小素因子 \(<3557\)，故 \(\le 3556\) 且在除数表中」。

123 个锚点 = 121 个继承 F48 的折叠偏移池 + 2 个新锚点（6041、13431，覆盖继承池漏掉的 4 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 102 个锚点沿用本地 Lucas 见证链（100 条沿用折叠池、6041 与 13431 为本块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 27087\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 5aa3c38413520a8e38c928ca9010f32b5962572637a63bcb9894232b97c76eb5。[任务](tasks/L-goldbach-finite-post-boundary-through-12582912.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough12582912.lean) · [回放](replay12582912.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay12582912.py --pairs /tmp/f49_pairs.csv
~~~

## Next separate block: through 12845056

`L-goldbach-finite-post-boundary-through-12845056` 把独立区块记录从 \(C+12582912\) 推进到 \(C+12845056\)（右端恰为 \(12582912+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3592\)、窗宽 \(12870000<3593^2\)，使补数 \(q=a+12582914+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<12870000\) 复合则最小素因子 \(<3593\)，故 \(\le 3592\) 且在除数表中」。

124 个锚点 = 123 个继承 F49 的折叠偏移池 + 1 个新锚点（1721，覆盖继承池漏掉的 1 个目标，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 103 个锚点沿用本地 Lucas 见证链（102 条沿用折叠池、1721 为本块新推导）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 24943\)（= 窗宽−1−块右端）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 34c72d9aa5e556b8a9ddf161c14ffbf78b0a23fdd52b16c226f53dd6ed138962。[任务](tasks/L-goldbach-finite-post-boundary-through-12845056.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough12845056.lean) · [回放](replay12845056.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay12845056.py --pairs /tmp/f50_pairs.csv
~~~

## Next separate block: through 13107200

`L-goldbach-finite-post-boundary-through-13107200` 把独立区块记录从 \(C+12845056\) 推进到 \(C+13107200\)（右端恰为 \(12845056+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3630\)、窗宽 \(13130000<3631^2\)，使补数 \(q=a+12845058+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<13130000\) 复合则最小素因子 \(<3631\)，故 \(\le 3630\) 且在除数表中」。

124 个锚点全部继承 F50 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 103 个锚点沿用本地 Lucas 见证链（全部沿用折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 22799\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 da545d3ab4ca32a9d2a1ec041b1a1da0a7b9794abfa837bfdc667752f0a294b5。[任务](tasks/L-goldbach-finite-post-boundary-through-13107200.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough13107200.lean) · [回放](replay13107200.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay13107200.py --pairs /tmp/f51_pairs.csv
~~~

## Next separate block: through 13369344

`L-goldbach-finite-post-boundary-through-13369344` 把独立区块记录从 \(C+13107200\) 推进到 \(C+13369344\)（右端恰为 \(13107200+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3670\)、窗宽 \(13390000<3671^2\)，使补数 \(q=a+13107202+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<13390000\) 复合则最小素因子 \(<3671\)，故 \(\le 3670\) 且在除数表中」。

125 个锚点 = 继承 F51 的折叠偏移池 124 个（该池漏失本块目标仅 1 个）+ 新鲜锚点 1251 独家补齐（回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 104 个锚点带本地 Lucas 见证链（103 条沿用折叠池、1 条为本块新推导的 1251）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 20655\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 78539909399251e40069dcbca54fdd3024d76ddf06cd302d5f6a6dba40b9a8f8。[任务](tasks/L-goldbach-finite-post-boundary-through-13369344.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough13369344.lean) · [回放](replay13369344.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay13369344.py --pairs /tmp/f52_pairs.csv
~~~

## Next separate block: through 13631488

`L-goldbach-finite-post-boundary-through-13631488` 把独立区块记录从 \(C+13369344\) 推进到 \(C+13631488\)（右端恰为 \(13369344+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3696\)、窗宽 \(13650000<3697^2\)，使补数 \(q=a+13369346+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<13650000\) 复合则最小素因子 \(<3697\)，故 \(\le 3696\) 且在除数表中」。

125 个锚点全部继承 F52 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 104 个锚点沿用本地 Lucas 见证链（全部沿用折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 18511\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 f26b4257ddbeaf7fcfe37fa9b6f07f7652a56e48c51bc12b7b1543f8d3f42639。[任务](tasks/L-goldbach-finite-post-boundary-through-13631488.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough13631488.lean) · [回放](replay13631488.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay13631488.py --pairs /tmp/f53_pairs.csv
~~~

## Next separate block: through 13893632

`L-goldbach-finite-post-boundary-through-13893632` 把独立区块记录从 \(C+13631488\) 推进到 \(C+13893632\)（右端恰为 \(13631488+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3732\)、窗宽 \(13920000<3733^2\)，使补数 \(q=a+13631490+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<13920000\) 复合则最小素因子 \(<3733\)，故 \(\le 3732\) 且在除数表中」。

125 个锚点全部继承 F53 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 104 个锚点沿用本地 Lucas 见证链（全部沿用折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 26367\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 d02e9f43b51c777bc7a388d5ebde3a59894e8f7aed3bc0c0999fcbbf91a4935f。[任务](tasks/L-goldbach-finite-post-boundary-through-13893632.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough13893632.lean) · [回放](replay13893632.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay13893632.py --pairs /tmp/f54_pairs.csv
~~~

## Next separate block: through 14155776

`L-goldbach-finite-post-boundary-through-14155776` 把独立区块记录从 \(C+13893632\) 推进到 \(C+14155776\)（右端恰为 \(13893632+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3766\)、窗宽 \(14180000<3767^2\)，使补数 \(q=a+13893634+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<14180000\) 复合则最小素因子 \(<3767\)，故 \(\le 3766\) 且在除数表中」。

125 个锚点全部继承 F54 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 104 个锚点沿用本地 Lucas 见证链（全部沿用折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 24223\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 234c8c75af4314f5ff845068ea6e5265e7224c2faf75b0cd4b78c4f82a699f05。[任务](tasks/L-goldbach-finite-post-boundary-through-14155776.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough14155776.lean) · [回放](replay14155776.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay14155776.py --pairs /tmp/f55_pairs.csv
~~~

## Next separate block: through 14417920

`L-goldbach-finite-post-boundary-through-14417920` 把独立区块记录从 \(C+14155776\) 推进到 \(C+14417920\)（右端恰为 \(14155776+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3802\)、窗宽 \(14440000<3803^2\)，使补数 \(q=a+14155778+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<14440000\) 复合则最小素因子 \(<3803\)，故 \(\le 3802\) 且在除数表中」。

125 个锚点全部继承 F55 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 104 个锚点沿用本地 Lucas 见证链（全部沿用折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 22079\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 897cd3a3b61f15f12f1adcf7adb3b3b80b0a3887fd35801a19333aa32874a4c3。[任务](tasks/L-goldbach-finite-post-boundary-through-14417920.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough14417920.lean) · [回放](replay14417920.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay14417920.py --pairs /tmp/f56_pairs.csv
~~~

## Next separate block: through 14680064

`L-goldbach-finite-post-boundary-through-14680064` 把独立区块记录从 \(C+14417920\) 推进到 \(C+14680064\)（右端恰为 \(14417920+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3846\)、窗宽 \(14700000<3847^2\)，使补数 \(q=a+14417922+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<14700000\) 复合则最小素因子 \(<3847\)，故 \(\le 3846\) 且在除数表中」。

125 个锚点全部继承 F56 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 104 个锚点沿用本地 Lucas 见证链（全部沿用折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 19935\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 6accda842eb55d7789ea43d82e27c47911ea0aac8b2bd2e6e42e366921373a3a。[任务](tasks/L-goldbach-finite-post-boundary-through-14680064.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough14680064.lean) · [回放](replay14680064.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay14680064.py --pairs /tmp/f57_pairs.csv
~~~

## Next separate block: through 14942208

`L-goldbach-finite-post-boundary-through-14942208` 把独立区块记录从 \(C+14680064\) 推进到 \(C+14942208\)（右端恰为 \(14680064+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3876\)、窗宽 \(14970000<3877^2\)，使补数 \(q=a+14680066+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<14970000\) 复合则最小素因子 \(<3877\)，故 \(\le 3876\) 且在除数表中」。

125 个锚点全部继承 F57 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 104 个锚点沿用本地 Lucas 见证链（全部沿用折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 27791\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 f7bf0d15617fe4b39b77062a5474565adbc1252db362ee9303890c53f29e4901。[任务](tasks/L-goldbach-finite-post-boundary-through-14942208.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough14942208.lean) · [回放](replay14942208.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay14942208.py --pairs /tmp/f58_pairs.csv
~~~

## Next separate block: through 15204352

`L-goldbach-finite-post-boundary-through-15204352` 把独立区块记录从 \(C+14942208\) 推进到 \(C+15204352\)（右端恰为 \(14942208+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3906\)、窗宽 \(15230000<3907^2\)，使补数 \(q=a+14942210+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<15230000\) 复合则最小素因子 \(<3907\)，故 \(\le 3906\) 且在除数表中」。

126 个锚点 = 继承 F58 的折叠偏移池 125 个（该池漏失本块目标仅 1 个）+ 新鲜锚点 3983 独家补齐（回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 105 个锚点带本地 Lucas 见证链（104 条沿用折叠池、1 条为本块新推导的 3983）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 25647\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 05c59378b1fc5cbd3891bee97da24796b7076784c8fa25862d9a79661a73390a。[任务](tasks/L-goldbach-finite-post-boundary-through-15204352.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough15204352.lean) · [回放](replay15204352.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay15204352.py --pairs /tmp/f59_pairs.csv
~~~

## Next separate block: through 15466496

`L-goldbach-finite-post-boundary-through-15466496` 把独立区块记录从 \(C+15204352\) 推进到 \(C+15466496\)（右端恰为 \(15204352+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3942\)、窗宽 \(15490000<3943^2\)，使补数 \(q=a+15204354+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<15490000\) 复合则最小素因子 \(<3943\)，故 \(\le 3942\) 且在除数表中」。

126 个锚点全部继承 F59 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 105 个锚点沿用本地 Lucas 见证链（全部继承折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 23503\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 9989f5dc3746601cb14f17de599f72a785b2b9fde829ef6d445ff9ce7a79a5bc。[任务](tasks/L-goldbach-finite-post-boundary-through-15466496.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough15466496.lean) · [回放](replay15466496.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay15466496.py --pairs /tmp/f60_pairs.csv
~~~

## Next separate block: through 15728640

`L-goldbach-finite-post-boundary-through-15728640` 把独立区块记录从 \(C+15466496\) 推进到 \(C+15728640\)（右端恰为 \(15466496+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..3988\)、窗宽 \(15750000<3989^2\)，使补数 \(q=a+15466498+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<15750000\) 复合则最小素因子 \(<3989\)，故 \(\le 3988\) 且在除数表中」。

127 个锚点 = 继承 F60 的折叠偏移池 126 个（该池漏失本块目标仅 1 个）+ 新鲜锚点 2673 独家补齐（回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 106 个锚点带本地 Lucas 见证链（105 条沿用折叠池、1 条为本块新推导的 2673）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 21359\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 beb49dd9ad6a322ecf70d1e07377349f46d73cb37fc704476fa731fe30120548。[任务](tasks/L-goldbach-finite-post-boundary-through-15728640.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough15728640.lean) · [回放](replay15728640.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay15728640.py --pairs /tmp/f61_pairs.csv
~~~

## Next separate block: through 15990784

`L-goldbach-finite-post-boundary-through-15990784` 把独立区块记录从 \(C+15728640\) 推进到 \(C+15990784\)（右端恰为 \(15728640+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..4002\)、窗宽 \(16010000<4003^2\)，使补数 \(q=a+15728642+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<16010000\) 复合则最小素因子 \(<4003\)，故 \(\le 4002\) 且在除数表中」。

127 个锚点全部继承 F61 的折叠偏移池（继承池漏失目标 0 个，直接全覆盖，回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 106 个锚点沿用本地 Lucas 见证链（全部继承折叠池，无新推导链）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 19215\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 ca7734341e7529ae1ce6bf208414fe115a4a8c502b49450d1ed5588dfc05a594。[任务](tasks/L-goldbach-finite-post-boundary-through-15990784.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough15990784.lean) · [回放](replay15990784.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay15990784.py --pairs /tmp/f62_pairs.csv
~~~

## Next separate block: through 16252928

`L-goldbach-finite-post-boundary-through-16252928` 把独立区块记录从 \(C+15990784\) 推进到 \(C+16252928\)（右端恰为 \(15990784+262144\)，块长恒为 131,072 个偶数）。打包筛推进到除数 \(2..4048\)、窗宽 \(16280000<4049^2\)，使补数 \(q=a+15990786+2k\) 落窗；`survivors_prime` 的复合数论证随之改为「\(q<16280000\) 复合则最小素因子 \(<4049\)，故 \(\le 4048\) 且在除数表中」。

128 个锚点 = 继承 F62 的折叠偏移池 127 个（该池漏失本块目标仅 1 个）+ 新鲜锚点 3543 独家补齐（回放独立复筛确认）。沿用 F37 起的闭包纪律：本模块仅依赖 F02 模块（闭包 1），21 个属于 F02 偏移池的锚点委托其 `anchors_prime`，其余 107 个锚点带本地 Lucas 见证链（106 条沿用折叠池、1 条为本块新推导的 3543）并经 `primality` 内核逐一复核；锚点分发沿用 `certSlice` 分片，锚点界为 \(a\le 27071\)（= 窗宽−1−块右端，池内 a_max 仍 18249）。目标位图与周期掩码仍由内核 `decide +kernel` 复核。回放生成的 131,072 行 \(n,p,q\) 使用十进制和 LF，SHA-256 为 a75a26853569d16642d724776371c259900aa9218caae6badfdd3402ddb399bf。[任务](tasks/L-goldbach-finite-post-boundary-through-16252928.json) · [模块](../../../../../lean/Conjectures/Goldbach/FinitePostBoundaryThrough16252928.lean) · [回放](replay16252928.py)

~~~sh
python3 -B research/problems/goldbach/routes/finite-rfc-third/replay16252928.py --pairs /tmp/f63_pairs.csv
~~~

## Rough remainder wheel

F04–F07 对应 FR-9003 至 FR-9006。模 \(W=30030\) 的十二个基类由 FR-8002 覆盖。对每类保留十六个同余的素数。它们分别在从 17 到 73 的十五个素模上有互不相同的余数。最大发现值为 \(B=19\,495\,926\,503\)。对于给定偶数 \(n\ge B+2\)，先取满足 \((n-b,W)=1\) 的基类。每个额外素数至多消去该类的一个候选，剩下的候选给出 \(2\le n-p\) 且每个素因子至少为 79。通过投影纤维大小合并该表，所需枚举范围为模 \(W\) 的 15,015 个偶余类。候选表的 SHA-256 为 d57127f950d88c642bba0788c71d8c462343550505ce7330899c74cc8b328355。[候选表](wheel.csv) · [FR-8002](https://www.movan.tech/goldbach/?lemma=L-goldbach-finite-wheel-unit-base)

对 \(22\le n<B+2<11^{11}\)，FR-7006 的模 210 见证给 11 粗余项。\(4\le n\le20\) 的九个素数对在 RFC1 列出。回放核对 \(e^{19/5}<45<11\log79\) 和 \(e^5<297/2<34\log79\)。结合 \(79^{\Omega(n-p)}\le n-p<n\)，得到两个原型的 \(G_{10}\)、\(G_{33}\) 候选定理。FR-9006 要求同一个 \(p\) 同时满足两条因子数界。[回放](replay.py) · [粗度到因子数](https://www.movan.tech/goldbach/?lemma=L-goldbach-finite-rough-factor-power)

## Fixed major arcs

F08–F15 使用同一子域 \(D_*=\{n:C<n<X(19/5),\ 30\mid n\}\)。对 \(Q=105\)、\(1\le q\le Q\) 和每个既约分子 \(a\) 取圆周半宽 \(h_q=Q/(qn)\)。Farey 分离给任意不同圆周中心之间的距离至少 \(1/(qs)\)，而 \(Q(q+s)<n\) 保证两弧互斥。模一的两个半弧借周期性合成中心 \(0/1\) 的一个对称积分。对其它中心直接用 \(\alpha=a/q+\beta\)。[Farey 间隙归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2509) · [既有分离引理](https://www.movan.tech/goldbach/?lemma=L-goldbach-arc-disjoint)

记 \(e(x)=e^{2\pi i x}\)、\(V_n(\beta)=\sum_{k=1}^n e(k\beta)\)、\(M_q(\beta)=\mu(q)V_n(\beta)/\varphi(q)\) 和 \(S_n(\alpha)=\sum_{k=1}^n \Lambda(k)e(k\alpha)\)。令 \(A,A_0\) 分别为 \(S_n^2,M_q^2\) 乘 \(e(-n\alpha)\) 后在各弧积分的实部总和。令 \(U,V\) 分别为 \(\lvert S_n-M_q\rvert^2,\lvert M_q\rvert^2\) 的各弧积分和。

- **FR-9007–9010。** 以 \(t=n\beta\) 缩放。相位的弦长给归一化 \(V_n\) 对 \(e(t/2)\operatorname{sinc}(\pi t)\) 的误差 \(2\pi|t|/n\)。对平方和平方模积分，误差均至多 \(4\pi (Q/q)^2/n\)。截断核 \(K_q=\int_{-Q/q}^{Q/q}\operatorname{sinc}^2(\pi t)\,dt\) 在 \(0\) 和 \(1\) 之间，且 \(K_q\ge1-2q/(9Q)\)。模型按既约分子求和后的系数为 \(\mu(q)^2c_q(-n)/\varphi(q)^2\)。\(q\mid30\) 的贡献至少 \(26/7\)，其余负项总损失小于 \(201/1000\)。能量表使用 \(\sum_{q\le105}\mu(q)^2/\varphi(q)\)。回放核对两个有理数表和 \(236336/n\) 的离散误差，给出模型目标 \(A_0/n>7/2\)、\(V/n<6\)。[回放](replay.py) · [Ramanujan 和的 CRT](https://www.movan.tech/goldbach/?lemma=L-goldbach-ram-crt)
- **FR-9011–9013。** 对单位类 \(a\bmod q\)，以 \(D_m=\psi(m;q,a)-m/\varphi(q)\) 作 Abel 求和。先用 \(m(\log(8\cdot10^9)+1)\) 控制 \(m<8\cdot10^9\)，再用 BMOR 的 \(\lvert D_m\rvert\le m/(840\log m)\) 对余下前缀求和。中段截至 \(6\cdot10^{14}\) 时用 \(\log m>22\)，其后用 \(\log m>34\)，端点 \(m=n\) 用 \(\log n>42\)。前两段贡献合计小于 \(n/10^9\)（对 \(|\beta|\le Q/n\)）。尾段保留 \(\pi|\beta|n^2/(840\cdot34)\)。\(q=1,2\) 都从模 4 的两条单位类推得，素数幂用非单位 Mangoldt 质量另计。[BMOR 定理 1.1](https://arxiv.org/abs/1802.00085)
- **FR-9012–9013。** 对每个 \(\beta\) 将单位类误差零延拓到所有剩余类。完整加法 Parseval 给误差平方和的因子 \(q\)，限制既约分子仍有同一上界。非单位质量至多 \(3\log n\)，用平方和范数的三角不等式加回。取 \(c_q=2\)（\(q=1,2\)）或 \(1\)（\(q\ge3\)），\(\alpha_q=c_q/(840\cdot42)+10^{-8}\)、\(\delta_q=c_q105(22/7)/(840\cdot34q)\)。用 \(u=|\beta|/h_q\) 积分，\(q\) 项对 \(U/n\) 的贡献上界为 \(210\varphi(q)(\alpha_q^2+\alpha_q\delta_q+\delta_q^2/3)\)。有理数总和小于 \(3/40\)，约为 0.073310599。最大的三项来自 \(q=1,2,3\)。[回放](replay.py) · [BMOR 原任务](https://www.movan.tech/goldbach/?lemma=L-goldbach-fixed-ap-bmor-psi)
- **FR-9014–9015。** 展开平方，用 Cauchy–Schwarz 得 \(A\ge A_0-2\sqrt{UV}-U\)。取 \(U/n\le1/10\)，即 \(A/n>37/20\)。FR-9015 显式挑战同一子域同一弧宽的真实补弧损失 \(\le9n/5\)。若得到这条界，扣掉 FR-7019 的素数幂预算后仍有超过 \(n(1/20-10^{-5})\) 的正余量。还需要兑现 FR-9013 的 BMOR 输入。F13 沿用现有 BMOR ID，核对 \(q\le105\) 的表和低零点证书。F15 的正性组合沿用 FR-7021 和满圆系数恒等式。[显式幂预算](https://www.movan.tech/goldbach/?lemma=L-goldbach-finite-power-contamination-budget) · [正余量组合](https://www.movan.tech/goldbach/?lemma=L-goldbach-finite-band-fixed-loss-bridge)
- **FR-9022。** F12 的带符号备选项从单位类复权 \(F\) 出发。对每个 \(d\mid q\)，用 \(F_d(y)=\sum_{r\equiv y\bmod d}F(r)\) 表示纤维质量。对既约分子的平方和乘 \(e(-na/q)\) 后恰等于 \(\sum_{d\mid q}d\mu(q/d)\sum_y F_d(y)F_d(n-y)\)。这条恒等式保留符号、复相位和 \(d=1\) 项，允许将 \(d>1\) 的项接到第三章的部分反射。实际积分还乘共同的 \(e(-n\beta)\)，并需补入非单位项及其交叉项。[素幂 Ramanujan 和](https://www.movan.tech/goldbach/?lemma=L-goldbach-ram-prime-power)

## Weighted sieve and Chen counts

**F16–F20。** 采用千早爱音（Visio-Vanitas）原稿的加权筛。令 \(A\) 为 \(p\le n\) 的素数中 \(p\nmid n\) 且 \(n-p\) 无小于 \(z\) 的素因子者。FR-9016 用整数权 \(2w\)，从和中精确扣除 \(p=n-1\) 的贡献。FR-9023 在这个底集上写出一次和平方整除的两组实际计数，并剔除整除 \(n\) 的筛素数。FR-9017 在同一权重上将支持判据推广到 \(r\) 个因子，条件是 \(y^{r+1}\ge n\)、\(zy^r\ge n\)。F17–F18 沿用现有的 58 段证书和换段审阅，需逐段兑现各筛不等式及带平方整除的同归一化误差。FR-9018 按 \(r=2\) 冻结为显式挑战，仅要求 \(D_*\)。可先按 \(r=3\) 实算。区间内的 \(G_2\) 需要相应 \(r=2\) 正余量。[1+4 原稿及审查](../../../../checkpoint/2026-11-26-one-plus-four/proof.md) · [作者权重形式化](https://github.com/Visio-Vanitas/buchstab-switching/blob/a5c1fa9cee34de526915481f93cadeb1ea16014b/lean/AllEvenOnePlusFour/AllEvenOnePlusFour/Weights.lean)

**F21–F22。** FR-9019 对齐 BJS 定理 3 的无权计数。BJS §10 在从定理 3 推出推论 4 时另扣余项 1 和素数平方。FR-9020 将不同素因子的余项用 \(r<v\) 唯一归类，切开 \(r^3\le n\) 和 \(r^3>n\)。若 \(r\mid n\)，则素性迫使 \(p=r\)，坏模数计数至多为 \(\omega(n)\)。在好模数上用 FR-9021 计算多项式 \(v(n-rv)\) 的局部根数，包括 \(r\equiv0\bmod\ell\) 与 \(n\equiv0\bmod\ell\)。对实际筛计数，还保留 \(v=\ell\) 或 \(n-rv=\ell\) 的有限例外。平方项沿用已有 FR-8006、FR-8007。定理 3 在 \(n>T\) 的端点严格开，应用于 \(I_{654}\) 时也保持这一点。[BJS 定理 3 和 §10](https://arxiv.org/html/2207.09452v6#S10) · [平方损失](https://www.movan.tech/goldbach/?lemma=L-goldbach-finite-chen-square-numeric-loss)

**F23。** 对同一个 \(n\) 在实际无权计数中排除不同因子半素数耗尽净计数的可能。FR-9020 保留 \(p=n-rv\) 为素数。BJS 文献下界本身数值较小，直接要求半素数数目小于该数值需要额外论证。可先比较 \(n^{1/3}<r<v\le n/r\) 的贡献与同权重的实际总下界。这是 RFC1 中原 \(D_h-J_h\) 挑战的相同奇偶性输入。若调整计数权重，还需另得该权重的下界。[RFC1 的挑战与权重](../../../../RFC1-小偶数上的Goldbach.md)

**F24。** FR-7001–7003、FR-7015–7016 仍负责双对数网格和已证范围交接。\(I_{75}\) 按 \(C,C+128,C+32768\) 切，\(I_{654}\) 保留 \(T\) 的严格分界，最后一带排除 \(X(50)\)。充分大偶数的定理必须给出不超过 \(2\lceil X(50)/2\rceil\) 的显式起点才能与主目标拼接。Lean 证明验收后再将相应范围计入 \(G_r\)。[RFC1 的覆盖表](../../../../RFC1-小偶数上的Goldbach.md)

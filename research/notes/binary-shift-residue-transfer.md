# Counting binary shifts in the class 3 modulo 4

Let $R_k(N)$ contain the odd integers in $(0,N)$ representable as one prime plus exactly $k$ positive powers of two. If 4 divides $N$, adding 2 maps every member of $R_k(N)$ congruent to 1 modulo 4 into $R_{k+1}(N)$ congruent to 3 modulo 4. The largest possible source is $N-3$, so the map loses no endpoint. Thus the sum of the two support cardinalities in class 3 for $k$ and $k+1$ is at least $|R_k(N)|$. The two supports can overlap.

取 $k=2$，若存在固定的 $δ>0$，使每个充分大且 $N≡4$（模 8）的窗口中，双二幂支撑占全体奇数的比例至少为 $1/2+δ$，则取 $c=2δ$，沿用同一阈值，即可推出研究题 `7b5d3d7e54266ded358496b0` 所需的模 4 计数界。单射和有限基数不等式均无条件成立。上述一致的正密度余量仍待证明。

The module `Conjectures.Goldbach.BinaryShiftResidueTransfer` depends only on Mathlib. Its `_aux` namespace exposes `shift_card` and `support_le_residue_sum`. The theorem named after the module transfers any supplied density bound. To use it, add `import Conjectures.Goldbach.BinaryShiftResidueTransfer`. Build it from `lean/` with `lake build Conjectures.Goldbach.BinaryShiftResidueTransfer`. From the repository root, run `python3 tools/check_goldbach_tool.py Conjectures.Goldbach.BinaryShiftResidueTransfer`. Desk use requires inclusion in its verified module index.

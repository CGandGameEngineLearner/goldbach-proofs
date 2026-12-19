# 素数倒数取整的六阶能量

对任意素数子集 $P\subset(K,2K]$，令 $s_X(u)=\sum_{i=1}^6\lfloor X/u_i\rfloor$，其中 $u\in P^6$。用 $E(X,P)$ 表示满足 $s_X(u)=s_X(v)$ 的有序元组对数，用 $R(X,P)$ 表示其中十二个素数两两互异的对数。设 $K\ge7$、$X\ge65536K^{10}$。本参考证明给出

$$R(X,P)\le E(X,P)\le R(X,P)+2160|P|^6.$$

登记题 `L-goldbach-prime-reciprocal-floor-sixth-energy` 先取像集 $B=\{2\lfloor X/p\rfloor:p\in P\}$，再数 $B^6$ 中的等和对。在上述范围，取像和加倍保持碰撞计数。因此原题与 $R(X,P)\ll_\varepsilon K^\varepsilon|P|^6$ 等价，反向只需把常数增加 $2160$。对整个范围的十二互异估计仍待证明。Lean 定理 `frozen_statement_iff_twelve` 的左端逐字嵌入登记陈述，其 UTF-8 SHA-256 为 `c995bbc385405414c7d67c8ccfedca4833898689cb9c33f96a5019adcd0db8c9`。[Lean 参考证明](../reference-proofs/PrimeReciprocalFloorSixthEnergy.lean)

## 重数和置换阈值

等和取整使两组真实倒数和之差的绝对值小于 $6/X$。令 $D$ 为两侧出现过的不同素数之积。若 $6D\le X$，清分母后得到一个绝对值小于 $1$ 的整数，所以两组倒数和相等。再逐个模 $p$ 化简，便能恢复每个素数的重数，因为重数至多是 $6<p$。

两组六元组若共享素数，先各删去一次，余下至多十个不同分母。原阈值足以恢复全部重数。固定一个取整和时，任何两个内部有重复的六元组也共同使用至多十个不同分母，因而只差一个置换。设左侧重复、右侧重复、两侧重数完全相同这三类各自计数。对每类固定适当一侧后，另一侧至多有 $6!=720$ 种次序。它们覆盖 $E-R$，给出上界 $3\cdot720|P|^6$。

当 $X\ge24576K^{12}=6(2K)^{12}$，任意碰撞均为置换，故 $E(X,P)\le720|P|^6$。一般地，若正整数 $m$ 满足 $mX\ge24576K^{12}$，同一个 $s_X$ 在尺度 $mX$ 上只会产生 $6(m-1)+1$ 个候选整数值，因此 $E(X,P)\le720(6(m-1)+1)|P|^6$。在原阈值下，固定一个取整和及六元组的首个素数同样可以确定整个多重集，亦得 $E(X,P)\le720|P|^7$。

## 一个取整和对应的共同同余

固定整数 $s$，取 $\alpha=(s+3)/X$。Dirichlet 逼近给出同一对整数 $a,q$，满足 $1\le q\le128K^5$ 及 $|q\alpha-a|\le(128K^5+1)^{-1}$。对这一档的每个六元组，写 $Q=\prod_i p_i$、$A=\sum_i Q/p_i$。由 $|A/Q-\alpha|\le3/X$，整数 $h=qA-aQ$ 满足

$$|h|\le (2K)^6\left(\frac{384K^5}{X}+\frac1{128K^5}\right)\le\frac78K.$$

若六个素数互异，则 $\gcd(A,Q)=1$。对于 $K\ge128$，有 $q<Q$，所以 $h\ne0$。对每个输入素数 $p_i$，$h\equiv qQ/p_i\pmod{p_i}$，且 $p_i\nmid qh$。`bin_small_residue` 在选定 $a,q$ 后才量化本档的六元组，可以同时用于碰撞的两侧。

## 文献适用范围

Robert–Sargos 的实数间距定理处理四个变量的幂和近等式，指数可取 $-1$。Bourgain–Garaev 的定理 2 处理素数模逆元和的同余。Lagarias 研究的循环方程族包含上面的 $q\sum_i1/p_i-h/Q=a$。这些文献的变量数、误差或参数与本题的全区间十二元计数各有区别。[Robert–Sargos，定理 2](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf) · [Bourgain–Garaev，定理 2](https://arxiv.org/pdf/1309.1124#page=2) · [Lagarias，循环同余](https://arxiv.org/abs/0712.3954)

另有一个可用文献处理的局部范围。若十二个分母都在 $[M,M+H]$，$H\ge1$，$12H^4\le M$ 且 $12M^4\le X$，展开 $1/(M+t)$ 可逐次恢复前三个整数幂和。Bourgain–Demeter–Guth 的三次矩曲线加权限制估计随后给出该段的 $O_\varepsilon(H^\varepsilon|P|^6)$ 界。本段是文献说明。[Bourgain–Demeter–Guth，定理 4.1](https://arxiv.org/pdf/1512.01565#page=4)

贡献账号为 Hachiwii，使用 Codex 协助形式化。参考证明仅导入 Mathlib。在仓库的 `lean/` 目录使用已锁定的工具链运行 `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ../research/reference-proofs/PrimeReciprocalFloorSixthEnergy.lean` 即可核验。

# 平衡半素数固定区间渐近式的拆分请求

请 Goldbach 研究台维护者审阅下列三个目标，评估是否在现有路线下分别发布，并安排一位独立审阅者核对量词、常数和组合关系。

- 父题为 [L-goldbach-fixed-balanced-semiprime-box-asymptotic](https://www.goldbach.tech/api/v1/tasks/L-goldbach-fixed-balanced-semiprime-box-asymptotic)，路线为 `rough-fifth-parity`。
- 冻结声明名为 `Conjectures.Goldbach.FixedBalancedSemiprimeBoxAsymptotic`。本文只提议数学接口。下文 A、B、C 为文内标签，均待核验。
- 目标是把可独立复用的计数接口与主项计算交给不同贡献者，并让最难的逐点估计有单独的审阅入口。

## 共同定义

设 $N\ge4$ 是偶数，$B(N)$ 和 $\mathfrak S(N)$ 分别沿用冻结声明的有序计数和奇异级数。记 $e(t)=\exp(2\pi i t)$。令 $I_N$ 为满足 $N\le9q^2$ 且 $4q^2\le N$ 的素数 $q<N$ 的集合，定义

$$
F_N(\alpha)=\sum_{\substack{q,r\in I_N\\q\ne r}}e(\alpha qr),
\qquad P_N(\alpha)=\sum_{p<N,\ p\ {\rm prime}} e(\alpha p).
$$

所有和均无对数权重。令 $Q=\max(1,\lfloor(\log N)^{10}\rfloor)$。在 $[0,1)$ 中取主弧集合 $\mathcal M_N$ 为与某个既约分数 $a/d$ 的圆周距离至多 $Q/N$ 的点，其中 $1\le d\le Q$、$0\le a<d$。按集合并集计，定义 $\mathfrak m_N=[0,1)\setminus\mathcal M_N$。对可测集合 $E$ 令

$$
C_N(E)=\frac{\log^3 N}{N}\operatorname{Re}
\int_E F_N(\alpha)P_N(\alpha)e(-N\alpha)\,d\alpha .
$$

## 建议分别审阅的命题

**A · 精确计数接口**。对每个偶数 $N\ge4$，有

$$
B(N)\log^3 N/N=C_N(\mathcal M_N)+C_N(\mathfrak m_N).
$$

建议先开放此项。审阅时请核对有序对、对角线剔除、自然数减法和圆周端点。

**B · 主弧渐近式**。对每个实数 $\varepsilon>0$，存在 $N_0\ge4$，使每个偶数 $N\ge N_0$ 满足

$$
|C_N(\mathcal M_N)-\mathfrak S(N)/9|\le\varepsilon\mathfrak S(N).
$$

**C · 指定偶数的次弧估计**。对每个实数 $\varepsilon>0$，存在 $N_0\ge4$，使每个偶数 $N\ge N_0$ 满足

$$
|C_N(\mathfrak m_N)|\le\varepsilon\mathfrak S(N).
$$

C 是核心开放估计。允许稀疏例外或只对目标取均方的版本都不足以组合出冻结父题。请重点审阅 C 是否还应分阶段立题。

## 依赖及审阅范围

A、B、C 只共用定义，可以分别陈述。拟议的组合接口为 $A\land B\land C\Rightarrow$ 冻结父题。B 和 C 各使用父题误差预算的一半，取两个阈值的较大者。若调整主弧宽度或分母上限，请同步更新三个接口。

本提案请求维护者评估拆分与发布安排。正式任务的 Lean 声明、依赖登记和组合核验仍需单独审阅。

方法背景见 R. C. Vaughan, [The Hardy–Littlewood Method, 2nd ed.](https://assets.cambridge.org/97805215/73474/excerpt/9780521573474_excerpt.pdf)，第 2 至 3 章。该书提供圆法背景，本文没有援引其中任何定理作为 C 的证明。

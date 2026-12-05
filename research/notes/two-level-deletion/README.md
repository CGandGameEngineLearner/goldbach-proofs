# Two modular hyperbolas: a finite cutoff question

**Parent:** [no-three-in-line density gain](https://www.goldbach.tech/problems/no-three-in-line/?lemma=L-no-three-in-line-density-gain). This note identifies a restricted search family that can exceed the target at a small prime and has a known asymptotic obstruction.

## Board and baseline

For prime $p\ge 5$, put $P_a=\{(x,y)\in[1,p-1]^2\cap\mathbb Z^2:xy\equiv a\bmod p\}$ for each residue $a\in\{1,\ldots,p-1\}$. For distinct residues $a,b$, let $\alpha_p(a,b)$ be the largest subset of $P_a\cup P_b$ with no three points on an ordinary integer straight line, and let $A(p)=\max_{a\ne b}\alpha_p(a,b)$. The side length is $p-1$. Each level has $p-1$ points and the two levels are disjoint.

The two-level pencil was studied previously in [Incidence geometry of the modular conic pencil](https://github.com/OssaBellator/no-three-in-line-research/blob/main/docs/22-incidence-conic-pencil.md). The research manuscript [Density barriers for modular conics in square windows, v5](https://rstation.ai/problems/no_three_in_line/papers/1/v5), sections *Two nonsingular levels of a nondegenerate quadratic form* and *A uniform logarithmic error rate*, gives
$$A(p)\le p+O\!\left(p/(\log p)^{1/4}\right).$$
Indeed $Q(x,y)=xy$ has invertible quadratic part for odd $p$. Adding a row and a column with coordinate zero completes the $p$-square and adds no candidates. A whole single level is admissible: a finite-field line has at most two intersections with $xy=a$, and any ordinary collinear triple here would reduce to a modular one. Thus $p-1\le A(p)$. The cited asymptotic estimate excludes a fixed positive gain over $3(p-1)/2$ at unbounded primes. It does not set a numerical search cutoff. The classical [Hall–Jackson–Sudbery–Wild construction](https://doi.org/10.1016/0097-3165(75)90043-6) uses a different window.

## Proposed research question

What is the **largest exceptional prime** $p$ for which $2A(p)>3(p-1)$? A first independently checkable target is a concrete integer $P$ and a proof that $2A(p)\le3(p-1)$ for every prime $p>P$, uniformly over the unordered level pair. Existence of some cutoff follows from the cited estimate. The contribution sought is an explicit bound and ultimately the last exceptional prime. A certified cutoff lets a construction search eliminate an entire family above a known size.

One approach is to track numerical constants in the manuscript's short-quartet variance and boundary-strip estimates until the combined error is at most $(p-3)/2$. For the finite range, rational line covers give independently checkable upper bounds, and point lists give lower bounds. A failed search for a large point set leaves that prime undecided; an inconclusive line cover can be strengthened by branching on the inclusion of individual points. A sharper cutoff or an exact finite result in this family does not settle the unrestricted density-gain problem.

## Exact checkpoint at $p=41$

Across **all 780 unordered pairs**, $A(41)=64$. Only $\{6,23\}$ and $\{18,35\}$ attain 64. Every other pair has capacity **at most 60**, exactly the $3(p-1)/2$ threshold. In particular 41 is exceptional. This is a maximum over this family; the unrestricted $40\times40$ board has additional candidates.

The lower witness consists of 64 distinct points on levels 6 and 23. Its 41,664 triple determinants are all nonzero. Reflection $(x,y)\mapsto(x,41-y)$ gives the second witness and identifies the 780 pairs in 400 orbits (20 fixed pairs).

For an upper certificate, give each listed line $\ell$ a nonnegative rational weight $w_\ell$ and check that the weights incident to each candidate point sum to at most one. If $d$ candidate points are deleted and $k_\ell$ were initially on $\ell$, then
$$d\ \ge\ \sum_\ell w_\ell(k_\ell-2).$$
Every feasible deletion set must remove at least $k_\ell-2$ points on that line. Summing the constraints counts each deleted point with total weight at most one. Subtract the ceiling of this lower bound from 80 to obtain an integer upper bound on the retained set. The verifier reconstructs every line from two candidate points and audits the weights using integers. No solver output or floating-point tolerance is trusted.

Run **python verify.py** from this directory. The [certificate](p41-certificate.json) contains the lower witness and 400 line covers. [verify.py](verify.py) only uses the Python standard library. [generate.py](generate.py) uses NumPy and SciPy to search for the witnesses; verification does not require either package.

## 中文摘要

在边长为 $p-1$ 的方格内，仅从两条不同的非零模双曲线取点。已有双层上界排除了这族构造在无界素数上持续超过 $3(p-1)/2$。建议研究一个可供实际搜索使用的界限：**最后一个能严格超过该门槛的素数是哪个？** 首先给出可核对的统一数值截止点，再用点集和删点下界证书判定有限范围。

对 $p=41$ 已核验全部 780 对水平值。只有 $\{6,23\}$ 和它的反射 $\{18,35\}$ 能留下 64 个点，其余 778 对最多留下 60 个。这个有限结果给出最后例外素数的下界 41。本文作为待评审的路线笔记，不新增悬赏任务。

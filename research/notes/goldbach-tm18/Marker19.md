# 用移动零位替换 Goldbach19 的整段擦写

题目为 L-goldbach-tm-goldbach18-behavior-challenge。本变体仍有 **19 态**。取自 Teruhashisama 与 Gemini-neon 的 [Goldbach19](https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19)，保留控制器及入口，改写试除。同目录 Marker19.lean 在 Lean 4.36.0 与工作台 mathlib 环境通过。marker19_full 的命题与冻结题面仅有态数 18 换为 19 的区别，覆盖任意 p、q，结论不附加数论假设。marker19_checked 与 marker19_full 均只依赖 propext、Classical.choice、Quot.sound。复用了工作台 TmGoldbach19Boot50、TmGoldbach19TwoStepExit 和 TmGoldbach19PrimePairStep 的证明，修改了试除与转移表。下文对翻转次数和渐近阶的比较是纸笔推导，附 Python 有限复核。

~~~text
A 1LK 1LA    B 0RM 1LB    C --- 1RD    D 0RO 0LE
E 1LS 0LN    F 1RM 1LF    G 0RH 1RG    H 1RI 1RH
I 0LA 0LL    J 1LQ 1RC    K 1RP 1RJ    L 0LF 1LL
M 0LB 0RG    N 1LB 1LN    O 0RE 0RJ    P 0RR 1RP
Q 0RD 0LK    R 0LJ 1LE    S 1LI 0LQ
~~~

A 是空带初态，O 为入口，C 读零停机。坐标均为相对于原输入的绝对坐标。每条指令读写一次，只将改变位值的写入计为一次翻转。下列局部推导允许左右哨兵之外有任意内容。

## 试除寄存器

输入为 [0,n] 全一，两侧为零。O1、J1 在首格留下一个零，C 读第 2 格。n=1 到此停机，正好是题面边界。其余输入 C1 后在 3 处进入 D。

在 D 处的试除参数是 d，2≤d≤n，头位置 d+1。原块缺 k，0≤k≤d−2。初始 d=2，k=0。

1. 若 d<n，则 D1、E1 清掉 d+1 与 d。N 左扫到 k，N0 填回 k，B 左扫到 −1。B0 到 0，M1 擦除 0，G 右扫到 d，G0 到 d+1，H0 恢复 d+1 进入 I。此时头在 d+2，孔为 0 和 d。共 2d+5 步，5 次翻转。
2. 在 I 处，头为 y≥d+2，孔为 d 和 r，其中 r=(y−d−2) mod d。若 y≤n，I1 清除 y，L 左扫至 d，L0 越过 d 到 F，F 左扫至 r，F0 填回 r，M 在 r+1。若 r<d−1，M1 擦去 r+1。若 r=d−1，M0 保留 d 的零，B 从 d−1 左扫到 −1，B0、M1 将 0 擦去。两种情况下 G 从新孔的右邻扫到 d，G0 后 H 扫到 y，H0 恢复 y，I 在 y+1。新孔恰为 (r+1) mod d。每轮恰好 4 次翻转。
3. 当 y=n+1 时，I0、A 到达 d，A0 填 d，K 在 d−1 判断是否为零。此时 r=(n−1) mod d。故 K0 当且仅当 d 整除 n。K0 补回 d−1，P 在 d，受测块全复原。若不整除，K1、J1、C1 进入下一轮 D，k 为 r。
4. 若 D 读零则 d=n。此时 k=0，因为 n=2 时取了初值，其余情况在试 d=n−1 时 r=0。D0 去下一块 O，留下当前块首位的一个孔。故输入为素数时能顺次测试第二块，合数时在最小素因子位置交给 P。

## 与原机的直接比较

旧表的初始化在 D1、E1 后，N 和 B 分段清空，G 恢复中间区间，最后仍到达相同的 I 构型。余数更新时旧表先填 d，F 擦过中间区间，G 再恢复、清掉 d。逐段距离与翻转数为

|阶段|两机步数|旧表翻转|新表翻转|
|---|---:|---:|---:|
|初始化|2d+5|2d+1|5|
|r<d−1|2(y−r)+1|2(d−r)+2|4|
|r=d−1|2y+5|2d+4|4|

因此所有轮末构型和步数保持不变。试除一个素数 n 的余数更新次数为 (n−2)(n−3)/2（n≥3）。旧表逐轮翻转总和为 Θ(n³)，因为仅取 n/4≤d≤n/3 和第一周期的前半便有 Ω(n²) 次、每次 Ω(n) 的翻转。新表这一总和为 Θ(n²)。两表的运行步数依然是 Θ(n³)。

## 余下的控制

P 向右到本段末尾后的零 t。若右邻为一，P0、R1、E0、S1 填 t、擦 t−1，Q 在 t−2。若右邻为零，P0、R0、J0 填 t，Q 在 t−1。若 Q 位于 j 且 j 与 j−1 都为一，Q1、K1、J0 三步回到 j−1 上的 Q，整带保持不变。若 j 为一而 j−1 为零，且 j+1 为一，Q1、K0、P0、R1、E0、S1 六步后在 j−2 处进入 Q，整带不变。左合的最后一次跨越取 j=0，右合依次跨越 j=p+2 和 j=1。最后 Q0、D0 跨两格零返回 O。对预置数对，左合在 0 返回，右合在 1 返回。两者均给 C(p−1,q+1)。

双素时设 e=p+q+2。O 在 e+2 读零，除 0 和 p+2 外仍为原数对。O0、E0、S0 后在 e+2 与 e+3 添一，I0、A、A0、K0 补 p+2、p+1。此后 P 扫到 e+1。利用上段操作填 e+1、擦 e，最后在 1 返回 O，得到 C(p+q,2)。空带从 A 出发，经 50 步到 −2 上的 O，整带相对支撑为 {0,1,2,4,5,6}。

运行 python -B marker19.py 可验证 4104 组局部步数、翻转及整带等式，并从原始输入逐步验证启动和 1≤p≤28、2≤q≤28 的 756 个数对。

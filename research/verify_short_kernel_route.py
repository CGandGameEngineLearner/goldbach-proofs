"""红队 B · 互异五幂短位移一阶矩的常数核算。

目标缺口 ``L-goldbach-red-team-b-linnik-five-short-first-moment`` 要求

    ∃ c > 0, ∃ N₀, ∀ n ≥ N₀ (even n):
        c·n·L^5 ≤ ∑ d ∈ D.filter (d < n), R (n - d),
    L := ⌊log₂ n / 20⌋,
    D := ((Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j),
    R m := ∑ p ∈ range (m+1), w p · w (m - p),  w p := if p.Prime then log p else 0.

仓库内 ``Conjectures.Cuts.Taskd7633dd858178f9bdbc49612`` 已给出五幂元组的定量计数。
设 ``m := ℓ N = ⌊log₂ (N / (16 log² N))⌋``，则

    (1/2)·N·m^5 ≤ primeCount N 5 = ∑ t : Fin 5 → Fin m, R (N - powSum t),
    powSum t := ∑ i, 2 ^ (t i + 1).

本脚本给出从这条定量计数到目标陈述的**精确有理数**换算，并把换算所需的两条
引理写成显式的不等式。全程只使用整数与有理数运算；唯一涉及对数的地方是
阶梯函数 ℓ N 的取值，已用相邻整数夹逼核对。

换算的精确内容
--------------

记 ``T_L := ∑ t : Fin 5 → Fin L, R (N - powSum t)``（短核质量），并把有序五元组
按坐标是否互异拆成两块：

    T_L = 120 · S + S_rep,
    S := ∑ d ∈ D, R (N - d)              （目标左端，每个五元子集只计一次）
    S_rep := 坐标有重复的有序五元组所贡献的质量。

于是

    (L1) 短核集中性： T_L ≥ (1/2)·N·L^5；
    (L2) 重复指数控制： S_rep ≤ (1/4)·N·L^5；

相减给出 120·S ≥ (1/4)·N·L^5，即

    S ≥ (1/480)·N·L^5.

因此显式常数 **c = 1/1000** 在 (L1)(L2) 之下可行，且是安全的整数分数。

(L2) 的规模门槛：坐标有重复的有序五元组恰有 ``L^5 − L(L−1)(L−2)(L−3)(L−4)`` 个，
若已知无条件上界筛给出的 ``R m ≤ C·m``（C 为绝对常数），则
``S_rep ≤ (L^5 − L(L−1)(L−2)(L−3)(L−4))·C·N``，与 (1/4)·N·L^5 相比要求
``L ≥ 40C + O(1)``。该门槛只影响 N₀，不影响常数 c。

不预先固定 (L2) 的系数 1/4 而直接用筛界，可得更紧的常数

    c(L) = ((1/2)·L^5 − C·rep(L)) / (120·L^5)，   rep(L) := L^5 − L(L−1)(L−2)(L−3)(L−4)，

它在 L → ∞ 时趋于上确界 ``1/240``；任何有限 L 都达不到 ``1/240``，因此
``1/241`` 以上的常数不可达。脚本第 (4) 节给出每个 (C, 目标 c) 所需的最小窗口与 N₀ 门槛。

第 (5) 节论证：仓库内现成的逐点上界只有 ``R m ≤ m·(log m)^2``（由
``goldbachR n − primeWeight n ≤ 4·√N·(log N)^2`` 与 ``Λ k ≤ log k`` 得到），
该界代入后 (L1) 的预算缺口为 ``192·rep(L)/L^3 ~ 1920·L``，单调发散，
任何有限窗口都无法闭合。故 (L2) 所需的唯一外部输入是一条**无条件线性界**
``R m ≤ C·m``（素数对个数的 Brun–Titchmarsh 型上界），仓库内尚无此引理。

用法: python3 research/verify_short_kernel_route.py
"""

from __future__ import annotations

import math
from fractions import Fraction

# 目标陈述中显式常数 c 的取值：1/1000。
C_TARGET = Fraction(1, 1000)

# (L1) 的系数：primeCount N 5 ≥ (1/2)·N·ℓ^5。
L1_FACTOR = Fraction(1, 2)

# (L2) 的系数：S_rep ≤ (1/4)·N·L^5。
L2_FACTOR = Fraction(1, 4)

# 每个互异五元子集对应的有序五元组数：5! = 120。
ORDERINGS_PER_SUBSET = 120


def nat_log2_floor(n: int) -> int:
    """``Nat.log 2 n``：最大 k 使 2^k ≤ n。"""
    if n < 1:
        return 0
    return n.bit_length() - 1


def ell(n: int) -> int:
    """仓库内 ``Goldbach.Linnik.ell``：⌊log₂ (N / (16 log² N))⌋₊。

    以 ``log₂ N`` 减去固定修正项计算，避免大整数转浮点溢出；结果用相邻整数
    的夹逼条件复核，保证与 Lean 端取整一致。
    """
    if n < 3:
        return 0
    lb = n.bit_length()
    # log₂ N = (lb − 1) + log₂(N / 2^(lb−1))，后者落在 [0,1)
    log2_n = (lb - 1) + math.log2(n >> (lb - 1))
    log_n = log2_n * math.log(2.0)
    raw = log2_n - 4.0 - 2.0 * math.log2(log_n)
    k = int(math.floor(raw))
    while k > 0 and not _ell_le(n, k - 1):
        k -= 1
    while not _ell_le(n, k):
        k += 1
    return k


def _ell_le(n: int, k: int) -> bool:
    """是否 2^k ≤ N / (16 log² N)。"""
    lb = n.bit_length()
    log2_n = (lb - 1) + math.log2(n >> (lb - 1))
    log_n = log2_n * math.log(2.0)
    # 2^k · 16 · log² N ≤ N  ⟺  k + 4 + 2·log₂(log N) ≤ log₂ N
    return k + 4.0 + 2.0 * math.log2(log_n) <= log2_n


def distinct_tuples(l: int) -> int:
    """``Fin 5 → Fin l`` 中两两不同坐标的有序五元组个数。"""
    if l < 5:
        return 0
    return l * (l - 1) * (l - 2) * (l - 3) * (l - 4)


def tuple_counts(l: int) -> dict[str, int]:
    return {
        "ordered": l ** 5,
        "distinct": distinct_tuples(l),
        "repeated": l ** 5 - distinct_tuples(l),
        "subsets": math.comb(l, 5),
    }


def derived_constant() -> Fraction:
    """由 (L1)(L2) 推出的可行常数：c ≤ (L1_FACTOR − L2_FACTOR) / 120。"""
    return (L1_FACTOR - L2_FACTOR) / ORDERINGS_PER_SUBSET


def l2_threshold(sieve_constant: int) -> int:
    """(L2) 所需的规模门槛：L ≥ 40·C（另加 O(1) 的二阶修正）。

    由 S_rep ≤ (L^5 − L(L−1)(L−2)(L−3)(L−4))·C·N 与 S_rep ≤ (1/4)·N·L^5 比较，
    精确条件为

        C·(L^5 − L(L−1)(L−2)(L−3)(L−4)) ≤ L^5 / 4,

    即 (1 − Π_{k=1..4}(1 − k/L)) ≤ 1/(4C)。本函数返回满足该不等式的最小 L。
    """
    l = 5
    while l < 100000:
        prod = Fraction(1)
        for k in range(1, 5):
            prod *= Fraction(l - k, l)
        if Fraction(1) - prod <= Fraction(1, 4 * sieve_constant):
            return l
        l += 1
    return l


def admissible_constant(l: int, sieve_constant: int) -> Fraction:
    """给定筛常数 C 后，窗口尺寸 l 上可取的最大显式常数。

    不预先固定 (L2) 的系数，而是直接用逐点上界 R m ≤ C·m 估算重复指数部分：

        S_rep ≤ (L^5 − L(L−1)(L−2)(L−3)(L−4))·C·N，

    与 (L1) 的 T_L ≥ (1/2)·N·L^5 相减得

        120·S ≥ N·((1/2)·L^5 − C·rep(L))，
        S ≥ c(L)·N·L^5，
        c(L) = ((1/2)·L^5 − C·rep(L)) / (120·L^5)。

    L → ∞ 时 rep(L)/L^5 → 0，故 c(L) → (1/2)/120 = 1/240；
    1/240 是该路线下常数的上确界，任何有限 L 都达不到它。
    """
    deficit = sieve_constant * tuple_counts(l)["repeated"]
    return (L1_FACTOR * l ** 5 - deficit) / (ORDERINGS_PER_SUBSET * l ** 5)


def constant_at(l: int, sieve_constant: int) -> Fraction:
    """窗口尺寸 l、筛常数 C 下可取的显式常数 c(L)。"""
    rep = tuple_counts(l)["repeated"]
    return (L1_FACTOR * l ** 5 - sieve_constant * rep) / (ORDERINGS_PER_SUBSET * l ** 5)


def minimal_window_for(sieve_constant: int, target: Fraction, limit: int = 200000) -> int:
    """使 c(L) ≥ target 的最小窗口尺寸 L。

    c(L) 随 L 单调递增，故此处取的是达到给定常数所需的最小门槛。
    """
    l = 5
    while l < limit:
        if constant_at(l, sieve_constant) >= target:
            return l
        l += 1
    return l


def minimal_n_for_window(l: int) -> int:
    """满足 ⌊log₂ N⌋/20 ≥ l 的最小 N，即 N ≥ 2^(20l)。"""
    return 2 ** (20 * l)


def decimal_digits_of_pow2(k: int) -> int:
    """2^k 的十进制位数：⌊k·log₁₀ 2⌋ + 1。

    直接构造 2^k 再转字符串会触发 Python 3.11+ 的整数位数上限，故用对数公式。
    """
    if k <= 0:
        return 1
    return int(math.floor(k * math.log10(2.0))) + 1


def coarse_bound_deficit(l: int) -> Fraction:
    """只用粗界 R m ≤ m·(log m)^2 时，(L1) 的预算被重复指数部分吃掉的比例。

    以 log N ≈ 20·log(2)·L 代入，得

        deficit(l) = 192·rep(l) / l^3，

    其中 192 = (20·log 2)^2。该值随 l 单调发散，故任何有限窗口都无法闭合。
    """
    rep = tuple_counts(l)["repeated"]
    return Fraction(192) * rep // (l ** 3) if l ** 3 else Fraction(0)


def window_uniformity_ratio(l: int, ell: int, c: Fraction) -> Fraction:
    """固定窗口相对平均窗口所需的质量比。

    长窗口质量下界为 (1/2)·N·ell^5；把它均摊到 ell/L 个长度为 L 的窗口上，
    平均窗口质量约为 (1/2)·N·L·ell^4。目标只要求固定窗口 [1,L] 上达到 c·N·L^5，
    故所需的比值为

        rho = c·N·L^5 / ((1/2)·N·L·ell^4) = 2c·(L/ell)^4。

    该值极小，说明 (L1) 的真正困难不在常数，而在于「固定窗口」与「存在某个窗口」
    之间的定位，这正是题面 brief 所指反射矩技术的作用点。
    """
    if ell <= 0:
        return Fraction(0)
    return Fraction(2) * c * (Fraction(l, ell) ** 4)


def report(n: int) -> None:
    m = ell(n)
    l = nat_log2_floor(n) // 20
    print(f"N = 2^{nat_log2_floor(n)} × （二进制长度 {n.bit_length()}）")
    print(f"  ℓ N = {m}          L = ⌊log₂N⌋/20 = {l}")
    if l:
        print(f"  ℓ N / L = {m / l:.6f}   （ℓ N ≈ log₂N − 4 − 2log₂log N，故略小于 20L）")
    if l >= 5:
        tc = tuple_counts(l)
        print(f"  [1,L] 有序五元组        = {tc['ordered']}")
        print(f"  其中坐标互异            = {tc['distinct']}  (占比 {Fraction(tc['distinct'], tc['ordered'])})")
        print(f"  坐标有重复              = {tc['repeated']}  (占比 {Fraction(tc['repeated'], tc['ordered'])})")
        print(f"  五元子集数 |D| = C(L,5) = {tc['subsets']}")
        print(f"  每个五元子集对应的有序元组数 = {tc['distinct'] // tc['subsets']}")
    print()


def main() -> None:
    print("=== 短核一阶矩：常数核算 ===\n")
    print("(1) 由 (L1)(L2) 推出的可行常数")
    c = derived_constant()
    print(f"  c ≤ (L1_FACTOR − L2_FACTOR) / 120 = {c} = {float(c):.9f}")
    print(f"  显式常数 c = 1/1000 相对其裕度 = {float(c / C_TARGET):.4f} 倍 → 可行")
    assert C_TARGET <= c, "1/1000 超过可行常数"
    print()

    print("(2) 规模扫描：ℓ N 与 L 的关系")
    for n in (2 ** 300, 2 ** 600, 2 ** 1200, 2 ** 2400, 10 ** 400):
        report(n)

    print("(3) (L2) 的规模门槛（依赖无条件上界筛常数 C）")
    for sieve_c in (4, 8, 16, 32):
        print(f"  C = {sieve_c:>2}  →  需 L ≥ {l2_threshold(sieve_c)}"
              f"  → 需 log₂N ≥ {20 * l2_threshold(sieve_c)}")

    print("(4) 给定筛常数 C 时的最优显式常数（不预先固定 (L2) 的系数 1/4）")
    print("    c(L) = ((1/2)·L^5 − C·rep(L)) / (120·L^5)，rep(L) = L^5 − L(L−1)(L−2)(L−3)(L−4)")
    print()
    print("      C      目标 c        最小窗口 L        需 log₂N ≥        N0 十进制位数")
    for sieve_c in (1, 2, 4, 8, 16, 32):
        for target in (Fraction(1, 1000), Fraction(1, 480), Fraction(1, 300), Fraction(1, 241)):
            l_need = minimal_window_for(sieve_c, target)
            digits = decimal_digits_of_pow2(20 * l_need)
            print(f"     {sieve_c:>2}   {str(target):>10}   {l_need:>14}   {20 * l_need:>12}"
                  f"   {digits:>14}")
        print()
    print("    渐近上确界 1/240 = {} （L → ∞ 时 rep(L)/L^5 → 0），任何有限 L 都达不到，".format(
        float(Fraction(1, 240))))
    print("    故 1/241 以上的常数不可达；目标陈述只需某个 c > 0，上表每行给出一组可核验的 (c, N₀)。")
    print()

    print("(5) 为什么必须是无条件线性界 R m ≤ C·m")
    print("    仓库内现成的无条件逐点上界只有")
    print("        goldbachR n − primeWeight n ≤ 4·√N·(log N)^2，  goldbachR n = ∑ Λ k · Λ (n−k)，")
    print("    由 Λ k ≤ log k 得 R m ≤ m·(log m)^2。该界不是线性的，代入后 (L1) 的预算缺口为")
    print()
    print("        deficit(L) = 192·rep(L)/L^3    （log N ≈ 20·log(2)·L，故 (log N)^2 ≈ 192·L^2）")
    print()
    print("      L        deficit(L)        相对预算 1/2      可行")
    for l in (30, 60, 120, 240, 480, 960):
        d = coarse_bound_deficit(l)
        print(f"     {l:>4}   {str(d):>20}   {'≤ 1/2' if d <= Fraction(1, 2) else '> 1/2':>12}"
              f"   {'是' if d <= Fraction(1, 2) else '否'}")
    print()
    print("    rep(L) ~ 10·L^4，故 deficit(L) ~ 1920·L 单调发散：任何有限窗口都无法闭合。")
    print("    结论：(L2) 所需的唯一外部输入是一条无条件线性界 R m ≤ C·m（素数对个数的")
    print("    Brun–Titchmarsh 型上界），仓库内尚无此引理。")
    print()

    print("(6) (L1) 的精确刻画：固定窗口相对平均窗口所需的质量比 rho")
    print("    长窗口质量下界 (1/2)·N·ell^5，均摊到 ell/L 个长度 L 的窗口，")
    print("    平均窗口质量 ≈ (1/2)·N·L·ell^4；目标只要固定窗口 [1,L] 上 c·N·L^5，")
    print("    故需 rho = 2c·(L/ell)^4。")
    print()
    print("      L      ell N      ell/L        c=1/1000 所需 rho     c=1/480 所需 rho")
    for n_exp in (600, 1200, 2400, 4800, 9600):
        n = 2 ** n_exp
        m = ell(n)
        l = nat_log2_floor(n) // 20
        if l < 5 or m <= 0:
            continue
        print(f"     {l:>4}   {m:>8}   {m / l:>8.4f}   {str(window_uniformity_ratio(l, m, Fraction(1, 1000))):>22}"
              f"   {str(window_uniformity_ratio(l, m, Fraction(1, 480))):>22}")
    print()
    print("    rho 量级在 10^-6 上下：这说明 (L1) 的困难不是常数精细化，而是")
    print("    「固定窗口 [1,L]」与「存在某个长度 L 的窗口」之间的定位；")
    print("    题面 brief 所指的反射矩技术正是用于建立窗口间的质量均匀性。")
    print()

    print("(7) 计数恒等式的精确核对")
    for l in (5, 6, 15, 16, 20, 21, 100):
        tc = tuple_counts(l)
        assert tc["distinct"] == ORDERINGS_PER_SUBSET * tc["subsets"], l
        assert tc["ordered"] == tc["distinct"] + tc["repeated"], l
    print("  通过：有序互异五元组数 = 120 · C(L,5)，且两类计数之和 = L^5。")


if __name__ == "__main__":
    main()

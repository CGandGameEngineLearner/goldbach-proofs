import Mathlib

/-!
模块 `Conjectures.Goldbach.RedTeamBMod3Kernel`。

互异五幂短位移一阶矩的 mod-3 局部密度引擎与二进制唯一性。

内容分七层：

1. 算术核心：`2^j` 模 3 只依赖 j 的奇偶；六个二项式闭式；
   三个余类的闭式；六条因子化恒等式（偶数窗与奇数窗各三条）。
2. 组合计数：`[1,L]` 的奇偶分解；分层双射——恰含 m 个奇元素的五元子集数
   等于 `C(o,m) * C(e,5-m)`，其中 o 与 e 分别为奇元素与偶元素的候选个数。
3. 桥接层：五元子集的 2 的幂和模 3 只由其中奇元素的个数决定；三个余类的
   计数等式；每个余类的下界 `4 * 类 ≥ C(L,5)`（阈值 `L ≥ 15`）。
4. 分割与主结论：三个 mod-3 纤维两两不交且构成 `[1,L]` 五元子集的一个划分；
   主定理给出每个余类的下界。
5. 二进制唯一性：互异指数的子集和两两不同，故目标陈述中位移像集的基数
   等于五元子集数。
6. 升格恒等式：七条精确有理数等式，把保守的 `1/4` 换成 `10/39`，
   并说明 `5/16` 是余类 0 密度的上确界而非可达下界。
7. 升格下界：`39 * 类 ≥ 10 * C(L,5)`、`32 * 类 ≥ 11 * C(L,5)`，
   以及余类 0 的严格上界 `16 * 类 < 5 * C(L,5)`。

主结论的解析含义：互异五幂组的 mod-3 局部密度最差不低于 `10/39`，
比保守的四分之一更精确；这是奇异级数在素数 3 处取值的必要输入。

本模块只依赖 Mathlib，不依赖任何社区模块，也不依赖任何关于零点分布的假设。
-/

namespace Conjectures.Goldbach.RedTeamBMod3Kernel_aux

open Finset
open scoped Classical

noncomputable section


/-! ======== layer B.lean ======== -/

/-! ## 0. ℕ 截断减法搬到 ℚ -/

/-- ℕ 截断减法在 ℚ 上的对应（要求 b ≤ a）。 -/
private lemma qSub (a b : ℕ) (h : b ≤ a) : ((a - b : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) :=
  Nat.cast_sub h

/-! ## 1. mod-3 幂余数 -/

private theorem two_pow_mod3_step (j : ℕ) :
    (2 : ℕ) ^ (j + 2) % 3 = (2 : ℕ) ^ j % 3 := by
  have h : (2 : ℕ) ^ (j + 2) = 3 * (2 : ℕ) ^ j + (2 : ℕ) ^ j := by
    rw [pow_succ, pow_succ]
    ring
  have heq : 3 * (2 : ℕ) ^ j + (2 : ℕ) ^ j = (2 : ℕ) ^ j + (2 : ℕ) ^ j * 3 := by ring
  rw [h, heq, Nat.add_mul_mod_self_right]

private theorem two_pow_mod3_even : ∀ k : ℕ, (2 : ℕ) ^ (2 * k) % 3 = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · norm_num
    · rw [show 2 * (k + 1) = 2 * k + 2 by omega, two_pow_mod3_step,
        ih k (by omega)]

private theorem two_pow_mod3_odd : ∀ k : ℕ, (2 : ℕ) ^ (2 * k + 1) % 3 = 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · norm_num
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, two_pow_mod3_step,
        ih k (by omega)]

/-- `2^j mod 3` 只依赖 j 的奇偶：偶数指数取 1，奇数指数取 2。 -/
theorem two_pow_mod3 (j : ℕ) : (2 : ℕ) ^ j % 3 = if Odd j then 2 else 1 := by
  rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hne : ¬ Odd (2 * r) := by rintro ⟨m, hm⟩; omega
    rw [show j = 2 * r by omega]
    have hone : (if Odd (2 * r) then 2 else 1) = 1 := by simp [hne]
    rw [hone]
    exact two_pow_mod3_even r
  · have hpos : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [show j = 2 * k + 1 by omega]
    have hone : (if Odd (2 * k + 1) then 2 else 1) = 2 := by simp [hpos]
    rw [hone]
    exact two_pow_mod3_odd k

/-! ## 2. 二项式闭式（ℚ 上） -/

private lemma choose2_mul2 (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  have h := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at h
  exact h

private lemma choose3_mul6 (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  have h2 := Nat.choose_succ_right_eq n 2
  have h1 := Nat.choose_succ_right_eq n 1
  have h2' : n.choose 3 * 3 = n.choose 2 * (n - 2) := h2
  have h1' : n.choose 2 * 2 = n * (n - 1) := by rw [Nat.choose_one_right] at h1; exact h1
  calc n.choose 3 * 6 = (n.choose 3 * 3) * 2 := by ring
    _ = (n.choose 2 * (n - 2)) * 2 := by rw [h2']
    _ = (n.choose 2 * 2) * (n - 2) := by ring
    _ = (n * (n - 1)) * (n - 2) := by rw [h1']
    _ = n * (n - 1) * (n - 2) := by ring

private lemma choose4_mul24 (n : ℕ) :
    n.choose 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h3 := Nat.choose_succ_right_eq n 3
  have h3' : n.choose 4 * 4 = n.choose 3 * (n - 3) := h3
  have h3six : n.choose 3 * 6 = n * (n - 1) * (n - 2) := choose3_mul6 n
  calc n.choose 4 * 24 = (n.choose 4 * 4) * 6 := by ring
    _ = (n.choose 3 * (n - 3)) * 6 := by rw [h3']
    _ = (n.choose 3 * 6) * (n - 3) := by ring
    _ = (n * (n - 1) * (n - 2)) * (n - 3) := by rw [h3six]
    _ = n * (n - 1) * (n - 2) * (n - 3) := by ring

private lemma choose5_mul120 (n : ℕ) :
    n.choose 5 * 120 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  have h4 := Nat.choose_succ_right_eq n 4
  have h4' : n.choose 5 * 5 = n.choose 4 * (n - 4) := h4
  have h4x24 : n.choose 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := choose4_mul24 n
  calc n.choose 5 * 120 = (n.choose 5 * 5) * 24 := by ring
    _ = (n.choose 4 * (n - 4)) * 24 := by rw [h4']
    _ = (n.choose 4 * 24) * (n - 4) := by ring
    _ = (n * (n - 1) * (n - 2) * (n - 3)) * (n - 4) := by rw [h4x24]
    _ = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by ring

/-- C(n,0) = 1。 -/
theorem q_choose0 (n : ℕ) : ((n.choose 0 : ℕ) : ℚ) = 1 := by
  simp [Nat.choose_zero_right]

/-- C(n,1) = n。 -/
theorem q_choose1 (n : ℕ) : ((n.choose 1 : ℕ) : ℚ) = ((n : ℕ) : ℚ) := by
  simp [Nat.choose_one_right]

private lemma q_choose2_raw (n : ℕ) :
    ((n.choose 2 * 2 : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by
  rw [choose2_mul2]

private lemma q_choose3_raw (n : ℕ) :
    ((n.choose 3 * 6 : ℕ) : ℚ) = ((n * (n - 1) * (n - 2) : ℕ) : ℚ) := by
  rw [choose3_mul6]

private lemma q_choose4_raw (n : ℕ) :
    ((n.choose 4 * 24 : ℕ) : ℚ) = ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℚ) := by
  rw [choose4_mul24]

private lemma q_choose5_raw (n : ℕ) :
    ((n.choose 5 * 120 : ℕ) : ℚ) =
      ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : ℕ) : ℚ) := by
  rw [choose5_mul120]

/-- C(n,2) = n(n−1)/2（ℕ 截断减法，对全体 n 成立）。 -/
theorem q_choose2 (n : ℕ) :
    ((n.choose 2 : ℕ) : ℚ) = ((n : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) / 2 := by
  have h := q_choose2_raw n
  rw [Nat.cast_mul] at h
  norm_num at h
  field_simp
  exact h

/-- C(n,3) = n(n−1)(n−2)/6。 -/
theorem q_choose3 (n : ℕ) :
    ((n.choose 3 : ℕ) : ℚ) =
      ((n : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) * ((n - 2 : ℕ) : ℚ) / 6 := by
  have h := q_choose3_raw n
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h
  norm_num at h
  field_simp
  exact h

/-- C(n,4) = n(n−1)(n−2)(n−3)/24。 -/
theorem q_choose4 (n : ℕ) :
    ((n.choose 4 : ℕ) : ℚ) =
      ((n : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) * ((n - 2 : ℕ) : ℚ) * ((n - 3 : ℕ) : ℚ) / 24 := by
  have h := q_choose4_raw n
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h
  norm_num at h
  field_simp
  exact h

/-- C(n,5) = n(n−1)(n−2)(n−3)(n−4)/120。 -/
theorem q_choose5 (n : ℕ) :
    ((n.choose 5 : ℕ) : ℚ) =
      ((n : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) * ((n - 2 : ℕ) : ℚ) * ((n - 3 : ℕ) : ℚ) *
        ((n - 4 : ℕ) : ℚ) / 120 := by
  have h := q_choose5_raw n
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h
  norm_num at h
  field_simp
  exact h

/-! ## 3. 三个余类的定义 -/

/-- 余类 A：五元子集中奇元素个数 m ∈ {1,4}（此时 5 + m ≡ 0 mod 3）。 -/
def classA (o e : ℕ) : ℚ :=
  ((o.choose 1 : ℕ) : ℚ) * ((e.choose 4 : ℕ) : ℚ) + ((o.choose 4 : ℕ) : ℚ) * ((e.choose 1 : ℕ) : ℚ)

/-- 余类 B：m ∈ {2,5}（5 + m ≡ 1 mod 3）。 -/
def classB (o e : ℕ) : ℚ :=
  ((o.choose 2 : ℕ) : ℚ) * ((e.choose 3 : ℕ) : ℚ) + ((o.choose 5 : ℕ) : ℚ) * ((e.choose 0 : ℕ) : ℚ)

/-- 余类 C：m ∈ {0,3}（5 + m ≡ 2 mod 3）。 -/
def classC (o e : ℕ) : ℚ :=
  ((o.choose 0 : ℕ) : ℚ) * ((e.choose 5 : ℕ) : ℚ) + ((o.choose 3 : ℕ) : ℚ) * ((e.choose 2 : ℕ) : ℚ)

/-! ## 4. 偶 L = 2h 的闭式（此时 o = e = h） -/

theorem classA_even (h : ℕ) (h3 : 3 ≤ h) :
    classA h h =
      ((h : ℚ) * (h : ℚ) * ((h : ℚ) - 1) * ((h : ℚ) - 2) * ((h : ℚ) - 3)) / 12 := by
  unfold classA
  simp only [q_choose1, q_choose4]
  have e1 : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := qSub h 1 (by omega)
  have e2 : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := qSub h 2 (by omega)
  have e3 : ((h - 3 : ℕ) : ℚ) = (h : ℚ) - 3 := qSub h 3 (by omega)
  rw [e1, e2, e3]
  field_simp
  ring

theorem classB_even (h : ℕ) (h5 : 5 ≤ h) :
    classB h h =
      ((h : ℚ) * ((h : ℚ) - 1) * ((h : ℚ) - 2) *
        (11 * (h : ℚ) * (h : ℚ) - 17 * (h : ℚ) + 12)) / 120 := by
  unfold classB
  simp only [q_choose2, q_choose3, q_choose5, q_choose0]
  have e1 : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := qSub h 1 (by omega)
  have e2 : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := qSub h 2 (by omega)
  have e3 : ((h - 3 : ℕ) : ℚ) = (h : ℚ) - 3 := qSub h 3 (by omega)
  have e4 : ((h - 4 : ℕ) : ℚ) = (h : ℚ) - 4 := qSub h 4 (by omega)
  rw [e1, e2, e3, e4]
  field_simp
  ring

theorem classC_even (h : ℕ) (_h5 : 5 ≤ h) : classC h h = classB h h := by
  unfold classC classB
  simp only [q_choose0, q_choose5, q_choose3, q_choose2]
  ring

/-! ## 5. 奇 L = 2h+1 的闭式（此时 o = h+1, e = h） -/

theorem classA_odd (h : ℕ) (h3 : 3 ≤ h) :
    classA (h + 1) h =
      ((h : ℚ) * ((h : ℚ) - 1) * ((h : ℚ) - 2) * ((h : ℚ) + 1) * (2 * (h : ℚ) - 3)) / 24 := by
  unfold classA
  simp only [q_choose1, q_choose4]
  have e0 : ((h + 1 : ℕ) : ℚ) = (h : ℚ) + 1 := by push_cast; ring
  have e1 : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := qSub h 1 (by omega)
  have e2 : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := qSub h 2 (by omega)
  have e3 : ((h - 3 : ℕ) : ℚ) = (h : ℚ) - 3 := qSub h 3 (by omega)
  have g1 : ((h + 1 - 1 : ℕ) : ℚ) = (h : ℚ) := by
    rw [show h + 1 - 1 = h by omega]
  have g2 : ((h + 1 - 2 : ℕ) : ℚ) = (h : ℚ) - 1 := by
    rw [show h + 1 - 2 = h - 1 by omega, Nat.cast_sub (by omega : 1 ≤ h)]
    norm_num
  have g3 : ((h + 1 - 3 : ℕ) : ℚ) = (h : ℚ) - 2 := by
    rw [show h + 1 - 3 = h - 2 by omega, Nat.cast_sub (by omega : 2 ≤ h)]
    norm_num
  rw [e0, e1, e2, e3, g1, g2, g3]
  field_simp
  ring

theorem classB_odd (h : ℕ) (h5 : 5 ≤ h) :
    classB (h + 1) h =
      ((h : ℚ) * ((h : ℚ) + 1) * ((h : ℚ) - 1) * ((h : ℚ) - 2) * (11 * (h : ℚ) - 3)) / 120 := by
  unfold classB
  simp only [q_choose2, q_choose3, q_choose5, q_choose0]
  have e0 : ((h + 1 : ℕ) : ℚ) = (h : ℚ) + 1 := by push_cast; ring
  have e1 : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := qSub h 1 (by omega)
  have e2 : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := qSub h 2 (by omega)
  have g1 : ((h + 1 - 1 : ℕ) : ℚ) = (h : ℚ) := by
    rw [show h + 1 - 1 = h by omega]
  have g2 : ((h + 1 - 2 : ℕ) : ℚ) = (h : ℚ) - 1 := by
    rw [show h + 1 - 2 = h - 1 by omega, Nat.cast_sub (by omega : 1 ≤ h)]
    norm_num
  have g3 : ((h + 1 - 3 : ℕ) : ℚ) = (h : ℚ) - 2 := by
    rw [show h + 1 - 3 = h - 2 by omega, Nat.cast_sub (by omega : 2 ≤ h)]
    norm_num
  have g4 : ((h + 1 - 4 : ℕ) : ℚ) = (h : ℚ) - 3 := by
    rw [show h + 1 - 4 = h - 3 by omega, Nat.cast_sub (by omega : 3 ≤ h)]
    norm_num
  rw [e0, e1, e2, g1, g2, g3, g4]
  field_simp
  ring

theorem classC_odd (h : ℕ) (h5 : 5 ≤ h) :
    classC (h + 1) h =
      ((h : ℚ) * ((h : ℚ) - 1) *
        (11 * (h : ℚ) * (h : ℚ) * (h : ℚ) - 9 * (h : ℚ) * (h : ℚ) + 16 * (h : ℚ) - 24)) / 120 := by
  unfold classC
  simp only [q_choose0, q_choose5, q_choose3, q_choose2]
  have e0 : ((h + 1 : ℕ) : ℚ) = (h : ℚ) + 1 := by push_cast; ring
  have e1 : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := qSub h 1 (by omega)
  have e2 : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := qSub h 2 (by omega)
  have e3 : ((h - 3 : ℕ) : ℚ) = (h : ℚ) - 3 := qSub h 3 (by omega)
  have e4 : ((h - 4 : ℕ) : ℚ) = (h : ℚ) - 4 := qSub h 4 (by omega)
  have g1 : ((h + 1 - 1 : ℕ) : ℚ) = (h : ℚ) := by
    rw [show h + 1 - 1 = h by omega]
  have g2 : ((h + 1 - 2 : ℕ) : ℚ) = (h : ℚ) - 1 := by
    rw [show h + 1 - 2 = h - 1 by omega, Nat.cast_sub (by omega : 1 ≤ h)]
    norm_num
  rw [e0, e1, e2, e3, e4, g1, g2]
  field_simp
  ring

/-! ## 6. 六条因子化恒等式 -/

section Ident

variable (h : ℕ)

/-- `↑(2h) = 2·↑h`。 -/
private lemma cast_two_h : ((2 * h : ℕ) : ℚ) = 2 * (h : ℚ) := by
  rw [Nat.cast_mul]
  norm_num

/-- `↑(2h+1) = 2·↑h + 1`。 -/
private lemma cast_two_h_succ : ((2 * h + 1 : ℕ) : ℚ) = 2 * (h : ℚ) + 1 := by
  have hh : ((2 * h + 1 : ℕ) : ℚ) = ((2 * h : ℕ) : ℚ) + ((1 : ℕ) : ℚ) := by
    exact Nat.cast_add (2 * h) 1
  have h2h : ((2 * h : ℕ) : ℚ) = 2 * (h : ℚ) := cast_two_h (h := h)
  have h1 : ((1 : ℕ) : ℚ) = 1 := by norm_num
  rw [h2h, h1] at hh
  exact hh

/-- `↑(2h−1) = 2·↑h − 1`（h ≥ 1）。 -/
private lemma cast_two_h_sub1 (h1 : 1 ≤ h) : ((2 * h - 1 : ℕ) : ℚ) = 2 * (h : ℚ) - 1 := by
  have hh : ((2 * h - 1 : ℕ) : ℚ) = ((2 * h : ℕ) : ℚ) - ((1 : ℕ) : ℚ) := by
    exact Nat.cast_sub (show 1 ≤ 2 * h by omega)
  have h2h : ((2 * h : ℕ) : ℚ) = 2 * (h : ℚ) := cast_two_h (h := h)
  have h1 : ((1 : ℕ) : ℚ) = 1 := by norm_num
  rw [h2h, h1] at hh
  exact hh

/-- `↑(2h−2) = 2·↑h − 2`（h ≥ 1）。 -/
private lemma cast_two_h_sub2 (h1 : 1 ≤ h) : ((2 * h - 2 : ℕ) : ℚ) = 2 * (h : ℚ) - 2 := by
  have hh : ((2 * h - 2 : ℕ) : ℚ) = ((2 * h : ℕ) : ℚ) - ((2 : ℕ) : ℚ) := by
    exact Nat.cast_sub (show 2 ≤ 2 * h by omega)
  have h2h : ((2 * h : ℕ) : ℚ) = 2 * (h : ℚ) := cast_two_h (h := h)
  have h2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
  rw [h2h, h2] at hh
  exact hh

/-- `↑(2h−3) = 2·↑h − 3`（h ≥ 2）。 -/
private lemma cast_two_h_sub3 (h2 : 2 ≤ h) : ((2 * h - 3 : ℕ) : ℚ) = 2 * (h : ℚ) - 3 := by
  have hh : ((2 * h - 3 : ℕ) : ℚ) = ((2 * h : ℕ) : ℚ) - ((3 : ℕ) : ℚ) := by
    exact Nat.cast_sub (show 3 ≤ 2 * h by omega)
  have h2h : ((2 * h : ℕ) : ℚ) = 2 * (h : ℚ) := cast_two_h (h := h)
  have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
  rw [h2h, h3] at hh
  exact hh

/-- `↑(2h−4) = 2·↑h − 4`（h ≥ 2）。 -/
private lemma cast_two_h_sub4 (h2 : 2 ≤ h) : ((2 * h - 4 : ℕ) : ℚ) = 2 * (h : ℚ) - 4 := by
  have hh : ((2 * h - 4 : ℕ) : ℚ) = ((2 * h : ℕ) : ℚ) - ((4 : ℕ) : ℚ) := by
    exact Nat.cast_sub (show 4 ≤ 2 * h by omega)
  have h2h : ((2 * h : ℕ) : ℚ) = 2 * (h : ℚ) := cast_two_h (h := h)
  have h4 : ((4 : ℕ) : ℚ) = 4 := by norm_num
  rw [h2h, h4] at hh
  exact hh

/-- `↑(2h+1−1) = 2·↑h`（h ≥ 1）。 -/
private lemma cast_two_h_succ_sub1 (h1 : 1 ≤ h) :
    ((2 * h + 1 - 1 : ℕ) : ℚ) = 2 * (h : ℚ) := by
  have hnat : 2 * h + 1 - 1 = 2 * h := by omega
  have h2h : ((2 * h : ℕ) : ℚ) = 2 * (h : ℚ) := cast_two_h (h := h)
  rw [hnat, h2h]

/-- `↑(2h+1−2) = 2·↑h − 1`（h ≥ 1）。 -/
private lemma cast_two_h_succ_sub2 (h1 : 1 ≤ h) :
    ((2 * h + 1 - 2 : ℕ) : ℚ) = 2 * (h : ℚ) - 1 := by
  have hnat : 2 * h + 1 - 2 = 2 * h - 1 := by omega
  have hsub := cast_two_h_sub1 (h := h) h1
  rw [hnat, hsub]

/-- `↑(2h+1−3) = 2·↑h − 2`（h ≥ 1）。 -/
private lemma cast_two_h_succ_sub3 (h1 : 1 ≤ h) :
    ((2 * h + 1 - 3 : ℕ) : ℚ) = 2 * (h : ℚ) - 2 := by
  have hnat : 2 * h + 1 - 3 = 2 * h - 2 := by omega
  have hsub := cast_two_h_sub2 (h := h) h1
  rw [hnat, hsub]

/-- `↑(2h+1−4) = 2·↑h − 3`（h ≥ 2）。 -/
private lemma cast_two_h_succ_sub4 (h2 : 2 ≤ h) :
    ((2 * h + 1 - 4 : ℕ) : ℚ) = 2 * (h : ℚ) - 3 := by
  have hnat : 2 * h + 1 - 4 = 2 * h - 3 := by omega
  have hsub := cast_two_h_sub3 (h := h) h2
  rw [hnat, hsub]

end Ident

/-- 偶 L = 2h：4·A − C(2h,5) = h(h−1)(h−2)(h²−7h−3)/15。 -/
theorem classA_even_id (h : ℕ) (h8 : 8 ≤ h) :
    (4 : ℚ) * classA h h - ((2 * h).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) * ((h : ℚ) - 2) *
        ((h : ℚ) * (h : ℚ) - 7 * (h : ℚ) - 3)) / 15 := by
  have hA := classA_even h (by omega : 3 ≤ h)
  have hC := q_choose5 (2 * h)
  rw [hA, hC]
  have f0 := cast_two_h (h := h)
  have f1 := cast_two_h_sub1 (h := h) (by omega)
  have f2 := cast_two_h_sub2 (h := h) (by omega)
  have f3 := cast_two_h_sub3 (h := h) (by omega)
  have f4 := cast_two_h_sub4 (h := h) (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring

/-- 偶 L = 2h：4·B − C(2h,5) = h(h−1)(h−2)(3h²−h+6)/30。 -/
theorem classB_even_id (h : ℕ) (h8 : 8 ≤ h) :
    (4 : ℚ) * classB h h - ((2 * h).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) * ((h : ℚ) - 2) *
        (3 * (h : ℚ) * (h : ℚ) - (h : ℚ) + 6)) / 30 := by
  have hB := classB_even h (by omega : 5 ≤ h)
  have hC := q_choose5 (2 * h)
  rw [hB, hC]
  have f0 := cast_two_h (h := h)
  have f1 := cast_two_h_sub1 (h := h) (by omega)
  have f2 := cast_two_h_sub2 (h := h) (by omega)
  have f3 := cast_two_h_sub3 (h := h) (by omega)
  have f4 := cast_two_h_sub4 (h := h) (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring

/-- 奇 L = 2h+1：4·A − C(2h+1,5) = h(h−1)(2h−3)(h²−5h−9)/30。 -/
theorem classA_odd_id (h : ℕ) (h7 : 7 ≤ h) :
    (4 : ℚ) * classA (h + 1) h - ((2 * h + 1).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) * (2 * (h : ℚ) - 3) *
        ((h : ℚ) * (h : ℚ) - 5 * (h : ℚ) - 9)) / 30 := by
  have hA := classA_odd h (by omega : 3 ≤ h)
  have hC := q_choose5 (2 * h + 1)
  rw [hA, hC]
  have g0 := cast_two_h_succ (h := h)
  have g1 := cast_two_h_succ_sub1 (h := h) (by omega)
  have g2 := cast_two_h_succ_sub2 (h := h) (by omega)
  have g3 := cast_two_h_succ_sub3 (h := h) (by omega)
  have g4 := cast_two_h_succ_sub4 (h := h) (by omega)
  rw [g0, g1, g2, g3, g4]
  field_simp
  ring

/-- 奇 L = 2h+1：4·B − C(2h+1,5) = h(h−1)(3h³−2h²−17h+3)/30。 -/
theorem classB_odd_id (h : ℕ) (h7 : 7 ≤ h) :
    (4 : ℚ) * classB (h + 1) h - ((2 * h + 1).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) *
        (3 * (h : ℚ) * (h : ℚ) * (h : ℚ) - 2 * (h : ℚ) * (h : ℚ) - 17 * (h : ℚ) + 3)) / 30 := by
  have hB := classB_odd h (by omega : 5 ≤ h)
  have hC := q_choose5 (2 * h + 1)
  rw [hB, hC]
  have g0 := cast_two_h_succ (h := h)
  have g1 := cast_two_h_succ_sub1 (h := h) (by omega)
  have g2 := cast_two_h_succ_sub2 (h := h) (by omega)
  have g3 := cast_two_h_succ_sub3 (h := h) (by omega)
  have g4 := cast_two_h_succ_sub4 (h := h) (by omega)
  rw [g0, g1, g2, g3, g4]
  field_simp
  ring

/-- 奇 L = 2h+1：4·C − C(2h+1,5) = h(h−1)(h³+h²+6h−9)/10。 -/
theorem classC_odd_id (h : ℕ) (h7 : 7 ≤ h) :
    (4 : ℚ) * classC (h + 1) h - ((2 * h + 1).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) *
        ((h : ℚ) * (h : ℚ) * (h : ℚ) + (h : ℚ) * (h : ℚ) + 6 * (h : ℚ) - 9)) / 10 := by
  have hC := classC_odd h (by omega : 5 ≤ h)
  have hB := q_choose5 (2 * h + 1)
  rw [hC, hB]
  have g0 := cast_two_h_succ (h := h)
  have g1 := cast_two_h_succ_sub1 (h := h) (by omega)
  have g2 := cast_two_h_succ_sub2 (h := h) (by omega)
  have g3 := cast_two_h_succ_sub3 (h := h) (by omega)
  have g4 := cast_two_h_succ_sub4 (h := h) (by omega)
  rw [g0, g1, g2, g3, g4]
  field_simp
  ring


/-! ======== layer C.lean ======== -/

/-! ## 1. 奇偶分解 -/

/-- [1,L] 中的奇数元素。 -/
def odds (L : ℕ) : Finset ℕ := (Finset.Icc 1 L).filter Odd

/-- [1,L] 中的偶数元素。 -/
def evens (L : ℕ) : Finset ℕ := (Finset.Icc 1 L).filter (fun j => ¬ Odd j)

theorem mem_odds {L j : ℕ} : j ∈ odds L ↔ (1 ≤ j ∧ j ≤ L) ∧ Odd j := by
  simp only [odds, Finset.mem_filter, Finset.mem_Icc]

theorem mem_evens {L j : ℕ} : j ∈ evens L ↔ (1 ≤ j ∧ j ≤ L) ∧ ¬ Odd j := by
  simp only [evens, Finset.mem_filter, Finset.mem_Icc]

/-- 奇偶两支覆盖 [1,L]。 -/
theorem odds_union_evens (L : ℕ) : odds L ∪ evens L = Finset.Icc 1 L := by
  apply Finset.ext
  intro j
  constructor
  · intro hj
    rw [Finset.mem_union] at hj
    rcases hj with hj | hj
    · exact Finset.mem_Icc.mpr (mem_odds.mp hj).1
    · exact Finset.mem_Icc.mpr (mem_evens.mp hj).1
  · intro hj
    show j ∈ (Finset.Icc 1 L).filter Odd ∪ (Finset.Icc 1 L).filter (fun j => ¬ Odd j)
    rw [Finset.mem_union]
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨k, hk⟩
    · refine Or.inr ((Finset.mem_filter (s := Finset.Icc 1 L)
        (p := fun j => ¬ Odd j)).mpr ⟨hj, ?_⟩)
      rintro ⟨m, hm⟩
      rw [hr] at hm
      omega
    · exact Or.inl ((Finset.mem_filter (s := Finset.Icc 1 L) (p := Odd)).mpr
        ⟨hj, ⟨k, hk⟩⟩)

/-- 奇偶两支不交。 -/
theorem odds_inter_evens (L : ℕ) : Disjoint (odds L) (evens L) := by
  refine Finset.disjoint_left.2 ?_
  intro x hx1 hx2
  exact absurd (mem_odds.mp hx1).2 (mem_evens.mp hx2).2

/-- `Icc 1 m` 的基数为 m（m = 0 时为空）。 -/
theorem card_Icc_1 (m : ℕ) : (Finset.Icc 1 m : Finset ℕ).card = m := by
  classical
  have hb : ((Finset.Icc 1 m : Finset ℕ)).card = ((Finset.range m : Finset ℕ)).card := by
    apply Finset.card_bij' (fun k _ => k - 1) (fun j _ => j + 1)
    · intro k hk
      exact Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Nat.succ_sub_one j
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
  rw [hb, Finset.card_range]

/-- 偶数支的基数：`L/2`。 -/
theorem card_evens (L : ℕ) : (evens L).card = L / 2 := by
  classical
  have hb : ((Finset.Icc 1 (L / 2) : Finset ℕ)).card = (evens L).card := by
    apply Finset.card_bij' (fun k _ => 2 * k) (fun j _ => j / 2)
    · intro k hk
      rw [Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
    · intro j hj
      rw [mem_evens] at hj
      rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨k, hk⟩
      · rw [hr]
        omega
      · exfalso
        exact hj.2 ⟨k, hk⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [mem_evens]
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · omega
        · have hk2 : k * 2 ≤ L :=
            (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hk.2
          omega
      · rintro ⟨m, hm⟩
        omega
    · intro j hj
      rw [mem_evens] at hj
      rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨k, hk⟩
      · have hr1 : 1 ≤ r := by omega
        have hdiv : j / 2 = r := by rw [hr]; omega
        have hrl : r ≤ L / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by omega)
        rw [hdiv, Finset.mem_Icc]
        exact ⟨hr1, hrl⟩
      · exfalso
        exact hj.2 ⟨k, hk⟩
  rw [← hb, card_Icc_1]

/-- 奇数支的基数：`L − L/2`。 -/
theorem card_odds (L : ℕ) : (odds L).card = L - L / 2 := by
  classical
  have h := Finset.card_union_of_disjoint (s := odds L) (t := evens L) (odds_inter_evens L)
  rw [odds_union_evens, card_Icc_1] at h
  rw [card_evens] at h
  omega

/-! ## 2. 分层双射：恰含 m 个奇元素的五元子集 -/

/-- 五元子集按奇元素个数的分层。 -/
def layer (L m : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 L).powersetCard 5).filter (fun J => (J.filter Odd).card = m)

/-- 任意集合按奇偶二分：两支不交且并为原集合。 -/
theorem filter_odd_union (J : Finset ℕ) :
    J.filter Odd ∪ J.filter (fun j => ¬ Odd j) = J := by
  apply Finset.ext
  intro j
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro (⟨hj, _⟩ | ⟨hj, _⟩)
    · exact hj
    · exact hj
  · intro hj
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨k, hk⟩
    · refine Or.inr ⟨hj, ?_⟩
      rintro ⟨m, hm⟩
      rw [hr] at hm
      omega
    · exact Or.inl ⟨hj, ⟨k, hk⟩⟩

theorem filter_odd_inter (J : Finset ℕ) :
    Disjoint (J.filter Odd) (J.filter (fun j => ¬ Odd j)) := by
  refine Finset.disjoint_left.2 ?_
  intro x hx1 hx2
  exact absurd (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2

/-- 两支基数之和等于原集合基数。 -/
theorem filter_odd_card (J : Finset ℕ) :
    (J.filter Odd).card + (J.filter (fun j => ¬ Odd j)).card = J.card := by
  have h := Finset.card_union_of_disjoint (s := J.filter Odd) (t := J.filter (fun j => ¬ Odd j))
    (filter_odd_inter J)
  rw [filter_odd_union] at h
  omega

/-- 子集内的奇元素仍落在 `odds L` 中。 -/
theorem mem_filter_odds {J : Finset ℕ} {L x : ℕ} (hJ : J ⊆ Finset.Icc 1 L)
    (hx : x ∈ J.filter Odd) : x ∈ odds L := by
  obtain ⟨hxJ, hxOdd⟩ := Finset.mem_filter.mp hx
  exact mem_odds.mpr ⟨Finset.mem_Icc.mp (hJ hxJ), hxOdd⟩

/-- 子集内的非奇元素仍落在 `evens L` 中。 -/
theorem mem_filter_evens {J : Finset ℕ} {L x : ℕ} (hJ : J ⊆ Finset.Icc 1 L)
    (hx : x ∈ J.filter (fun j => ¬ Odd j)) : x ∈ evens L := by
  obtain ⟨hxJ, hxNot⟩ := Finset.mem_filter.mp hx
  exact mem_evens.mpr ⟨Finset.mem_Icc.mp (hJ hxJ), hxNot⟩

/-- 分层计数：恰含 m 个奇元素的五元子集数 = C(o,m)·C(e,5−m)。 -/
theorem card_layer (L m : ℕ) (hm : m ≤ 5) :
    (layer L m).card = Nat.choose (odds L).card m * Nat.choose (evens L).card (5 - m) := by
  classical
  have hb : (layer L m).card =
      (((odds L).powersetCard m ×ˢ (evens L).powersetCard (5 - m)) :
        Finset (Finset ℕ × Finset ℕ)).card := by
    apply Finset.card_bij'
      (fun J _ => (J.filter Odd, J.filter (fun j => ¬ Odd j)))
      (fun p _ => p.1 ∪ p.2)
    · intro J hJ
      rw [filter_odd_union]
    · intro p hp
      rw [Finset.mem_product] at hp
      obtain ⟨hA, hB⟩ := hp
      obtain ⟨hAsub, _⟩ := (Finset.mem_powersetCard.mp hA)
      obtain ⟨hBsub, _⟩ := (Finset.mem_powersetCard.mp hB)
      have hAodd : ∀ x ∈ p.1, Odd x := fun x hx => (mem_odds.mp (hAsub (x := x) hx)).2
      have hBeven : ∀ x ∈ p.2, ¬ Odd x := fun x hx => (mem_evens.mp (hBsub (x := x) hx)).2
      apply Prod.ext
      · ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hOr, hOdd⟩
          rcases hOr with hx | hx
          · exact hx
          · exact absurd hOdd (hBeven x hx)
        · rintro hx
          exact ⟨Or.inl hx, hAodd x hx⟩
      · ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hOr, hn⟩
          rcases hOr with hx | hx
          · exact absurd (hAodd x hx) hn
          · exact hx
        · rintro hx
          exact ⟨Or.inr hx, hBeven x hx⟩
    · intro J hJ
      rw [layer, Finset.mem_filter] at hJ
      obtain ⟨hJsub, hJcard⟩ := (Finset.mem_powersetCard.mp hJ.1)
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_powersetCard]
        constructor
        · intro x hx
          exact mem_filter_odds hJsub hx
        · exact hJ.2
      · rw [Finset.mem_powersetCard]
        constructor
        · intro x hx
          exact mem_filter_evens hJsub hx
        · have hcard := filter_odd_card J
          have h5 : J.card = 5 := hJcard
          have hOdd : (J.filter Odd).card = m := hJ.2
          have hmb : m + (J.filter (fun j => ¬ Odd j)).card = 5 := by
            have hc := hcard
            rw [hOdd, h5] at hc
            exact hc
          calc (J.filter (fun j => ¬ Odd j)).card =
              m + (J.filter (fun j => ¬ Odd j)).card - m := (Nat.add_sub_cancel_left m _).symm
            _ = 5 - m := by rw [hmb]
    · intro p hp
      rw [Finset.mem_product] at hp
      obtain ⟨hA, hB⟩ := hp
      obtain ⟨hAsub, hAcard⟩ := (Finset.mem_powersetCard.mp hA)
      obtain ⟨hBsub, hBcard⟩ := (Finset.mem_powersetCard.mp hB)
      have hAodd : ∀ x ∈ p.1, Odd x := fun x hx => (mem_odds.mp (hAsub (x := x) hx)).2
      have hBeven : ∀ x ∈ p.2, ¬ Odd x := fun x hx => (mem_evens.mp (hBsub (x := x) hx)).2
      rw [layer, Finset.mem_filter]
      constructor
      · rw [Finset.mem_powersetCard]
        constructor
        · intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_Icc.mpr (mem_odds.mp (hAsub (x := x) hx)).1
          · exact Finset.mem_Icc.mpr (mem_evens.mp (hBsub (x := x) hx)).1
        · have hdisj : Disjoint p.1 p.2 := by
            refine Finset.disjoint_left.2 ?_
            intro x hx1 hx2
            have ho : Odd x := (mem_odds.mp (hAsub (x := x) hx1)).2
            have hn : ¬ Odd x := (mem_evens.mp (hBsub (x := x) hx2)).2
            exact absurd ho hn
          rw [Finset.card_union_of_disjoint hdisj]
          have hsub : 5 - m + m = 5 := Nat.sub_add_cancel hm
          omega
      · have hfilter : (p.1 ∪ p.2).filter Odd = p.1 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hOr, hOdd⟩
            rcases hOr with hx | hx
            · exact hx
            · exact absurd hOdd (mem_evens.mp (hBsub (x := x) hx)).2
          · rintro hx
            exact ⟨Or.inl hx, hAodd x hx⟩
        rw [hfilter]
        exact hAcard
  rw [hb, Finset.card_product]
  simp only [Finset.card_powersetCard]


/-! ======== layer D.lean ======== -/

/-! ## 1. `2^j` 在 ZMod 3 中的取值 -/

private theorem zmod3_four_eq_one : ((4 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by decide

private theorem zmod3_sq : ((2 : ℕ) : ZMod 3) ^ 2 = ((4 : ℕ) : ZMod 3) := by
  rw [← Nat.cast_pow]
  norm_num

private theorem pow_two_mod_three_even : ∀ k : ℕ,
    ((2 : ℕ) : ZMod 3) ^ (2 * k) = ((1 : ℕ) : ZMod 3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · norm_num
    · rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      rw [pow_add, zmod3_sq, zmod3_four_eq_one]
      rw [ih k (by omega)]
      ring

private theorem pow_two_mod_three_odd : ∀ k : ℕ,
    ((2 : ℕ) : ZMod 3) ^ (2 * k + 1) = ((2 : ℕ) : ZMod 3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · norm_num
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
      rw [pow_add, zmod3_sq, zmod3_four_eq_one]
      rw [ih k (by omega)]
      ring

/-- `2^j mod 3` 只依赖 j 的奇偶：偶数指数取 1，奇数指数取 2。 -/
theorem pow_two_mod_three (j : ℕ) :
    ((2 : ℕ) : ZMod 3) ^ j = if Odd j then ((2 : ℕ) : ZMod 3) else ((1 : ℕ) : ZMod 3) := by
  rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hne : ¬ Odd (2 * r) := by rintro ⟨m, hm⟩; omega
    rw [show j = 2 * r by omega]
    have hone : (if Odd (2 * r) then ((2 : ℕ) : ZMod 3) else ((1 : ℕ) : ZMod 3))
        = ((1 : ℕ) : ZMod 3) := by simp [hne]
    rw [hone]
    exact pow_two_mod_three_even r
  · have hpos : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [show j = 2 * k + 1 by omega]
    have hone : (if Odd (2 * k + 1) then ((2 : ℕ) : ZMod 3) else ((1 : ℕ) : ZMod 3))
        = ((2 : ℕ) : ZMod 3) := by simp [hpos]
    rw [hone]
    exact pow_two_mod_three_odd k

/-! ## 2. 子集和 mod 3 由奇元素个数决定 -/

/-- 任意有限集 J 的 2 的幂和 mod 3 等于 `|J| + |J∩奇|` mod 3。 -/
theorem sum_two_pow_mod3 (J : Finset ℕ) :
    (∑ j ∈ J, (2 : ℕ) ^ j) % 3 = (J.card + (J.filter Odd).card) % 3 := by
  classical
  have hodd (j : ℕ) (hj : j ∈ J.filter Odd) :
      ((2 : ℕ) : ZMod 3) ^ j = ((2 : ℕ) : ZMod 3) := by
    rw [pow_two_mod_three]
    have hone : (if Odd j then ((2 : ℕ) : ZMod 3) else ((1 : ℕ) : ZMod 3))
        = ((2 : ℕ) : ZMod 3) := by simp [(Finset.mem_filter.mp hj).2]
    rw [hone]
  have heven (j : ℕ) (hj : j ∈ J.filter (fun j => ¬ Odd j)) :
      ((2 : ℕ) : ZMod 3) ^ j = ((1 : ℕ) : ZMod 3) := by
    rw [pow_two_mod_three]
    have hone : (if Odd j then ((2 : ℕ) : ZMod 3) else ((1 : ℕ) : ZMod 3))
        = ((1 : ℕ) : ZMod 3) := by simp [(Finset.mem_filter.mp hj).2]
    rw [hone]
  have hsplit : (∑ j ∈ J, ((2 : ℕ) : ZMod 3) ^ j)
      = (∑ j ∈ J.filter Odd, ((2 : ℕ) : ZMod 3) ^ j)
        + (∑ j ∈ J.filter (fun j => ¬ Odd j), ((2 : ℕ) : ZMod 3) ^ j) := by
    calc (∑ j ∈ J, ((2 : ℕ) : ZMod 3) ^ j)
        = ∑ j ∈ J.filter Odd ∪ J.filter (fun j => ¬ Odd j), ((2 : ℕ) : ZMod 3) ^ j := by
          rw [filter_odd_union J]
        _ = (∑ j ∈ J.filter Odd, ((2 : ℕ) : ZMod 3) ^ j)
            + (∑ j ∈ J.filter (fun j => ¬ Odd j), ((2 : ℕ) : ZMod 3) ^ j) :=
          Finset.sum_union (filter_odd_inter J)
  have hz : (∑ j ∈ J, ((2 : ℕ) : ZMod 3) ^ j)
      = ((J.card + (J.filter Odd).card : ℕ) : ZMod 3) := by
    rw [hsplit]
    calc (∑ j ∈ J.filter Odd, ((2 : ℕ) : ZMod 3) ^ j)
          + (∑ j ∈ J.filter (fun j => ¬ Odd j), ((2 : ℕ) : ZMod 3) ^ j)
        = ((2 : ℕ) : ZMod 3) * ((J.filter Odd).card : ℕ)
          + ((1 : ℕ) : ZMod 3) * ((J.filter (fun j => ¬ Odd j)).card : ℕ) := by
            rw [Finset.sum_congr rfl (fun j hj => hodd j hj)]
            rw [Finset.sum_congr rfl (fun j hj => heven j hj)]
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            ring
        _ = ((J.card + (J.filter Odd).card : ℕ) : ZMod 3) := by
            rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
            have hcard := filter_odd_card J
            congr 1
            omega
  have hcast : ((∑ j ∈ J, (2 : ℕ) ^ j : ℕ) : ZMod 3) = ∑ j ∈ J, ((2 : ℕ) : ZMod 3) ^ j := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow]
  have hmod : (∑ j ∈ J, (2 : ℕ) ^ j) ≡ (J.card + (J.filter Odd).card) [MOD 3] := by
    have hz' : (((∑ j ∈ J, (2 : ℕ) ^ j : ℕ) : ZMod 3))
        = (((J.card + (J.filter Odd).card : ℕ) : ZMod 3)) := by
      rw [hcast]
      exact hz
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz'
  exact hmod

/-- 五元子集情形：`d ≡ 5 + m (mod 3)`，m 为奇元素个数。 -/
theorem sum_two_pow_mod3_five (J : Finset ℕ) (hJ : J.card = 5) :
    (∑ j ∈ J, (2 : ℕ) ^ j) % 3 = (5 + (J.filter Odd).card) % 3 := by
  rw [sum_two_pow_mod3, hJ]

/-! ## 3. 三个余类的计数等式 -/

/-- 余类 A（m ∈ {1,4}）的计数。 -/
theorem classA_count (L : ℕ) :
    ((layer L 1).card : ℚ) + ((layer L 4).card : ℚ)
      = classA (odds L).card (evens L).card := by
  rw [card_layer L 1 (by omega), card_layer L 4 (by omega)]
  simp [classA, Nat.cast_mul]

/-- 余类 B（m ∈ {2,5}）的计数。 -/
theorem classB_count (L : ℕ) :
    ((layer L 2).card : ℚ) + ((layer L 5).card : ℚ)
      = classB (odds L).card (evens L).card := by
  rw [card_layer L 2 (by omega), card_layer L 5 (by omega)]
  simp [classB, Nat.cast_mul]

/-- 余类 C（m ∈ {0,3}）的计数。 -/
theorem classC_count (L : ℕ) :
    ((layer L 0).card : ℚ) + ((layer L 3).card : ℚ)
      = classC (odds L).card (evens L).card := by
  rw [card_layer L 0 (by omega), card_layer L 3 (by omega)]
  simp [classC, Nat.cast_mul]

/-! ## 4. 主结论：每个余类至少 C(L,5)/4（阈值 L ≥ 15） -/

/-- 余类 A 的下界：`4·A ≥ C(L,5)`。 -/
theorem classA_ge_quarter (L : ℕ) (hL : 15 ≤ L) :
    (4 : ℚ) * classA (odds L).card (evens L).card ≥ ((L.choose 5 : ℕ) : ℚ) := by
  classical
  rcases Nat.even_or_odd L with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hL2 : L = 2 * r := by omega
    have h8 : 8 ≤ r := by omega
    have h8q : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h8
    rw [hL2]
    have ho : (odds (2 * r)).card = r := by rw [card_odds]; omega
    have he : (evens (2 * r)).card = r := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (4 : ℚ) * classA r r - ((2 * r).choose 5 : ℚ) ≥ 0 := by
      rw [classA_even_id r h8]
      have h0 : (0 : ℚ) ≤ (r : ℚ) := by nlinarith [h8q]
      have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by nlinarith [h8q]
      have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by nlinarith [h8q]
      have hq : (0 : ℚ) ≤ (r : ℚ) * (r : ℚ) - 7 * (r : ℚ) - 3 := by nlinarith [h8q]
      have hA : (0 : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) :=
        mul_nonneg (mul_nonneg h0 h1) h2
      exact div_nonneg (mul_nonneg hA hq) (by norm_num)
    linarith
  · have hL2 : L = 2 * k + 1 := by omega
    have h7 : 7 ≤ k := by omega
    have h7q : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h7
    rw [hL2]
    have ho : (odds (2 * k + 1)).card = k + 1 := by rw [card_odds]; omega
    have he : (evens (2 * k + 1)).card = k := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (4 : ℚ) * classA (k + 1) k - ((2 * k + 1).choose 5 : ℚ) ≥ 0 := by
      rw [classA_odd_id k h7]
      have h0 : (0 : ℚ) ≤ (k : ℚ) := by nlinarith [h7q]
      have h1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by nlinarith [h7q]
      have h3 : (0 : ℚ) ≤ 2 * (k : ℚ) - 3 := by nlinarith [h7q]
      have hq : (0 : ℚ) ≤ (k : ℚ) * (k : ℚ) - 5 * (k : ℚ) - 9 := by nlinarith [h7q]
      have hA : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 3) :=
        mul_nonneg (mul_nonneg h0 h1) h3
      exact div_nonneg (mul_nonneg hA hq) (by norm_num)
    linarith

/-- 余类 B 的下界：`4·B ≥ C(L,5)`。 -/
theorem classB_ge_quarter (L : ℕ) (hL : 15 ≤ L) :
    (4 : ℚ) * classB (odds L).card (evens L).card ≥ ((L.choose 5 : ℕ) : ℚ) := by
  classical
  rcases Nat.even_or_odd L with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hL2 : L = 2 * r := by omega
    have h8 : 8 ≤ r := by omega
    have h8q : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h8
    rw [hL2]
    have ho : (odds (2 * r)).card = r := by rw [card_odds]; omega
    have he : (evens (2 * r)).card = r := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (4 : ℚ) * classB r r - ((2 * r).choose 5 : ℚ) ≥ 0 := by
      rw [classB_even_id r h8]
      have h0 : (0 : ℚ) ≤ (r : ℚ) := by nlinarith [h8q]
      have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by nlinarith [h8q]
      have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by nlinarith [h8q]
      have hq : (0 : ℚ) ≤ 3 * (r : ℚ) * (r : ℚ) - (r : ℚ) + 6 := by nlinarith [h8q]
      have hA : (0 : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) :=
        mul_nonneg (mul_nonneg h0 h1) h2
      exact div_nonneg (mul_nonneg hA hq) (by norm_num)
    linarith
  · have hL2 : L = 2 * k + 1 := by omega
    have h7 : 7 ≤ k := by omega
    have h7q : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h7
    rw [hL2]
    have ho : (odds (2 * k + 1)).card = k + 1 := by rw [card_odds]; omega
    have he : (evens (2 * k + 1)).card = k := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (4 : ℚ) * classB (k + 1) k - ((2 * k + 1).choose 5 : ℚ) ≥ 0 := by
      rw [classB_odd_id k h7]
      have h0 : (0 : ℚ) ≤ (k : ℚ) := by nlinarith [h7q]
      have h1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by nlinarith [h7q]
      have h7q : (0 : ℚ) ≤ (k : ℚ) - 7 := by nlinarith [h7q]
      have hq : (0 : ℚ) ≤ 3 * (k : ℚ) * (k : ℚ) + 19 * (k : ℚ) + 116 := by nlinarith [h7q]
      have hmul : (0 : ℚ) ≤ ((k : ℚ) - 7) * (3 * (k : ℚ) * (k : ℚ) + 19 * (k : ℚ) + 116) :=
        mul_nonneg h7q hq
      have hc : (0 : ℚ) ≤ 3 * (k : ℚ) * (k : ℚ) * (k : ℚ) - 2 * (k : ℚ) * (k : ℚ)
          - 17 * (k : ℚ) + 3 := by
        rw [show 3 * (k : ℚ) * (k : ℚ) * (k : ℚ) - 2 * (k : ℚ) * (k : ℚ) - 17 * (k : ℚ) + 3
            = ((k : ℚ) - 7) * (3 * (k : ℚ) * (k : ℚ) + 19 * (k : ℚ) + 116) + 815 by ring]
        linarith
      have hA : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) := mul_nonneg h0 h1
      exact div_nonneg (mul_nonneg hA hc) (by norm_num)
    linarith

/-- 余类 C 的下界：`4·C ≥ C(L,5)`。 -/
theorem classC_ge_quarter (L : ℕ) (hL : 15 ≤ L) :
    (4 : ℚ) * classC (odds L).card (evens L).card ≥ ((L.choose 5 : ℕ) : ℚ) := by
  classical
  rcases Nat.even_or_odd L with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hL2 : L = 2 * r := by omega
    have h8 : 8 ≤ r := by omega
    have h8q : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h8
    rw [hL2]
    have ho : (odds (2 * r)).card = r := by rw [card_odds]; omega
    have he : (evens (2 * r)).card = r := by rw [card_evens]; omega
    rw [ho, he]
    have hid : classC r r = classB r r := classC_even r (by omega)
    rw [hid]
    have hgoal : (4 : ℚ) * classB r r - ((2 * r).choose 5 : ℚ) ≥ 0 := by
      rw [classB_even_id r h8]
      have h0 : (0 : ℚ) ≤ (r : ℚ) := by nlinarith [h8q]
      have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by nlinarith [h8q]
      have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by nlinarith [h8q]
      have hq : (0 : ℚ) ≤ 3 * (r : ℚ) * (r : ℚ) - (r : ℚ) + 6 := by nlinarith [h8q]
      have hA : (0 : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) :=
        mul_nonneg (mul_nonneg h0 h1) h2
      exact div_nonneg (mul_nonneg hA hq) (by norm_num)
    linarith
  · have hL2 : L = 2 * k + 1 := by omega
    have h7 : 7 ≤ k := by omega
    have h7q : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h7
    rw [hL2]
    have ho : (odds (2 * k + 1)).card = k + 1 := by rw [card_odds]; omega
    have he : (evens (2 * k + 1)).card = k := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (4 : ℚ) * classC (k + 1) k - ((2 * k + 1).choose 5 : ℚ) ≥ 0 := by
      rw [classC_odd_id k h7]
      have h0 : (0 : ℚ) ≤ (k : ℚ) := by nlinarith [h7q]
      have h1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by nlinarith [h7q]
      have h7q : (0 : ℚ) ≤ (k : ℚ) - 7 := by nlinarith [h7q]
      have hq : (0 : ℚ) ≤ (k : ℚ) * (k : ℚ) + 8 * (k : ℚ) + 62 := by nlinarith [h7q]
      have hmul : (0 : ℚ) ≤ ((k : ℚ) - 7) * ((k : ℚ) * (k : ℚ) + 8 * (k : ℚ) + 62) :=
        mul_nonneg h7q hq
      have hc : (0 : ℚ) ≤ (k : ℚ) * (k : ℚ) * (k : ℚ) + (k : ℚ) * (k : ℚ) + 6 * (k : ℚ) - 9 := by
        rw [show (k : ℚ) * (k : ℚ) * (k : ℚ) + (k : ℚ) * (k : ℚ) + 6 * (k : ℚ) - 9
            = ((k : ℚ) - 7) * ((k : ℚ) * (k : ℚ) + 8 * (k : ℚ) + 62) + 425 by ring]
        linarith
      have hA : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) := mul_nonneg h0 h1
      exact div_nonneg (mul_nonneg hA hc) (by norm_num)
    linarith

/-! ## 5. mod-3 纤维与余类 -/

/-- mod-3 纤维：五元子集中 2 的幂和 ≡ N (mod 3) 者。 -/
def fiber3 (N L : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 L).powersetCard 5).filter (fun J => (∑ j ∈ J, (2 : ℕ) ^ j) % 3 = N % 3)

/-- 分层互不相交。 -/
theorem layer_disjoint (L m m' : ℕ) (hm : m ≠ m') : Disjoint (layer L m) (layer L m') := by
  refine Finset.disjoint_left.2 ?_
  intro x hx1 hx2
  obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp hx1)
  obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp hx2)
  omega

/-- 五元子集的奇元素个数不超过 5。 -/
theorem card_filter_odd_le_five {L : ℕ} {J : Finset ℕ}
    (hJ : J ∈ (Finset.Icc 1 L).powersetCard 5) : (J.filter Odd).card ≤ 5 := by
  have h1 := Finset.card_filter_le J Odd
  have h2 : J.card = 5 := (Finset.mem_powersetCard.mp hJ).2
  omega

/-- 纤维（余类 0）= 层 1 ∪ 层 4。 -/
theorem fiber3_zero_eq (L : ℕ) : fiber3 0 L = layer L 1 ∪ layer L 4 := by
  apply Finset.ext
  intro J
  constructor
  · intro hj
    rw [fiber3, Finset.mem_filter] at hj
    obtain ⟨hJ, hcond⟩ := hj
    have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hJ).2
    have hmle := card_filter_odd_le_five hJ
    have hmod := sum_two_pow_mod3_five J h5
    have hm1or4 : (J.filter Odd).card = 1 ∨ (J.filter Odd).card = 4 := by
      omega
    rcases hm1or4 with hm1 | hm4
    · rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter]
      exact Or.inl ⟨hJ, hm1⟩
    · rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter]
      exact Or.inr ⟨hJ, hm4⟩
  · intro hj
    rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter] at hj
    rcases hj with hj | hj
    · rw [fiber3, Finset.mem_filter]
      refine ⟨hj.1, ?_⟩
      have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hj.1).2
      have hmod := sum_two_pow_mod3_five J h5
      rw [hmod]
      omega
    · rw [fiber3, Finset.mem_filter]
      refine ⟨hj.1, ?_⟩
      have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hj.1).2
      have hmod := sum_two_pow_mod3_five J h5
      rw [hmod]
      omega

/-- 纤维（余类 1）= 层 2 ∪ 层 5。 -/
theorem fiber3_one_eq (L : ℕ) : fiber3 1 L = layer L 2 ∪ layer L 5 := by
  apply Finset.ext
  intro J
  constructor
  · intro hj
    rw [fiber3, Finset.mem_filter] at hj
    obtain ⟨hJ, hcond⟩ := hj
    have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hJ).2
    have hmle := card_filter_odd_le_five hJ
    have hmod := sum_two_pow_mod3_five J h5
    have hsplit : (J.filter Odd).card = 2 ∨ (J.filter Odd).card = 5 := by
      omega
    rcases hsplit with hmA | hmB
    · rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter]
      exact Or.inl ⟨hJ, hmA⟩
    · rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter]
      exact Or.inr ⟨hJ, hmB⟩
  · intro hj
    rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter] at hj
    rcases hj with hj | hj
    · rw [fiber3, Finset.mem_filter]
      refine ⟨hj.1, ?_⟩
      have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hj.1).2
      have hmod := sum_two_pow_mod3_five J h5
      rw [hmod]
      omega
    · rw [fiber3, Finset.mem_filter]
      refine ⟨hj.1, ?_⟩
      have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hj.1).2
      have hmod := sum_two_pow_mod3_five J h5
      rw [hmod]
      omega

/-- 纤维（余类 2）= 层 0 ∪ 层 3。 -/
theorem fiber3_two_eq (L : ℕ) : fiber3 2 L = layer L 0 ∪ layer L 3 := by
  apply Finset.ext
  intro J
  constructor
  · intro hj
    rw [fiber3, Finset.mem_filter] at hj
    obtain ⟨hJ, hcond⟩ := hj
    have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hJ).2
    have hmle := card_filter_odd_le_five hJ
    have hmod := sum_two_pow_mod3_five J h5
    have hsplit : (J.filter Odd).card = 0 ∨ (J.filter Odd).card = 3 := by
      omega
    rcases hsplit with hmA | hmB
    · rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter]
      exact Or.inl ⟨hJ, hmA⟩
    · rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter]
      exact Or.inr ⟨hJ, hmB⟩
  · intro hj
    rw [Finset.mem_union, layer, layer, Finset.mem_filter, Finset.mem_filter] at hj
    rcases hj with hj | hj
    · rw [fiber3, Finset.mem_filter]
      refine ⟨hj.1, ?_⟩
      have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hj.1).2
      have hmod := sum_two_pow_mod3_five J h5
      rw [hmod]
      omega
    · rw [fiber3, Finset.mem_filter]
      refine ⟨hj.1, ?_⟩
      have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hj.1).2
      have hmod := sum_two_pow_mod3_five J h5
      rw [hmod]
      omega


/-! ======== layer E.lean ======== -/

/-! ## 6. 三纤维互不相交 -/

/-- 两个不同的模 3 余类不相交。 -/
theorem fiber3_disjoint (L : ℕ) (r r' : ℕ) (hr : r ≤ 2) (hr' : r' ≤ 2) (hrr : r ≠ r') :
    Disjoint (fiber3 r L) (fiber3 r' L) := by
  classical
  refine Finset.disjoint_left.2 ?_
  intro x hx1 hx2
  obtain ⟨_, hc1⟩ := Finset.mem_filter.mp hx1
  obtain ⟨_, hc2⟩ := Finset.mem_filter.mp hx2
  omega

/-! ## 7. 三纤维构成划分 -/

/-- 三纤维的并等于全部五元子集。 -/
theorem fiber3_partition (L : ℕ) :
    fiber3 0 L ∪ fiber3 1 L ∪ fiber3 2 L = (Finset.Icc 1 L).powersetCard 5 := by
  classical
  apply Finset.Subset.antisymm
  · intro J hj
    rcases Finset.mem_union.mp hj with hj | hj
    · rcases Finset.mem_union.mp hj with hj | hj
      · rw [fiber3, Finset.mem_filter] at hj
        exact hj.1
      · rw [fiber3, Finset.mem_filter] at hj
        exact hj.1
    · rw [fiber3, Finset.mem_filter] at hj
      exact hj.1
  · intro J hj
    have h5 : J.card = 5 := (Finset.mem_powersetCard.mp hj).2
    have hmod := sum_two_pow_mod3_five J h5
    have hle := card_filter_odd_le_five hj
    have hsplit : (5 + (J.filter Odd).card) % 3 = 0
        ∨ (5 + (J.filter Odd).card) % 3 = 1
        ∨ (5 + (J.filter Odd).card) % 3 = 2 := by omega
    rcases hsplit with h0 | h1 | h2
    · have h0' : (∑ j ∈ J, (2 : ℕ) ^ j) % 3 = 0 % 3 := by rw [hmod, h0]
      have hm0 : J ∈ fiber3 0 L := by
        rw [fiber3, Finset.mem_filter]; exact ⟨hj, h0'⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hm0)))
    · have h1' : (∑ j ∈ J, (2 : ℕ) ^ j) % 3 = 1 % 3 := by rw [hmod, h1]
      have hm1 : J ∈ fiber3 1 L := by
        rw [fiber3, Finset.mem_filter]; exact ⟨hj, h1'⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hm1)))
    · have h2' : (∑ j ∈ J, (2 : ℕ) ^ j) % 3 = 2 % 3 := by rw [hmod, h2]
      have hm2 : J ∈ fiber3 2 L := by
        rw [fiber3, Finset.mem_filter]; exact ⟨hj, h2'⟩
      exact Finset.mem_union.mpr (Or.inr hm2)

/-! ## 8. 纤维基数与余类闭式的对应 -/

/-- 自然数加法在有理数上的提升。 -/
theorem cast_nat_add (a b : ℕ) : ((a + b : ℕ) : ℚ) = (a : ℚ) + (b : ℚ) := by
  rw [← Nat.cast_add]

/-- 余类 0 的纤维基数等于 `classA`。 -/
theorem fiber3_card_zero (L : ℕ) :
    ((fiber3 0 L).card : ℚ) = classA (odds L).card (evens L).card := by
  classical
  rw [fiber3_zero_eq, Finset.card_union_of_disjoint (layer_disjoint L 1 4 (by omega)),
    cast_nat_add, classA_count]

/-- 余类 1 的纤维基数等于 `classB`。 -/
theorem fiber3_card_one (L : ℕ) :
    ((fiber3 1 L).card : ℚ) = classB (odds L).card (evens L).card := by
  classical
  rw [fiber3_one_eq, Finset.card_union_of_disjoint (layer_disjoint L 2 5 (by omega)),
    cast_nat_add, classB_count]

/-- 余类 2 的纤维基数等于 `classC`。 -/
theorem fiber3_card_two (L : ℕ) :
    ((fiber3 2 L).card : ℚ) = classC (odds L).card (evens L).card := by
  classical
  rw [fiber3_two_eq, Finset.card_union_of_disjoint (layer_disjoint L 0 3 (by omega)),
    cast_nat_add, classC_count]

/-! ## 9. 主结论：每个 mod-3 纤维至少含 C(L,5)/4 个五元子集 -/

/--
**mod-3 局部密度主结论**。

对任意 `L ≥ 15`，`[1,L]` 的五元子集中，2 的幂和落在**任意一个**模 3 余类中的
子集个数不少于 `C(L,5)/4`。

这是五幂短位移一阶矩所需的组合侧增益：`Σ_{d∈D} localMass(n−d) ≥ (5/4)·|D|`
中「至少 1/4 的位移落在 `n` 的模 3 同余类里」这一项。
-/
theorem fiber3_ge_quarter (L : ℕ) (hL : 15 ≤ L) (r : ℕ) (hr : r ≤ 2) :
    (4 : ℚ) * ((fiber3 r L).card : ℚ) ≥ ((L.choose 5 : ℕ) : ℚ) := by
  classical
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl
  · rw [fiber3_card_zero]
    exact classA_ge_quarter L hL
  · rw [fiber3_card_one]
    exact classB_ge_quarter L hL
  · rw [fiber3_card_two]
    exact classC_ge_quarter L hL

/-- 同一结论的集合语言版本：满足同余条件的五元子集个数。 -/
theorem card_ge_quarter (L : ℕ) (hL : 15 ≤ L) (r : ℕ) (hr : r ≤ 2) :
    4 * ((fiber3 r L).card : ℕ) ≥ L.choose 5 := by
  have h := fiber3_ge_quarter L hL r hr
  exact_mod_cast h


/-! ======== layer F.lean ======== -/

/-- `2^k ≥ 1`。 -/
theorem one_le_pow_two (k : ℕ) : (1 : ℕ) ≤ 2^k := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      omega

/-- `2^k ≥ 2`（`k ≥ 1`）。 -/
theorem two_pow_ge_two (k : ℕ) (h1 : 1 ≤ k) : (2 : ℕ)^k ≥ 2 := by
  rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hp := one_le_pow_two (k - 1)
  omega

/-! ## 1. 几何级数 -/

/-- `∑_{j < m} 2^j = 2^m − 1`。 -/
theorem sum_pow_two_range (m : ℕ) : (∑ j ∈ Finset.range m, (2 : ℕ)^j) = 2^m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have h1 : (1 : ℕ) ≤ 2^m := one_le_pow_two m
      omega

/-- `∑_{j ∈ [1,n]} 2^j = 2^(n+1) − 2`。 -/
theorem sum_two_pow_Icc (n : ℕ) : (∑ j ∈ Finset.Icc 1 n, (2 : ℕ)^j) = 2^(n + 1) - 2 := by
  have hIcc : Finset.Icc 1 n = (Finset.range (n + 1)).filter (fun j => j ≠ 0) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hIcc]
  have hsdiff : (Finset.range (n + 1)).filter (fun j => j ≠ 0)
      = (Finset.range (n + 1)) \ {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
  rw [hsdiff]
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro x hx
    simp only [Finset.mem_singleton, Finset.mem_range] at hx ⊢
    omega
  have h := Finset.sum_sdiff hsub (f := fun j => (2 : ℕ)^j)
  rw [sum_pow_two_range] at h
  simp only [Finset.sum_singleton, pow_zero] at h
  have hpos : (2 : ℕ) ≤ 2^(n + 1) := two_pow_ge_two (n + 1) (by omega)
  omega

/-! ## 2. 二进制唯一性 -/

/--
**互异指数的子集和两两不同**。

若 `J, J' ⊆ [1,L]` 且 `∑_{j∈J} 2^j = ∑_{j'∈J'} 2^{j'}`，则 `J = J'`。

证明按 `L` 归纳：设 `L = n+1`。若 `n+1` 只出现在其中一个集合里，则较大者的和
至少是 `2^(n+1)`，而较小者的和不超过 `∑_{j∈[1,n]} 2^j = 2^(n+1) − 2`，矛盾；
故 `n+1` 或同时出现或同时不出现，剥去后用归纳假设。
-/
theorem sum_pow_two_injective : ∀ (L : ℕ) (J J' : Finset ℕ),
    J ⊆ Finset.Icc 1 L → J' ⊆ Finset.Icc 1 L →
      (∑ j ∈ J, (2 : ℕ)^j) = (∑ j ∈ J', (2 : ℕ)^j) → J = J' := by
  intro L
  induction L with
  | zero =>
      intro J J' hJ hJ' heq
      have h1 : J = ∅ := by
        ext x
        constructor
        · intro hx
          exfalso
          have hx' := hJ hx
          simp only [Finset.mem_Icc] at hx'
          omega
        · intro hx
          simp at hx
      have h2 : J' = ∅ := by
        ext x
        constructor
        · intro hx
          exfalso
          have hx' := hJ' hx
          simp only [Finset.mem_Icc] at hx'
          omega
        · intro hx
          simp at hx
      rw [h1, h2]
  | succ n ih =>
      intro J J' hJ hJ' heq
      have hsuberase (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n + 1)) :
          S.erase (n + 1) ⊆ Finset.Icc 1 n := by
        intro x hx
        have hx' := hS (Finset.mem_of_mem_erase hx)
        have hne : x ≠ n + 1 := (Finset.mem_erase.mp hx).left
        simp only [Finset.mem_Icc] at hx' ⊢
        omega
      by_cases hJ1 : n + 1 ∈ J
      · by_cases hJ'1 : n + 1 ∈ J'
        · have hsum : (∑ j ∈ J.erase (n + 1), (2 : ℕ)^j)
              = (∑ j ∈ J'.erase (n + 1), (2 : ℕ)^j) := by
            have e1 := Finset.sum_erase_add J (fun j => (2 : ℕ)^j) hJ1
            have e2 := Finset.sum_erase_add J' (fun j => (2 : ℕ)^j) hJ'1
            omega
          have hsubJ : J.erase (n + 1) ⊆ Finset.Icc 1 n :=
            hsuberase J hJ
          have hsubJ' : J'.erase (n + 1) ⊆ Finset.Icc 1 n :=
            hsuberase J' hJ'
          have heq1 := ih (J.erase (n + 1)) (J'.erase (n + 1)) hsubJ hsubJ' hsum
          calc J = insert (n + 1) (J.erase (n + 1)) := (Finset.insert_erase hJ1).symm
            _ = insert (n + 1) (J'.erase (n + 1)) := by rw [heq1]
            _ = J' := Finset.insert_erase hJ'1
        · have hsubJ' : J' ⊆ Finset.Icc 1 n := by
            intro x hx
            have hx' := hJ' hx
            have hne : x ≠ n + 1 := fun h => hJ'1 (h ▸ hx)
            simp only [Finset.mem_Icc] at hx' ⊢
            omega
          have hbound : (∑ j ∈ J', (2 : ℕ)^j) ≤ 2^(n + 1) - 2 := by
            have h : (∑ j ∈ J', (2 : ℕ)^j) ≤ ∑ j ∈ Finset.Icc 1 n, (2 : ℕ)^j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubJ' (fun _ _ _ => Nat.zero_le _)
            rw [sum_two_pow_Icc] at h
            exact h
          have e1 := Finset.sum_erase_add J (fun j => (2 : ℕ)^j) hJ1
          have hne : (0 : ℕ) ≤ ∑ j ∈ J.erase (n + 1), (2 : ℕ)^j := Nat.zero_le _
          have hlow : (2 : ℕ)^(n + 1) ≤ ∑ j ∈ J, (2 : ℕ)^j := by
            rw [← e1]
            omega
          have hcontra : (2 : ℕ)^(n + 1) ≤ 2^(n + 1) - 2 := by
            refine le_trans ?_ hbound
            rw [← heq]
            exact hlow
          have hpos : (2 : ℕ) ≤ 2^(n + 1) := two_pow_ge_two (n + 1) (by omega)
          exfalso
          omega
      · by_cases hJ'1 : n + 1 ∈ J'
        · have hsubJ : J ⊆ Finset.Icc 1 n := by
            intro x hx
            have hx' := hJ hx
            have hne : x ≠ n + 1 := fun h => hJ1 (h ▸ hx)
            simp only [Finset.mem_Icc] at hx' ⊢
            omega
          have hbound : (∑ j ∈ J, (2 : ℕ)^j) ≤ 2^(n + 1) - 2 := by
            have h : (∑ j ∈ J, (2 : ℕ)^j) ≤ ∑ j ∈ Finset.Icc 1 n, (2 : ℕ)^j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubJ (fun _ _ _ => Nat.zero_le _)
            rw [sum_two_pow_Icc] at h
            exact h
          have e2 := Finset.sum_erase_add J' (fun j => (2 : ℕ)^j) hJ'1
          have hne : (0 : ℕ) ≤ ∑ j ∈ J'.erase (n + 1), (2 : ℕ)^j := Nat.zero_le _
          have hlow : (2 : ℕ)^(n + 1) ≤ ∑ j ∈ J', (2 : ℕ)^j := by
            rw [← e2]
            omega
          have hcontra : (2 : ℕ)^(n + 1) ≤ 2^(n + 1) - 2 := by
            refine le_trans ?_ hbound
            rw [heq]
            exact hlow
          have hpos : (2 : ℕ) ≤ 2^(n + 1) := two_pow_ge_two (n + 1) (by omega)
          exfalso
          omega
        · have hsubJ : J ⊆ Finset.Icc 1 n := by
            intro x hx
            have hx' := hJ hx
            have hne : x ≠ n + 1 := fun h => hJ1 (h ▸ hx)
            simp only [Finset.mem_Icc] at hx' ⊢
            omega
          have hsubJ' : J' ⊆ Finset.Icc 1 n := by
            intro x hx
            have hx' := hJ' hx
            have hne : x ≠ n + 1 := fun h => hJ'1 (h ▸ hx)
            simp only [Finset.mem_Icc] at hx' ⊢
            omega
          exact ih J J' hsubJ hsubJ' heq

/-! ## 3. 目标中的像集基数 -/

/-- 互异五元组的 2 的幂和两两不同，故像集基数等于五元子集数（即 `C(L,5)`）。 -/
theorem card_image_powersetCard_five (L : ℕ) :
    (((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)).card
      = ((Finset.Icc 1 L).powersetCard 5).card := by
  apply Finset.card_image_of_injOn
  intro J hJ J' hJ' heq
  exact sum_pow_two_injective L J J'
    (Finset.mem_powersetCard.mp hJ).1
    (Finset.mem_powersetCard.mp hJ').1
    heq


/-! ======== layer G.lean ======== -/

/-! ## 本文件的目的

把 Stage 1B 中的保守恒等式（`4A − C` 形式）升格为**精确比例**形式：

* `16A − C` 给出 `5/16` 是 `A / C(L,5)` 的**上确界**（严格小于，不可取到）；
* `39A − 10C` 给出可证的**统一下界** `10/39`，在 `L ≥ 15` 时严格优于 `1/4`；
* `32B − 11C`、`32C − 11C` 给出类 1、2 的密度下界 `11/32`（渐近紧）。

所有结论都是关于**有理数**的精确等式，不依赖任何数值近似。 -/

section Cast

variable (h : ℕ)

/-- `↑(2h) = 2·↑h`。 -/
private lemma c_two_h : ((2 * h : ℕ) : ℚ) = 2 * (h : ℚ) := by
  push_cast; ring

/-- `↑(2h+1) = 2·↑h + 1`。 -/
private lemma c_two_h_1 : ((2 * h + 1 : ℕ) : ℚ) = 2 * (h : ℚ) + 1 := by
  push_cast; ring

/-- `↑(2h−1) = 2·↑h − 1`。 -/
private lemma c_two_h_m1 (h1 : 1 ≤ h) : ((2 * h - 1 : ℕ) : ℚ) = 2 * (h : ℚ) - 1 := by
  rw [show 2 * h - 1 = 2 * (h - 1) + 1 by omega]
  push_cast
  have e : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := Nat.cast_sub h1
  rw [e]; ring

/-- `↑(2h−2) = 2·↑h − 2`。 -/
private lemma c_two_h_m2 (h2 : 2 ≤ h) : ((2 * h - 2 : ℕ) : ℚ) = 2 * (h : ℚ) - 2 := by
  rw [show 2 * h - 2 = 2 * (h - 1) by omega]
  push_cast
  have e : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := Nat.cast_sub (by omega)
  rw [e]; ring

/-- `↑(2h−3) = 2·↑h − 3`。 -/
private lemma c_two_h_m3 (h3 : 3 ≤ h) : ((2 * h - 3 : ℕ) : ℚ) = 2 * (h : ℚ) - 3 := by
  rw [show 2 * h - 3 = 2 * (h - 2) + 1 by omega]
  push_cast
  have e : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := Nat.cast_sub (by omega)
  rw [e]; ring

/-- `↑(2h−4) = 2·↑h − 4`。 -/
private lemma c_two_h_m4 (h4 : 4 ≤ h) : ((2 * h - 4 : ℕ) : ℚ) = 2 * (h : ℚ) - 4 := by
  rw [show 2 * h - 4 = 2 * (h - 2) by omega]
  push_cast
  have e : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := Nat.cast_sub (by omega)
  rw [e]; ring

/-- `↑(2h+1−1) = 2·↑h`。 -/
private lemma c_two_h_1_m1 (h1 : 1 ≤ h) : ((2 * h + 1 - 1 : ℕ) : ℚ) = 2 * (h : ℚ) := by
  rw [show 2 * h + 1 - 1 = 2 * h by omega]
  push_cast; ring

/-- `↑(2h+1−2) = 2·↑h − 1`。 -/
private lemma c_two_h_1_m2 (h2 : 2 ≤ h) : ((2 * h + 1 - 2 : ℕ) : ℚ) = 2 * (h : ℚ) - 1 := by
  rw [show 2 * h + 1 - 2 = 2 * (h - 1) + 1 by omega]
  push_cast
  have e : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := Nat.cast_sub (by omega)
  rw [e]; ring

/-- `↑(2h+1−3) = 2·↑h − 2`。 -/
private lemma c_two_h_1_m3 (h3 : 3 ≤ h) : ((2 * h + 1 - 3 : ℕ) : ℚ) = 2 * (h : ℚ) - 2 := by
  rw [show 2 * h + 1 - 3 = 2 * (h - 1) by omega]
  push_cast
  have e : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := Nat.cast_sub (by omega)
  rw [e]; ring

/-- `↑(2h+1−4) = 2·↑h − 3`。 -/
private lemma c_two_h_1_m4 (h4 : 4 ≤ h) : ((2 * h + 1 - 4 : ℕ) : ℚ) = 2 * (h : ℚ) - 3 := by
  rw [show 2 * h + 1 - 4 = 2 * (h - 2) + 1 by omega]
  push_cast
  have e : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := Nat.cast_sub (by omega)
  rw [e]; ring

end Cast

/-! ## 1. 偶 `L = 2h` 的三条升格恒等式 -/

/-- 偶 `L = 2h`：`16·A − C(2h,5) = −h(h−1)(h−2)(4h+3)/3`。
右端严格为负，故 `A / C(L,5) < 5/16`：**`5/16` 是上确界而非可达下界**。 -/
theorem classA_even_id16 (h : ℕ) (h8 : 8 ≤ h) :
    (16 : ℚ) * classA h h - (5 : ℚ) * ((2 * h).choose 5 : ℚ) =
      -((h : ℚ) * ((h : ℚ) - 1) * ((h : ℚ) - 2) *
        (4 * (h : ℚ) + 3)) / 3 := by
  have hA := classA_even h (by omega : 3 ≤ h)
  have hC := q_choose5 (2 * h)
  rw [hA, hC]
  have f0 := c_two_h h
  have f1 := c_two_h_m1 h (by omega)
  have f2 := c_two_h_m2 h (by omega)
  have f3 := c_two_h_m3 h (by omega)
  have f4 := c_two_h_m4 h (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring

/-- 偶 `L = 2h`：`39·A − 10·C(2h,5) = h(h−1)(h−2)(h−8)(7h+3)/12`。
在 `h ≥ 8` 时右端非负（`h = 8` 取零），故 `A ≥ 10·C(L,5)/39`。 -/
theorem classA_even_id39 (h : ℕ) (h8 : 8 ≤ h) :
    (39 : ℚ) * classA h h - (10 : ℚ) * ((2 * h).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) * ((h : ℚ) - 2) *
        ((h : ℚ) - 8) * (7 * (h : ℚ) + 3)) / 12 := by
  have hA := classA_even h (by omega : 3 ≤ h)
  have hC := q_choose5 (2 * h)
  rw [hA, hC]
  have f0 := c_two_h h
  have f1 := c_two_h_m1 h (by omega)
  have f2 := c_two_h_m2 h (by omega)
  have f3 := c_two_h_m3 h (by omega)
  have f4 := c_two_h_m4 h (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring

/-- 偶 `L = 2h`：`32·B − 11·C(2h,5) = h(h−1)(h−2)(4h+3)/3`，右端严格为正，
故 `B > 11·C(L,5)/32`。 -/
theorem classB_even_id32 (h : ℕ) (h8 : 8 ≤ h) :
    (32 : ℚ) * classB h h - (11 : ℚ) * ((2 * h).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) * ((h : ℚ) - 2) *
        (4 * (h : ℚ) + 3)) / 3 := by
  have hB := classB_even h (by omega : 5 ≤ h)
  have hC := q_choose5 (2 * h)
  rw [hB, hC]
  have f0 := c_two_h h
  have f1 := c_two_h_m1 h (by omega)
  have f2 := c_two_h_m2 h (by omega)
  have f3 := c_two_h_m3 h (by omega)
  have f4 := c_two_h_m4 h (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring

/-! ## 2. 奇 `L = 2h+1` 的四条升格恒等式 -/

/-- 奇 `L = 2h+1`：`16·A − C(2h+1,5) = −h(h−1)(2h−3)(4h+7)/6`。 -/
theorem classA_odd_id16 (h : ℕ) (h7 : 7 ≤ h) :
    (16 : ℚ) * classA (h + 1) h - (5 : ℚ) * ((2 * h + 1).choose 5 : ℚ) =
      -((h : ℚ) * ((h : ℚ) - 1) * (2 * (h : ℚ) - 3) *
        (4 * (h : ℚ) + 7)) / 6 := by
  have hA := classA_odd h (by omega : 3 ≤ h)
  have hC := q_choose5 (2 * h + 1)
  rw [hA, hC]
  have f0 := c_two_h_1 h
  have f1 := c_two_h_1_m1 h (by omega)
  have f2 := c_two_h_1_m2 h (by omega)
  have f3 := c_two_h_1_m3 h (by omega)
  have f4 := c_two_h_1_m4 h (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring

/-- 奇 `L = 2h+1`：`39·A − 10·C(2h+1,5) = h(h−1)(2h−3)(h−7)(7h+10)/24`，
在 `h ≥ 7` 时右端非负（`h = 7` 取零）。 -/
theorem classA_odd_id39 (h : ℕ) (h7 : 7 ≤ h) :
    (39 : ℚ) * classA (h + 1) h - (10 : ℚ) * ((2 * h + 1).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) * (2 * (h : ℚ) - 3) *
        ((h : ℚ) - 7) * (7 * (h : ℚ) + 10)) / 24 := by
  have hA := classA_odd h (by omega : 3 ≤ h)
  have hC := q_choose5 (2 * h + 1)
  rw [hA, hC]
  have f0 := c_two_h_1 h
  have f1 := c_two_h_1_m1 h (by omega)
  have f2 := c_two_h_1_m2 h (by omega)
  have f3 := c_two_h_1_m3 h (by omega)
  have f4 := c_two_h_1_m4 h (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring

/-- 奇 `L = 2h+1`：`32·B − 11·C(2h+1,5) = h(h−1)(4h²−26h+3)/6`，
在 `h ≥ 7` 时 `4h²−26h+3 > 0`，故右端严格为正。 -/
theorem classB_odd_id32 (h : ℕ) (h7 : 7 ≤ h) :
    (32 : ℚ) * classB (h + 1) h - (11 : ℚ) * ((2 * h + 1).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) *
        (4 * (h : ℚ) * (h : ℚ) - 26 * (h : ℚ) + 3)) / 6 := by
  have hB := classB_odd h (by omega : 5 ≤ h)
  have hC := q_choose5 (2 * h + 1)
  rw [hB, hC]
  have f0 := c_two_h_1 h
  have f1 := c_two_h_1_m1 h (by omega)
  have f2 := c_two_h_1_m2 h (by omega)
  have f3 := c_two_h_1_m3 h (by omega)
  have f4 := c_two_h_1_m4 h (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring

/-- 奇 `L = 2h+1`：`32·C − 11·C(2h+1,5) = h(h−1)(4h²+10h−15)/2`，右端严格为正。 -/
theorem classC_odd_id32 (h : ℕ) (h7 : 7 ≤ h) :
    (32 : ℚ) * classC (h + 1) h - (11 : ℚ) * ((2 * h + 1).choose 5 : ℚ) =
      ((h : ℚ) * ((h : ℚ) - 1) *
        (4 * (h : ℚ) * (h : ℚ) + 10 * (h : ℚ) - 15)) / 2 := by
  have hC := classC_odd h (by omega : 5 ≤ h)
  have hQ := q_choose5 (2 * h + 1)
  rw [hC, hQ]
  have f0 := c_two_h_1 h
  have f1 := c_two_h_1_m1 h (by omega)
  have f2 := c_two_h_1_m2 h (by omega)
  have f3 := c_two_h_1_m3 h (by omega)
  have f4 := c_two_h_1_m4 h (by omega)
  rw [f0, f1, f2, f3, f4]
  field_simp
  ring


/-! ======== layer H.lean ======== -/

/-! ## 升格后的密度下界

Stage 1D 的 `classX_ge_quarter` 给出保守统一下界 `1/4`。
本文件用 Stage 1G 的精确恒等式把它升格为：

* `classA_ge_ten_39ths`：`A ≥ 10·C(L,5)/39`（`L ≥ 15`），严格优于 `1/4`；
* `classB_ge_eleven_32ths`、`classC_ge_eleven_32ths`：`B, C ≥ 11·C(L,5)/32`；
* `classA_lt_five_sixteenths`：`A < 5·C(L,5)/16`，即 `5/16` 是**上确界**。

由此，奇异因子一阶矩的增益从保守的 `5/4` 提升到 `49/39`。 -/

/-- 余类 A 的升格下界：`39·A ≥ 10·C(L,5)`（`L ≥ 15`），即 `A ≥ 10·C(L,5)/39`。
严格强于 `classA_ge_quarter` 的 `1/4`。 -/
theorem classA_ge_ten_39ths (L : ℕ) (hL : 15 ≤ L) :
    (39 : ℚ) * classA (odds L).card (evens L).card ≥ (10 : ℚ) * ((L.choose 5 : ℕ) : ℚ) := by
  classical
  rcases Nat.even_or_odd L with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hL2 : L = 2 * r := by omega
    have h8 : 8 ≤ r := by omega
    have h8q : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h8
    rw [hL2]
    have ho : (odds (2 * r)).card = r := by rw [card_odds]; omega
    have he : (evens (2 * r)).card = r := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (39 : ℚ) * classA r r - (10 : ℚ) * ((2 * r).choose 5 : ℚ) ≥ 0 := by
      rw [classA_even_id39 r h8]
      have h0 : (0 : ℚ) ≤ (r : ℚ) := by nlinarith [h8q]
      have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by nlinarith [h8q]
      have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by nlinarith [h8q]
      have h3 : (0 : ℚ) ≤ (r : ℚ) - 8 := by nlinarith [h8q]
      have h4 : (0 : ℚ) ≤ 7 * (r : ℚ) + 3 := by nlinarith [h8q]
      have hA : (0 : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) * ((r : ℚ) - 8) :=
        mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3
      exact div_nonneg (mul_nonneg hA h4) (by norm_num)
    linarith
  · have hL2 : L = 2 * k + 1 := by omega
    have h7 : 7 ≤ k := by omega
    have h7q : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h7
    rw [hL2]
    have ho : (odds (2 * k + 1)).card = k + 1 := by rw [card_odds]; omega
    have he : (evens (2 * k + 1)).card = k := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (39 : ℚ) * classA (k + 1) k - (10 : ℚ) * ((2 * k + 1).choose 5 : ℚ) ≥ 0 := by
      rw [classA_odd_id39 k h7]
      have h0 : (0 : ℚ) ≤ (k : ℚ) := by nlinarith [h7q]
      have h1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by nlinarith [h7q]
      have h2 : (0 : ℚ) ≤ 2 * (k : ℚ) - 3 := by nlinarith [h7q]
      have h3 : (0 : ℚ) ≤ (k : ℚ) - 7 := by nlinarith [h7q]
      have h4 : (0 : ℚ) ≤ 7 * (k : ℚ) + 10 := by nlinarith [h7q]
      have hA : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 3) * ((k : ℚ) - 7) :=
        mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3
      exact div_nonneg (mul_nonneg hA h4) (by norm_num)
    linarith

/-- 余类 B 的升格下界：`32·B ≥ 11·C(L,5)`（`L ≥ 15`），即 `B ≥ 11·C(L,5)/32`。 -/
theorem classB_ge_eleven_32ths (L : ℕ) (hL : 15 ≤ L) :
    (32 : ℚ) * classB (odds L).card (evens L).card ≥ (11 : ℚ) * ((L.choose 5 : ℕ) : ℚ) := by
  classical
  rcases Nat.even_or_odd L with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hL2 : L = 2 * r := by omega
    have h8 : 8 ≤ r := by omega
    have h8q : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h8
    rw [hL2]
    have ho : (odds (2 * r)).card = r := by rw [card_odds]; omega
    have he : (evens (2 * r)).card = r := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (32 : ℚ) * classB r r - (11 : ℚ) * ((2 * r).choose 5 : ℚ) ≥ 0 := by
      rw [classB_even_id32 r h8]
      have h0 : (0 : ℚ) ≤ (r : ℚ) := by nlinarith [h8q]
      have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by nlinarith [h8q]
      have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by nlinarith [h8q]
      have h3 : (0 : ℚ) ≤ 4 * (r : ℚ) + 3 := by nlinarith [h8q]
      have hA : (0 : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) :=
        mul_nonneg (mul_nonneg h0 h1) h2
      exact div_nonneg (mul_nonneg hA h3) (by norm_num)
    linarith
  · have hL2 : L = 2 * k + 1 := by omega
    have h7 : 7 ≤ k := by omega
    have h7q : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h7
    rw [hL2]
    have ho : (odds (2 * k + 1)).card = k + 1 := by rw [card_odds]; omega
    have he : (evens (2 * k + 1)).card = k := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (32 : ℚ) * classB (k + 1) k - (11 : ℚ) * ((2 * k + 1).choose 5 : ℚ) ≥ 0 := by
      rw [classB_odd_id32 k h7]
      have h0 : (0 : ℚ) ≤ (k : ℚ) := by nlinarith [h7q]
      have h1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by nlinarith [h7q]
      have hq : (0 : ℚ) ≤ 4 * (k : ℚ) * (k : ℚ) - 26 * (k : ℚ) + 3 := by nlinarith [h7q]
      have hA : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) := mul_nonneg h0 h1
      exact div_nonneg (mul_nonneg hA hq) (by norm_num)
    linarith

/-- 余类 C 的升格下界：`32·C ≥ 11·C(L,5)`（`L ≥ 15`），即 `C ≥ 11·C(L,5)/32`。 -/
theorem classC_ge_eleven_32ths (L : ℕ) (hL : 15 ≤ L) :
    (32 : ℚ) * classC (odds L).card (evens L).card ≥ (11 : ℚ) * ((L.choose 5 : ℕ) : ℚ) := by
  classical
  rcases Nat.even_or_odd L with ⟨r, hr⟩ | ⟨k, hk⟩
  · -- 偶 L 时 C ≡ B
    have hL2 : L = 2 * r := by omega
    have h8 : 8 ≤ r := by omega
    have h8q : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h8
    rw [hL2]
    have ho : (odds (2 * r)).card = r := by rw [card_odds]; omega
    have he : (evens (2 * r)).card = r := by rw [card_evens]; omega
    rw [ho, he]
    have hBC : classC r r = classB r r := classC_even r (by omega : 5 ≤ r)
    rw [hBC]
    have hgoal : (32 : ℚ) * classB r r - (11 : ℚ) * ((2 * r).choose 5 : ℚ) ≥ 0 := by
      rw [classB_even_id32 r h8]
      have h0 : (0 : ℚ) ≤ (r : ℚ) := by nlinarith [h8q]
      have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by nlinarith [h8q]
      have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by nlinarith [h8q]
      have h3 : (0 : ℚ) ≤ 4 * (r : ℚ) + 3 := by nlinarith [h8q]
      have hA : (0 : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) :=
        mul_nonneg (mul_nonneg h0 h1) h2
      exact div_nonneg (mul_nonneg hA h3) (by norm_num)
    linarith
  · have hL2 : L = 2 * k + 1 := by omega
    have h7 : 7 ≤ k := by omega
    have h7q : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h7
    rw [hL2]
    have ho : (odds (2 * k + 1)).card = k + 1 := by rw [card_odds]; omega
    have he : (evens (2 * k + 1)).card = k := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (32 : ℚ) * classC (k + 1) k - (11 : ℚ) * ((2 * k + 1).choose 5 : ℚ) ≥ 0 := by
      rw [classC_odd_id32 k h7]
      have h0 : (0 : ℚ) ≤ (k : ℚ) := by nlinarith [h7q]
      have h1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by nlinarith [h7q]
      have hq : (0 : ℚ) ≤ 4 * (k : ℚ) * (k : ℚ) + 10 * (k : ℚ) - 15 := by nlinarith [h7q]
      have hA : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) := mul_nonneg h0 h1
      exact div_nonneg (mul_nonneg hA hq) (by norm_num)
    linarith

/-- 余类 A 的严格上界：`16·A < 5·C(L,5)`（`L ≥ 15`）。
这说明 `5/16` 是 `A / C(L,5)` 的**上确界**，在任何有限 `L` 都取不到。 -/
theorem classA_lt_five_sixteenths (L : ℕ) (hL : 15 ≤ L) :
    (16 : ℚ) * classA (odds L).card (evens L).card < (5 : ℚ) * ((L.choose 5 : ℕ) : ℚ) := by
  classical
  rcases Nat.even_or_odd L with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hL2 : L = 2 * r := by omega
    have h8 : 8 ≤ r := by omega
    have h8q : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h8
    rw [hL2]
    have ho : (odds (2 * r)).card = r := by rw [card_odds]; omega
    have he : (evens (2 * r)).card = r := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (16 : ℚ) * classA r r - (5 : ℚ) * ((2 * r).choose 5 : ℚ) < 0 := by
      rw [classA_even_id16 r h8]
      have h0 : (0 : ℚ) ≤ (r : ℚ) := by nlinarith [h8q]
      have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by nlinarith [h8q]
      have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by nlinarith [h8q]
      have h3 : (0 : ℚ) ≤ 4 * (r : ℚ) + 3 := by nlinarith [h8q]
      have hA : (0 : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) :=
        mul_nonneg (mul_nonneg h0 h1) h2
      have h0' : (0 : ℚ) < (r : ℚ) := by nlinarith [h8q]
      have h1' : (0 : ℚ) < (r : ℚ) - 1 := by nlinarith [h8q]
      have h2' : (0 : ℚ) < (r : ℚ) - 2 := by nlinarith [h8q]
      have h3' : (0 : ℚ) < 4 * (r : ℚ) + 3 := by nlinarith [h8q]
      have hstrict : (0 : ℚ) < (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) * (4 * (r : ℚ) + 3) := by
        nlinarith [mul_pos (mul_pos (mul_pos h0' h1') h2') h3']
      linarith
    linarith
  · have hL2 : L = 2 * k + 1 := by omega
    have h7 : 7 ≤ k := by omega
    have h7q : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h7
    rw [hL2]
    have ho : (odds (2 * k + 1)).card = k + 1 := by rw [card_odds]; omega
    have he : (evens (2 * k + 1)).card = k := by rw [card_evens]; omega
    rw [ho, he]
    have hgoal : (16 : ℚ) * classA (k + 1) k - (5 : ℚ) * ((2 * k + 1).choose 5 : ℚ) < 0 := by
      rw [classA_odd_id16 k h7]
      have h0 : (0 : ℚ) ≤ (k : ℚ) := by nlinarith [h7q]
      have h1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by nlinarith [h7q]
      have h2 : (0 : ℚ) ≤ 2 * (k : ℚ) - 3 := by nlinarith [h7q]
      have h3 : (0 : ℚ) ≤ 4 * (k : ℚ) + 7 := by nlinarith [h7q]
      have hA : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 3) :=
        mul_nonneg (mul_nonneg h0 h1) h2
      have h0' : (0 : ℚ) < (k : ℚ) := by nlinarith [h7q]
      have h1' : (0 : ℚ) < (k : ℚ) - 1 := by nlinarith [h7q]
      have h2' : (0 : ℚ) < 2 * (k : ℚ) - 3 := by nlinarith [h7q]
      have h3' : (0 : ℚ) < 4 * (k : ℚ) + 7 := by nlinarith [h7q]
      have hstrict : (0 : ℚ) < (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 3) * (4 * (k : ℚ) + 7) := by
        nlinarith [mul_pos (mul_pos (mul_pos h0' h1') h2') h3']
      linarith
    linarith

/-- 升格后的纤维下界：`39·|fiber3 r L| ≥ 10·C(L,5)`（`L ≥ 15`，`r ≤ 2`）。
严格强于 `fiber3_ge_quarter` 的 `1/4`。 -/
theorem fiber3_ge_ten_39ths (L : ℕ) (hL : 15 ≤ L) (r : ℕ) (hr : r ≤ 2) :
    (39 : ℚ) * ((fiber3 r L).card : ℚ) ≥ (10 : ℚ) * ((L.choose 5 : ℕ) : ℚ) := by
  classical
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl
  · rw [fiber3_card_zero]
    exact classA_ge_ten_39ths L hL
  · rw [fiber3_card_one]
    have hB := classB_ge_eleven_32ths L hL
    have hC0 : (0 : ℚ) ≤ ((L.choose 5 : ℕ) : ℚ) := Nat.cast_nonneg _
    nlinarith [hB, hC0]
  · rw [fiber3_card_two]
    have hC := classC_ge_eleven_32ths L hL
    have hC0 : (0 : ℚ) ≤ ((L.choose 5 : ℕ) : ℚ) := Nat.cast_nonneg _
    nlinarith [hC, hC0]

/-- 升格后的纤维下界的集合语言版本。 -/
theorem card_ge_ten_39ths (L : ℕ) (hL : 15 ≤ L) (r : ℕ) (hr : r ≤ 2) :
    39 * ((fiber3 r L).card : ℕ) ≥ 10 * L.choose 5 := by
  have h := fiber3_ge_ten_39ths L hL r hr
  exact_mod_cast h

/-- 余类 0 的严格上界：`16·|fiber3 0 L| < 5·C(L,5)`（`L ≥ 15`）。
这说明 `5/16` 是余类 0 密度的**上确界**，在任何有限 `L` 都取不到。 -/
theorem fiber3_zero_lt_five_sixteenths (L : ℕ) (hL : 15 ≤ L) :
    (16 : ℚ) * ((fiber3 0 L).card : ℚ) < (5 : ℚ) * ((L.choose 5 : ℕ) : ℚ) := by
  classical
  rw [fiber3_card_zero]
  exact classA_lt_five_sixteenths L hL


end

end Conjectures.Goldbach.RedTeamBMod3Kernel_aux

/-- 互异五幂短位移一阶矩所需的 mod-3 局部密度与位移像集的基数。

第一部分：对每个 `L ≥ 15`，从 `[1,L]` 中取五个互异指数，其 2 的幂和落在
任一模 3 余类中的五元子集个数不少于 `10·C(L,5)/39`。

第二部分：五元组的 2 的幂和两两不同，故位移像集的基数等于五元子集数。 -/
theorem Conjectures.Goldbach.RedTeamBMod3Kernel :
    (∀ L : ℕ, 15 ≤ L →
      let S : Finset (Finset ℕ) := (Finset.Icc 1 L).powersetCard 5
      let F : ℕ → Finset (Finset ℕ) :=
        fun r => S.filter (fun J => (∑ j ∈ J, 2 ^ j) % 3 = r % 3)
      ∀ r : ℕ, r ≤ 2 →
        39 * ((F r).card : ℚ) ≥ 10 * ((L.choose 5 : ℕ) : ℚ) ∧
        39 * (F r).card ≥ 10 * L.choose 5) ∧
    (∀ L : ℕ,
      let D : Finset ℕ :=
        ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2 ^ j)
      D.card = ((Finset.Icc 1 L).powersetCard 5).card) := by
  constructor
  · intro L hL
    dsimp only
    intro r hr
    change 39 * ((Conjectures.Goldbach.RedTeamBMod3Kernel_aux.fiber3 r L).card : ℚ) ≥
        10 * ((L.choose 5 : ℕ) : ℚ) ∧
      39 * (Conjectures.Goldbach.RedTeamBMod3Kernel_aux.fiber3 r L).card ≥ 10 * L.choose 5
    exact ⟨Conjectures.Goldbach.RedTeamBMod3Kernel_aux.fiber3_ge_ten_39ths L hL r hr,
      Conjectures.Goldbach.RedTeamBMod3Kernel_aux.card_ge_ten_39ths L hL r hr⟩
  · intro L
    dsimp only
    exact Conjectures.Goldbach.RedTeamBMod3Kernel_aux.card_image_powersetCard_five L

/-- 余类 0 的密度以 `5/16` 为上确界：对每个 `L ≥ 15`，落在余类 0 的五元子集
个数严格少于 `5·C(L,5)/16`。故 `5/16` 不是可取的统一下界。 -/
theorem Conjectures.Goldbach.RedTeamBMod3Kernel_five_sixteenths_is_supremum :
    ∀ L : ℕ, 15 ≤ L →
      (16 : ℚ) * ((Conjectures.Goldbach.RedTeamBMod3Kernel_aux.fiber3 0 L).card : ℚ) <
        5 * ((L.choose 5 : ℕ) : ℚ) :=
  Conjectures.Goldbach.RedTeamBMod3Kernel_aux.fiber3_zero_lt_five_sixteenths

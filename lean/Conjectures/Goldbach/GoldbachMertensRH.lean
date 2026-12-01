import Conjectures.Goldbach.GoldbachMertensBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ReflectedLowerTailDensity

/-!
# RH 路线：`|ψ(t) − t| ≤ c·√t·log²t` ⇒ Mertens-1 显式下界

把 `GoldbachMertensBridge` 里的抽象 `ε` 取成幂函数

    ε(t) = 64·c·t^(−1/4)

则 `ε(t)·t = 64c·t^(3/4) ≥ c·√t·log²t`（因为 `log²t ≤ 64·t^(1/4)`），正好覆盖 RH 型误差；
而三个尾积分全是 `t^(−5/4)` 型，可直接算出：

* `∫ ε/(t log²t) ≤ ∫ ε/t = 256c·x^(−1/4)`
* `(1/log x)·∫ ε/t ≤ 256c·x^(−1/4)/log x`
* `ε x/log x = 64c·x^(−1/4)/log x`

在 `x = e^100` 处合计约 `1.5×10⁻¹⁰ ≤ 5.1875×10⁻⁸`。
-/

open MeasureTheory Set
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.PNTMertens
open GoldbachMertensBridge

namespace GoldbachMertensRH

noncomputable section

/-! ## 1. 对数粗估 `log²t ≤ 64·t^(1/4)`（`t ≥ 1`） -/

theorem log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy.le]
    ring
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  have h3 : (0:ℝ) ≤ Real.sqrt y := Real.sqrt_nonneg y
  linarith

theorem log_le_eight_mul_rpow {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 8 * t ^ ((1:ℝ)/8) := by
  have ht0 : (0:ℝ) < t := by linarith
  have hq : (0:ℝ) < t ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos ht0 _
  have h1 : Real.log (t ^ ((1:ℝ)/4)) ≤ 2 * Real.sqrt (t ^ ((1:ℝ)/4)) :=
    log_le_two_mul_sqrt hq
  have h2 : Real.sqrt (t ^ ((1:ℝ)/4)) = t ^ ((1:ℝ)/8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    norm_num
  calc Real.log t = 4 * Real.log (t ^ ((1:ℝ)/4)) := by
        rw [Real.log_rpow ht0]; ring
    _ ≤ 4 * (2 * Real.sqrt (t ^ ((1:ℝ)/4))) := by linarith
    _ = 8 * t ^ ((1:ℝ)/8) := by rw [h2]; ring

theorem log_sq_le {t : ℝ} (ht : 1 ≤ t) : Real.log t ^ 2 ≤ 64 * t ^ ((1:ℝ)/4) := by
  have ht0 : (0:ℝ) < t := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have h8 : (0:ℝ) ≤ t ^ ((1:ℝ)/8) := (Real.rpow_pos_of_pos ht0 _).le
  have h := log_le_eight_mul_rpow ht
  have hsq : Real.log t ^ 2 ≤ (8 * t ^ ((1:ℝ)/8)) ^ 2 := by
    have hpos : (0:ℝ) ≤ 8 * t ^ ((1:ℝ)/8) := by positivity
    exact pow_le_pow_left₀ hlog h 2
  have h8sq : (8 * t ^ ((1:ℝ)/8)) ^ 2 = 64 * t ^ ((1:ℝ)/4) := by
    have hpow : (t ^ ((1:ℝ)/8)) ^ 2 = t ^ ((1:ℝ)/4) := by
      rw [← Real.rpow_natCast (t ^ ((1:ℝ)/8)) 2]
      rw [← Real.rpow_mul ht0.le]
      norm_num
    rw [mul_pow, hpow]
    ring
  rw [h8sq] at hsq
  exact hsq

/-! ## 2. 取 `ε(t) = 64c·t^(−1/4)` -/

/-- 覆盖 `c√t·log²t` 的幂函数形状。 -/
def eps (c t : ℝ) : ℝ := 64 * c * t ^ (-(1:ℝ)/4)

theorem eps_mul_self_ge {c t : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) :
    c * Real.sqrt t * Real.log t ^ 2 ≤ eps c t * t := by
  have ht0 : (0:ℝ) < t := by linarith
  have hlog : Real.log t ^ 2 ≤ 64 * t ^ ((1:ℝ)/4) := log_sq_le ht
  have hsqrt : Real.sqrt t = t ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow t
  have key : eps c t * t = 64 * c * t ^ ((3:ℝ)/4) := by
    unfold eps
    have hrw := Real.rpow_add ht0 (-(1:ℝ)/4) (1:ℝ)
    rw [Real.rpow_one] at hrw
    rw [show 64 * c * t ^ (-(1:ℝ)/4) * t = 64 * c * (t ^ (-(1:ℝ)/4) * t) by ring]
    rw [← hrw]
    norm_num
  rw [key]
  have hexp : Real.sqrt t * Real.log t ^ 2 ≤ 64 * t ^ ((3:ℝ)/4) := by
    rw [hsqrt]
    have h1 : t ^ ((1:ℝ)/2) * Real.log t ^ 2 ≤ t ^ ((1:ℝ)/2) * (64 * t ^ ((1:ℝ)/4)) := by
      have hpos : (0:ℝ) ≤ t ^ ((1:ℝ)/2) := (Real.rpow_pos_of_pos ht0 _).le
      exact mul_le_mul_of_nonneg_left hlog hpos
    have h2 : t ^ ((1:ℝ)/2) * (64 * t ^ ((1:ℝ)/4)) = 64 * t ^ ((3:ℝ)/4) := by
      have hrw2 := Real.rpow_add ht0 ((1:ℝ)/2) ((1:ℝ)/4)
      rw [show t ^ ((1:ℝ)/2) * (64 * t ^ ((1:ℝ)/4))
            = 64 * (t ^ ((1:ℝ)/2) * t ^ ((1:ℝ)/4)) by ring]
      rw [← hrw2]
      norm_num
    linarith
  calc c * Real.sqrt t * Real.log t ^ 2 = c * (Real.sqrt t * Real.log t ^ 2) := by ring
    _ ≤ c * (64 * t ^ ((3:ℝ)/4)) := by
        have := mul_le_mul_of_nonneg_left hexp hc
        ring_nf at this ⊢
        exact this
    _ = 64 * c * t ^ ((3:ℝ)/4) := by ring

/-! ## 3. 两个尾积分 -/

theorem eps_div_t_eq {c t : ℝ} (ht : 0 < t) : eps c t / t = 64 * c * t ^ (-(5:ℝ)/4) := by
  unfold eps
  have hrw := Real.rpow_sub ht (-(1:ℝ)/4) (1:ℝ)
  rw [Real.rpow_one] at hrw
  rw [mul_div_assoc, ← hrw]
  norm_num

/-- `1/(t·log²t) ≤ 1/t`（`t > e`）。 -/
theorem eps_div_t_log_le_eps_div_t {c t : ℝ} (hc : 0 ≤ c) (ht : Real.exp 1 < t) :
    eps c t / (t * Real.log t ^ 2) ≤ eps c t / t := by
  have ht0 : (0:ℝ) < t := by
    have := Real.exp_pos 1
    linarith
  have hlog1 : (1:ℝ) ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt ht)
    rw [Real.log_exp] at h
    exact h
  have hL2 : (1:ℝ) ≤ Real.log t ^ 2 := by nlinarith
  have hden : (0:ℝ) < t * Real.log t ^ 2 := by positivity
  have heps : 0 ≤ eps c t := by
    unfold eps
    exact mul_nonneg (mul_nonneg (by norm_num) hc) (Real.rpow_nonneg ht0.le _)
  rw [div_le_div_iff₀ hden ht0]
  have hbase : (0:ℝ) ≤ eps c t * t := by nlinarith [heps, ht0]
  calc eps c t * t = eps c t * t * 1 := by ring
    _ ≤ eps c t * t * (Real.log t ^ 2) := mul_le_mul_of_nonneg_left hL2 hbase
    _ = eps c t * (t * Real.log t ^ 2) := by ring

theorem integrableOn_eps_div_t {c x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => eps c t / t) (Set.Ioi x) := by
  have hbase : IntegrableOn (fun t : ℝ => 64 * c * t ^ (-(5:ℝ)/4)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(5:ℝ)/4) (by norm_num) hx).const_mul (64 * c)
  refine hbase.congr ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  exact (eps_div_t_eq (lt_trans hx ht)).symm

theorem integral_eps_div_t {c x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, eps c t / t = 256 * c * x ^ (-(1:ℝ)/4) := by
  have hcongr : ∫ t in Set.Ioi x, eps c t / t = ∫ t in Set.Ioi x, 64 * c * t ^ (-(5:ℝ)/4) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    exact eps_div_t_eq (lt_trans hx ht)
  rw [hcongr, MeasureTheory.integral_const_mul]
  -- ∫ t^(−5/4) = 4·x^(−1/4)
  have hval : ∫ t in Set.Ioi x, t ^ (-(5:ℝ)/4) = 4 * x ^ (-(1:ℝ)/4) := by
    rw [integral_Ioi_rpow_of_lt (a := -(5:ℝ)/4) (by norm_num) hx]
    have h1 : (-(5:ℝ)/4 + 1) = -(1:ℝ)/4 := by norm_num
    rw [h1]
    have hpos : x ^ (-(1:ℝ)/4) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    field_simp
  rw [hval]
  ring

theorem integrableOn_eps_div_t_log {c x : ℝ} (hc : 0 ≤ c) (hx : Real.exp 1 < x) :
    IntegrableOn (fun t : ℝ => eps c t / (t * Real.log t ^ 2)) (Set.Ioi x) := by
  have hx0 : (0:ℝ) < x := lt_trans (Real.exp_pos 1) hx
  have hmaj : IntegrableOn (fun t : ℝ => eps c t / t) (Set.Ioi x) := integrableOn_eps_div_t hx0
  refine Integrable.mono' hmaj ?_ ?_
  · have h1 : Measurable fun t : ℝ => eps c t := by
      unfold eps
      fun_prop
    have h2 : Measurable fun t : ℝ => t * Real.log t ^ 2 := by fun_prop
    exact (h1.div h2).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : Real.exp 1 < t := lt_trans hx ht
    have ht0 : (0:ℝ) < t := lt_trans (Real.exp_pos 1) ht1
    have hle := eps_div_t_log_le_eps_div_t (c := c) hc ht1
    have hnn : 0 ≤ eps c t / (t * Real.log t ^ 2) := by
      have heps : 0 ≤ eps c t := by
        unfold eps
        exact mul_nonneg (mul_nonneg (by norm_num) hc) (Real.rpow_nonneg ht0.le _)
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle

theorem integral_eps_div_t_log_le {c x : ℝ} (hc : 0 ≤ c) (hx : Real.exp 1 < x) :
    ∫ t in Set.Ioi x, eps c t / (t * Real.log t ^ 2) ≤ 256 * c * x ^ (-(1:ℝ)/4) := by
  have hx0 : (0:ℝ) < x := lt_trans (Real.exp_pos 1) hx
  have hle : ∫ t in Set.Ioi x, eps c t / (t * Real.log t ^ 2) ≤ ∫ t in Set.Ioi x, eps c t / t := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_eps_div_t_log hc hx)
      (integrableOn_eps_div_t hx0) measurableSet_Ioi ?_
    intro t ht
    exact eps_div_t_log_le_eps_div_t hc (lt_trans hx ht)
  rw [integral_eps_div_t hx0] at hle
  exact hle

/-! ## 4. 数值层：`e^(−L/4)` 压过 `L⁴`（`L ≥ 100`） -/

/-- `32L⁴ + 40L³ ≤ 5·e^(L/4)`（`L ≥ 100`）。

取 Taylor 单项 `e^(L/4) ≥ (L/4)^21/21!`，余下的 `72·4^21·21! ≤ 5·100^17` 是纯数值。 -/
theorem exp_quarter_bound {L : ℝ} (hL : 100 ≤ L) :
    32 * L ^ 4 + 40 * L ^ 3 ≤ 5 * Real.exp (L / 4) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have h21 : (L / 4) ^ 21 / (Nat.factorial 21 : ℝ) ≤ Real.exp (L / 4) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ L / 4) 22)
    refine Finset.single_le_sum (f := fun k : ℕ => (L / 4) ^ k / (Nat.factorial k : ℝ))
      (fun k _ => by positivity) ?_
    exact Finset.mem_range.mpr (by norm_num)
  have hMpos : (0 : ℝ) < (4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ) := by positivity
  have hmain : (32 * L + 40) * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ)) ≤ 5 * L ^ 18 := by
    have hnum : (72 : ℝ) * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ)) ≤ 5 * L ^ 17 := by
      have h1 : (72 : ℝ) * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ)) ≤ 5 * (100 : ℝ) ^ 17 := by
        norm_num
      have h2 : (5 : ℝ) * (100 : ℝ) ^ 17 ≤ 5 * L ^ 17 := by
        have h3 : (100 : ℝ) ^ 17 ≤ L ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
        nlinarith
      linarith
    have h72 : 32 * L + 40 ≤ 72 * L := by linarith
    calc (32 * L + 40) * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ))
        ≤ (72 * L) * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h72 hMpos.le
      _ = (72 * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ))) * L := by ring
      _ ≤ (5 * L ^ 17) * L := mul_le_mul_of_nonneg_right hnum hL0.le
      _ = 5 * L ^ 18 := by ring
  have hkey : (32 * L ^ 4 + 40 * L ^ 3) * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ))
      ≤ 5 * L ^ 21 := by
    calc (32 * L ^ 4 + 40 * L ^ 3) * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ))
        = ((32 * L + 40) * ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ))) * L ^ 3 := by ring
      _ ≤ (5 * L ^ 18) * L ^ 3 := mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = 5 * L ^ 21 := by ring
  have hfinal : 5 * L ^ 21 / ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ))
      = 5 * ((L / 4) ^ 21 / ((Nat.factorial 21 : ℕ) : ℝ)) := by
    rw [div_pow]
    field_simp
  calc 32 * L ^ 4 + 40 * L ^ 3
      ≤ 5 * L ^ 21 / ((4 : ℝ) ^ 21 * ((Nat.factorial 21 : ℕ) : ℝ)) := (le_div_iff₀ hMpos).mpr hkey
    _ = 5 * ((L / 4) ^ 21 / ((Nat.factorial 21 : ℕ) : ℝ)) := hfinal
    _ ≤ 5 * Real.exp (L / 4) := mul_le_mul_of_nonneg_left h21 (by norm_num)

/-- Mertens-1 显式下界的数值收尾（`L = log x > 100`，常数 `c` 只满足 `0 ≤ c ≤ 1/8`）：

`256c·e^(−L/4) + (1/L)·256c·e^(−L/4) + 64c·e^(−L/4)/L ≤ 1/(20L³) + 3/(16L⁴)`。 -/
theorem eta_bound_aux {L c : ℝ} (hL : 100 < L) (hc8 : c ≤ 1 / 8) :
    256 * c * Real.exp (-(L / 4)) + (1 / L) * (256 * c * Real.exp (-(L / 4)))
        + 64 * c * Real.exp (-(L / 4)) / L
      ≤ 1 / (20 * L ^ 3) + 3 / (16 * L ^ 4) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hL0
  set E : ℝ := Real.exp (-(L / 4)) with hE
  have hE0 : (0 : ℝ) < E := Real.exp_pos _
  have hc32 : 256 * c ≤ 32 := by linarith
  have hc320 : 320 * c ≤ 40 := by linarith
  have hexp : Real.exp (L / 4) * E = 1 := by
    rw [hE, ← Real.exp_add, show L / 4 + -(L / 4) = 0 by ring, Real.exp_zero]
  have hbound : 32 * E * L ^ 4 + 40 * E * L ^ 3 ≤ 5 := by
    have hq := exp_quarter_bound (le_of_lt hL)
    have h2 : (32 * L ^ 4 + 40 * L ^ 3) * E ≤ (5 * Real.exp (L / 4)) * E :=
      mul_le_mul_of_nonneg_right hq hE0.le
    have h5 : (5 * Real.exp (L / 4)) * E = 5 := by
      rw [mul_assoc, hexp, mul_one]
    have h3 : (32 * L ^ 4 + 40 * L ^ 3) * E ≤ 5 := by linarith
    calc 32 * E * L ^ 4 + 40 * E * L ^ 3 = (32 * L ^ 4 + 40 * L ^ 3) * E := by ring
      _ ≤ 5 := h3
  have hL4 : (0 : ℝ) < L ^ 4 := by positivity
  have e1 : (256 * c * E + (1 / L) * (256 * c * E) + 64 * c * E / L) * L ^ 4
      = 256 * c * E * L ^ 4 + 320 * c * E * L ^ 3 := by
    field_simp
    ring
  have hB : 1 / (20 * L ^ 3) + 3 / (16 * L ^ 4) = (L / 20 + 3 / 16) / L ^ 4 := by
    field_simp
  rw [hB, le_div_iff₀ hL4, e1]
  have h1 : 256 * c * E * L ^ 4 ≤ 32 * E * L ^ 4 := by
    calc 256 * c * E * L ^ 4 = (256 * c) * (E * L ^ 4) := by ring
      _ ≤ 32 * (E * L ^ 4) := mul_le_mul_of_nonneg_right hc32 (by positivity)
      _ = 32 * E * L ^ 4 := by ring
  have h2' : 320 * c * E * L ^ 3 ≤ 40 * E * L ^ 3 := by
    calc 320 * c * E * L ^ 3 = (320 * c) * (E * L ^ 3) := by ring
      _ ≤ 40 * (E * L ^ 3) := mul_le_mul_of_nonneg_right hc320 (by positivity)
      _ = 40 * E * L ^ 3 := by ring
  linarith [h1, h2', hbound]

/-- `hη`（`x` 版本）：三个尾积分之和 ≤ `1/(20L³) + 3/(16L⁴)`，`L = log x > 100`。 -/
theorem eta_bound {x c : ℝ} (hc8 : c ≤ 1 / 8) (hx : Real.exp 100 < x) :
    256 * c * x ^ (-(1 : ℝ) / 4) + (1 / Real.log x) * (256 * c * x ^ (-(1 : ℝ) / 4))
        + 64 * c * x ^ (-(1 : ℝ) / 4) / Real.log x
      ≤ 1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4) := by
  have hx0 : (0 : ℝ) < x := lt_trans (Real.exp_pos 100) hx
  have hlog : (100 : ℝ) < Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos 100) hx
    rwa [Real.log_exp] at h
  have hrpow : x ^ (-(1 : ℝ) / 4) = Real.exp (-(Real.log x / 4)) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  rw [hrpow]
  exact eta_bound_aux hlog hc8

/-- `hη` 的具体版本：`c = 1/(8π)`。 -/
theorem eta_bound_pi {x : ℝ} (hx : Real.exp 100 < x) :
    256 * (1 / (8 * Real.pi)) * x ^ (-(1 : ℝ) / 4)
        + (1 / Real.log x) * (256 * (1 / (8 * Real.pi)) * x ^ (-(1 : ℝ) / 4))
        + 64 * (1 / (8 * Real.pi)) * x ^ (-(1 : ℝ) / 4) / Real.log x
      ≤ 1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4) := by
  refine eta_bound ?_ hx
  refine one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) ?_
  nlinarith [Real.pi_gt_three]

/-! ## 5. `hψ`：RH ⇒ Schoenfeld 显式误差 ⇒ `ε = 64c·t^(−1/4)` 形状 -/

/-- Mathlib 的 `RiemannHypothesis`（非平凡零点 `re = 1/2`）⇒ Schoenfeld 需要的半平面形式。 -/
theorem halfPlane_of_RH (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne hz
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre : s.re = -(2 * ((n : ℝ) + 1)) := by
      have hs' : s = (((-2 * ((n : ℝ) + 1)) : ℝ) : ℂ) := by
        rw [hn]
        push_cast
        ring
      rw [hs', Complex.ofReal_re]
      ring
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h1 : s.re = 1 / 2 := hRH s hz htriv hne
  linarith

/-- Schoenfeld 的 ψ 显式误差（RH 条件下，`x ≥ 73.2`）：`|ψS x − x| ≤ √x·log²x/(8π)`。 -/
theorem psiS_abs_sub_le_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : (73.2 : ℝ) ≤ x) :
    |psiS x - x| ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
  have h := Conjectures.Goldbach.RhSchoenfeldPsi (halfPlane_of_RH hRH) x hx
  have h1 : psiS x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
    rw [psiS_eq]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn hnot
      simp only [Finset.mem_Icc] at hn hnot
      have hn0 : n = 0 := by
        by_contra hne
        exact hnot ⟨Nat.one_le_iff_ne_zero.mpr hne, hn.2⟩
      subst hn0
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (not_isPrimePow_zero (R := ℕ))
  rw [h1]
  exact h

/-- `hψ`：RH ⇒ `|ψS t − t| ≤ ε(t)·t`（`ε = eps (1/(8π))`），只要 `t ≥ x > e^100`。 -/
theorem psiS_error_le_eps (hRH : RiemannHypothesis) {x : ℝ} (hx : Real.exp 100 < x) :
    ∀ t : ℝ, x ≤ t → |psiS t - t| ≤ eps (1 / (8 * Real.pi)) t * t := by
  intro t hxt
  have ht73 : (73.2 : ℝ) ≤ t := by
    have h1 : (73.2 : ℝ) ≤ Real.exp 100 := by
      have := Real.add_one_le_exp (100 : ℝ)
      linarith
    linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hb := psiS_abs_sub_le_of_RH hRH ht73
  have hc : (0 : ℝ) ≤ 1 / (8 * Real.pi) := by positivity
  have hge : (1 / (8 * Real.pi)) * Real.sqrt t * Real.log t ^ 2 ≤ eps (1 / (8 * Real.pi)) t * t :=
    eps_mul_self_ge hc ht1
  calc |psiS t - t| ≤ Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) := hb
    _ = (1 / (8 * Real.pi)) * Real.sqrt t * Real.log t ^ 2 := by ring
    _ ≤ eps (1 / (8 * Real.pi)) t * t := hge

/-! ## 6. 组装：RH ⇒ `s6_mertens_sharp`（`Taska…lean` 的原句，常数一字不动） -/

/-- **Mertens-1 显式下界（RH 条件下）**：`x > e^100` 时
`log log x + γ_EM − (1/(20log³x) + 3/(16log⁴x)) ≤ −∑_{p≤x} log(1 − 1/p)`。

Mertens 常数的求值 `γ = γ_EM` 直接用已验证模块的 `γ.eq_eulerMascheroni`。 -/
theorem mertens_sharp_of_RH (hRH : RiemannHypothesis) (x : ℝ) (hx : Real.exp 100 < x) :
    Real.log (Real.log x) + Real.eulerMascheroniConstant
        - ((1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4))
      ≤ -∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
  have hx0 : (0 : ℝ) < x := lt_trans (Real.exp_pos 100) hx
  have hxe1 : Real.exp 1 < x := by
    have h := Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 100)
    linarith
  have hc : (0 : ℝ) ≤ 1 / (8 * Real.pi) := by positivity
  refine mertens_sharp_of_psi_error (ε := eps (1 / (8 * Real.pi))) hx
    GoldbachMertensSource.γ.eq_eulerMascheroni
    (psiS_error_le_eps hRH hx) (integrableOn_eps_div_t (c := 1 / (8 * Real.pi)) hx0)
    (integrableOn_eps_div_t_log (c := 1 / (8 * Real.pi)) hc hxe1) ?_
  have hintlog := integral_eps_div_t_log_le (c := 1 / (8 * Real.pi)) hc hxe1
  have hint := integral_eps_div_t (c := 1 / (8 * Real.pi)) hx0
  have hnum := eta_bound_pi hx
  simp only [eps] at hintlog hint hnum ⊢
  rw [hint]
  linarith

end
end GoldbachMertensRH

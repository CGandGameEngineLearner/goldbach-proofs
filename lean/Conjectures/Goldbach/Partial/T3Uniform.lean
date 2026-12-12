/-
  Conjectures/Goldbach/TypeII/T3Uniform.lean
  =========================================

  `t3` 字段（`Merged.lean:25854`，`TotalT3Bound = PropD_concrete`）的**量词解剖**。

  ## 本文件真证了什么

  1. `t3Inner` / `t3Core`：把 `T3_sparse` 写成 `Σ_k F k * core k` 的**线性形式**（核与 `F` 解耦）；
  2. `T3_sparse_eq_sum_core`：`T3_sparse = Σ_{k∈(x,2x]} F k · core k`（纯改写，`ring`）；
  3. **`t3_uniform_iff_abs_sum`（主定理）**：
     `t3` 的常数 `CD` 不依赖 `F`，而 `F` 只受 `|F| ≤ 1` 约束 ⇒ 对 `F` 一致 ⇔ 核的 **ℓ¹ 绝对和**受控：
     `(∀ F, (∀ n, |F n| ≤ 1) → |T3_sparse …| ≤ B) ↔ Σ_k |core k| ≤ B`。
     证明只用两半：`⇐` 三角不等式；`⇒` 取 `F = sign(core)`（该 `F` 逐点 `|F| ≤ 1`），
     此时 `Σ F k · core k = Σ |core k|`。
  4. `t3_field_iff_abs_sum`：把 (3) 换到 `T3n` 上（用 `T3n = T3_sparse`，`1 ≤ V`）。

  ## 为什么这条重要（判定，2026-12）

  `t3` 的量词是 `∀ x Z U V F`（`F` 在 `CD` 之后）⇒ 它要求的**不是**论文 `prop:D`
  （那是特定的 `Q_Y − Q_Y^maj`，单点对象），而是「核的 ℓ¹ 绝对和控制」。
  取 `(Z,U,V) = (0,0,1)`、`|F| ≤ 1`：`1 ≤ V` 使主项支恒 0，`siftedR 0 ≡ 1`，且可证
  `core k = Λ k − log k`（见 `DECOMP-T3.md` §4 的推导），于是
  `Σ_{x<k≤2x} |core k| ≥ log x · #{k∈(x,2x] : Λ k = 0} ≫ x log x`，
  对任何 `A ≥ 1` 都违反 `≤ CD·x·(log x)^{-A}`。
  **结论：`t3` 按现形是假命题**（不是"难"，是"假"），必须先改形（见 `DECOMP-T3.md` §5）。

  **无占位符、无公理声明。**
-/
import Conjectures.Goldbach.TypeII.SparseMajor

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.TypeII

noncomputable section

open Conjectures.Goldbach.LiouvilleShiftedPrimes_aux (cV)

/-- 稀疏支的内层 `d`-和：`Σ_{d|k, U<d, V<k/d, d∈I U Z x} μ(d)·c_V(k/d)`。 -/
def t3Inner (x Z U V : ℕ) (k : ℕ) : ℝ :=
  ∑ d ∈ (k.divisors.filter (fun d => U < d ∧ V < k / d)).filter
      (fun d => d ∈ I U Z x),
    (ArithmeticFunction.moebius d : ℝ) * cV V (k / d)

/-- 把 `F` 剥离后的核：`T3_sparse = Σ_k F k · t3Core k`。 -/
def t3Core (x Z U V : ℕ) (k : ℕ) : ℝ := siftedR Z k * t3Inner x Z U V k

/-- `T3_sparse` 的线性形式（核与 `F` 解耦）。 -/
theorem T3_sparse_eq_sum_core (x Z U V : ℕ) (F : ℕ → ℝ) :
    T3_sparse x Z U V F = ∑ k ∈ Finset.Ioc x (2 * x), F k * t3Core x Z U V k := by
  unfold T3_sparse t3Core t3Inner
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **`F` 一致化 ⇔ 核的 ℓ¹ 绝对和**（`t3` 的量词解剖主定理）。 -/
theorem t3_uniform_iff_abs_sum (x Z U V : ℕ) (B : ℝ) :
    (∀ F : ℕ → ℝ, (∀ n, |F n| ≤ 1) → |T3_sparse x Z U V F| ≤ B) ↔
      ∑ k ∈ Finset.Ioc x (2 * x), |t3Core x Z U V k| ≤ B := by
  constructor
  · intro h
    have hsign : ∀ n, |(if t3Core x Z U V n < 0 then (-1 : ℝ) else 1)| ≤ 1 := by
      intro n
      split_ifs <;> norm_num
    have hval : (∑ k ∈ Finset.Ioc x (2 * x),
          (if t3Core x Z U V k < 0 then (-1 : ℝ) else 1) * t3Core x Z U V k)
        = ∑ k ∈ Finset.Ioc x (2 * x), |t3Core x Z U V k| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hneg
      · rw [abs_of_neg hneg]; ring
      · have hnn : 0 ≤ t3Core x Z U V k := le_of_not_gt hneg
        rw [abs_of_nonneg hnn]; ring
    have hmain := h (fun n => if t3Core x Z U V n < 0 then (-1 : ℝ) else 1) hsign
    rw [T3_sparse_eq_sum_core, hval,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)] at hmain
    exact hmain
  · intro h F hF
    rw [T3_sparse_eq_sum_core]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ h)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    calc |F k| * |t3Core x Z U V k| ≤ 1 * |t3Core x Z U V k| :=
          mul_le_mul_of_nonneg_right (hF k) (abs_nonneg _)
      _ = |t3Core x Z U V k| := one_mul _

/-- 换到 `T3n` 上（`1 ≤ V` 时 `T3n = T3_sparse`；即 `t3` 字段的实际对象）。 -/
theorem t3_field_iff_abs_sum (x Z U V : ℕ) (hV : 1 ≤ V) (B : ℝ) :
    (∀ F : ℕ → ℝ, (∀ n, |F n| ≤ 1) → |T3n x Z U V F| ≤ B) ↔
      ∑ k ∈ Finset.Ioc x (2 * x), |t3Core x Z U V k| ≤ B := by
  have hsp : ∀ F : ℕ → ℝ, T3n x Z U V F = T3_sparse x Z U V F :=
    fun F => T3n_eq_T3_sparse hV F
  simp only [hsp]
  exact t3_uniform_iff_abs_sum x Z U V B

end

end Conjectures.Goldbach.TypeII
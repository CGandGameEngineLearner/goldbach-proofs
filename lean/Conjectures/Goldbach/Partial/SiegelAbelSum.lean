/-
  Conjectures/Goldbach/TypeII/SiegelAbelSum.lean
  ==============================================
  (a) 部分和界：非主特征的部分和有绝对常数 × 模数 的界。

  对 `χ : DirichletCharacter ℂ q`、`χ ≠ 1`、`q ≠ 0`：
    ‖Σ_{n<N} χ n‖ ≤ q        （对**任意** N，不需要原始性）
  —— 这正是 Abel 分部求和需要的料，且对 `χ₀χ`（可能非原始、模数 `q₀q`）同样成立。

  路线（与 `siegel-abel-shape.md` 一致）：
    1. `ZMod` 上的和 = `range q` 上的和（`Finset.sum_bij` + `ZMod.natCast_zmod_val`）；
    2. 一个整周期的和 = 0（`MulChar.sum_eq_zero_of_ne_one`）；
    3. 部分和以 `q` 为周期（移位一周期是置换 `ZMod.addRight`）；
    4. `N` 归约到 `N % q`，再用 `norm_le_one` 得 `≤ q · 1`。
-/
import Mathlib

open Finset
open scoped BigOperators

namespace SiegelAbel

noncomputable section

variable {q : ℕ}

/-! ## 1. `ZMod` 的和 ↔ `range q` 的和 -/

lemma sum_univ_eq_sum_range {M : Type*} [AddCommMonoid M] [NeZero q]
    (g : ZMod q → M) :
    (∑ a : ZMod q, g a) = ∑ n ∈ range q, g ((n : ℕ) : ZMod q) := by
  refine Finset.sum_bij (fun (a : ZMod q) (_ : a ∈ (univ : Finset (ZMod q))) => a.val)
    ?_ ?_ ?_ ?_
  · intro a _
    exact mem_range.mpr (ZMod.val_lt a)
  · intro a₁ _ a₂ _ h
    exact ZMod.val_injective q h
  · intro b hb
    refine ⟨(b : ZMod q), mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hb)]
  · intro a _
    rw [ZMod.natCast_zmod_val]

/-! ## 2. 周期性与整周期零和 -/

lemma char_period (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (((n + q : ℕ) : ZMod q)) = χ ((n : ℕ) : ZMod q) := by
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

lemma sum_range_char_eq_zero [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∑ n ∈ range q, χ ((n : ℕ) : ZMod q) = 0 := by
  rw [← sum_univ_eq_sum_range (fun a : ZMod q => χ a)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-! ## 3. 移位一周期 = 置换 -/

lemma sum_range_shift_period [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ n ∈ range q, χ (((N + n : ℕ) : ZMod q))
      = ∑ n ∈ range q, χ ((n : ℕ) : ZMod q) := by
  have h1 : (∑ n ∈ range q, χ (((N + n : ℕ) : ZMod q)))
      = ∑ a : ZMod q, χ (a + ((N : ℕ) : ZMod q)) := by
    rw [sum_univ_eq_sum_range (fun a : ZMod q => χ (a + ((N : ℕ) : ZMod q)))]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_add, add_comm]
  have h2 : (∑ a : ZMod q, χ (a + ((N : ℕ) : ZMod q))) = ∑ a : ZMod q, χ a :=
    Equiv.sum_comp (Equiv.addRight ((N : ℕ) : ZMod q)) χ
  rw [h1, h2, sum_univ_eq_sum_range (fun a : ZMod q => χ a)]

/-! ## 4. 部分和的周期性 -/

lemma partial_sum_period [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ∑ n ∈ range (N + q), χ ((n : ℕ) : ZMod q)
      = ∑ n ∈ range N, χ ((n : ℕ) : ZMod q) := by
  rw [sum_range_add]
  have h := sum_range_shift_period χ N
  have h0 := sum_range_char_eq_zero χ hχ
  rw [h, h0, add_zero]

/-- `Σ_{n<N}` 只依赖 `N % q`。 -/
lemma partial_sum_mod [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ∑ n ∈ range N, χ ((n : ℕ) : ZMod q)
      = ∑ n ∈ range (N % q), χ ((n : ℕ) : ZMod q) := by
  have key : ∀ k r : ℕ,
      ∑ n ∈ range (q * k + r), χ ((n : ℕ) : ZMod q)
        = ∑ n ∈ range r, χ ((n : ℕ) : ZMod q) := by
    intro k
    induction k with
    | zero =>
      intro r
      simp
    | succ k ih =>
      intro r
      have hrw : q * (k + 1) + r = (q * k + r) + q := by ring
      rw [hrw, partial_sum_period χ hχ (q * k + r), ih r]
  have hN : q * (N / q) + N % q = N := Nat.div_add_mod N q
  calc ∑ n ∈ range N, χ ((n : ℕ) : ZMod q)
      = ∑ n ∈ range (q * (N / q) + N % q), χ ((n : ℕ) : ZMod q) := by rw [hN]
    _ = ∑ n ∈ range (N % q), χ ((n : ℕ) : ZMod q) := key (N / q) (N % q)

/-! ## 5. 落点 -/

/-- **Abl 的料**：`χ ≠ 1` 时 `‖Σ_{n<N} χ n‖ ≤ q`（任意 `N`、任意模数，**不需要原始性**）。 -/
theorem norm_partial_sum_le [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ ((n : ℕ) : ZMod q)‖ ≤ (q : ℝ) := by
  rw [partial_sum_mod χ hχ N]
  calc ‖∑ n ∈ range (N % q), χ ((n : ℕ) : ZMod q)‖
      ≤ ∑ n ∈ range (N % q), ‖χ ((n : ℕ) : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ range (N % q), (1 : ℝ) :=
        sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ _
    _ = ((N % q : ℕ) : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        have h := Nat.mod_lt N (NeZero.pos q)
        exact_mod_cast h.le

end

end SiegelAbel
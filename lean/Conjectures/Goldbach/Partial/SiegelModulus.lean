/-
  Conjectures/Goldbach/TypeII/SiegelModulus.lean
  ==============================================
  模数统一：把 `χ₀`（模 `q₀`）与 `χ`（模 `q`）提升到公共模数 `q₀q`，再做逐点乘法。
  这是四因子支 `F = ζ·L(χ₀)·L(χ)·L(χ₀χ)` 的**第一步**：`χ₀χ` 必须是一个模 `q₀q`
  的 `DirichletCharacter`，`zetaMul` 的正性与二重极点的排除都建立在它上面。

  **关键事实（不是恒等式，别再想当然）**：
  `changeLevel hm χ` 的定义是 `χ ∘ unitsMap`，因此
    - 单位处：`changeLevel hm χ a = χ (ZMod.cast a)`（`changeLevel_eq_cast_of_dvd`）；
    - 非单位处：一律 `0`（`MulChar.map_nonunit`）。
  所以在**非互素**的 `k` 上 `changeLevel hm χ k ≠ χ k`（右式可能非零）。逐点乘积
  `(χ₀χ)(k) = χ₀(k)·χ(k)` 仍然成立，但两支要分开证：非单位支靠"总有一个因子为 0"。
-/
import Mathlib

namespace SiegelModulus

variable {q₀ q : ℕ}

/-- 提升在**单位**处等于原特征（`ℕ` 侧，用 `ZMod.cast_natCast`）。 -/
lemma changeLevel_apply_nat_of_isUnit {n m : ℕ} (hm : n ∣ m) (χ : DirichletCharacter ℂ n)
    {k : ℕ} (hk : IsUnit ((k : ℕ) : ZMod m)) :
    (DirichletCharacter.changeLevel hm χ) ((k : ℕ) : ZMod m) = χ ((k : ℕ) : ZMod n) := by
  rw [← hk.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd χ hm hk.unit, hk.unit_spec,
    ZMod.cast_natCast hm]

/-- 跨模数逐点乘法：公共模数 `q₀q` 上 `χ₀χ` 在自然数处等于两特征逐点相乘。 -/
lemma changeLevel_mul_apply_nat (hm₁ : q₀ ∣ q₀ * q) (hm₂ : q ∣ q₀ * q)
    (χ₀ : DirichletCharacter ℂ q₀) (χ : DirichletCharacter ℂ q) (k : ℕ) :
    ((DirichletCharacter.changeLevel hm₁ χ₀) * (DirichletCharacter.changeLevel hm₂ χ))
        ((k : ℕ) : ZMod (q₀ * q))
      = χ₀ ((k : ℕ) : ZMod q₀) * χ ((k : ℕ) : ZMod q) := by
  by_cases hk : IsUnit ((k : ℕ) : ZMod (q₀ * q))
  · rw [MulChar.mul_apply, changeLevel_apply_nat_of_isUnit hm₁ χ₀ hk,
      changeLevel_apply_nat_of_isUnit hm₂ χ hk]
  · rw [MulChar.map_nonunit _ hk]
    have hnc : ¬ (k.Coprime q₀ ∧ k.Coprime q) :=
      (Nat.coprime_mul_iff_right (k := k) (m := q₀) (n := q)).not.mp (by
        rwa [ZMod.isUnit_iff_coprime] at hk)
    rcases not_and_or.mp hnc with h | h
    · have : ¬ IsUnit ((k : ℕ) : ZMod q₀) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ this, zero_mul]
    · have : ¬ IsUnit ((k : ℕ) : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ this, mul_zero]

/-- 提升保持"平方等于 1"（局部系数非负的先决条件之一）。 -/
lemma changeLevel_sq {n m : ℕ} (hm : n ∣ m) (χ : DirichletCharacter ℂ n) (hχ : χ ^ 2 = 1) :
    (DirichletCharacter.changeLevel hm χ) ^ 2 = 1 := by
  refine MulChar.ext fun a => ?_
  have hb : IsUnit (ZMod.cast (↑a : ZMod m) : ZMod n) := by
    have := (ZMod.unitsMap hm a).isUnit
    rwa [ZMod.unitsMap_val] at this
  have hψ : (DirichletCharacter.changeLevel hm χ) (↑a : ZMod m) = χ (ZMod.cast (↑a : ZMod m)) :=
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ hm a
  have key : χ (ZMod.cast (↑a : ZMod m)) * χ (ZMod.cast (↑a : ZMod m)) = 1 := by
    have := congrArg (fun ψ : DirichletCharacter ℂ n => ψ (ZMod.cast (↑a : ZMod m) : ZMod n)) hχ
    simpa [pow_two, MulChar.mul_apply, MulChar.one_apply, hb] using this
  rw [pow_two, MulChar.mul_apply, hψ]
  simpa using key

/-- 公共模数上乘积仍满足"平方等于 1"——`zetaMul_nonneg` 的直接输入。 -/
lemma changeLevel_mul_sq (hm₁ : q₀ ∣ q₀ * q) (hm₂ : q ∣ q₀ * q)
    (χ₀ : DirichletCharacter ℂ q₀) (χ : DirichletCharacter ℂ q)
    (hχ₀ : χ₀ ^ 2 = 1) (hχ : χ ^ 2 = 1) :
    ((DirichletCharacter.changeLevel hm₁ χ₀) * (DirichletCharacter.changeLevel hm₂ χ)) ^ 2
      = 1 := by
  rw [mul_pow, changeLevel_sq hm₁ χ₀ hχ₀, changeLevel_sq hm₂ χ hχ, one_mul]

/-- **模数统一的落点**：`χ₀χ = 1`（公共模数 `q₀q` 上）当且仅当 `χ` 的提升等于 `χ₀` 的提升。
    右式就是"`χ` 与 `χ₀` 不是同一个特征"的**可用形式**——不同模数的特征不能直接比较，
    必须比较它们在公共模数上的提升。同乘 `χ₀` 即可，不需要 `unitsMap` 满射。 -/
theorem changeLevel_mul_eq_one_iff (hm₁ : q₀ ∣ q₀ * q) (hm₂ : q ∣ q₀ * q)
    (χ₀ : DirichletCharacter ℂ q₀) (χ : DirichletCharacter ℂ q) (hχ₀ : χ₀ ^ 2 = 1) :
    (DirichletCharacter.changeLevel hm₁ χ₀) * (DirichletCharacter.changeLevel hm₂ χ) = 1
      ↔ DirichletCharacter.changeLevel hm₂ χ = DirichletCharacter.changeLevel hm₁ χ₀ := by
  have hsq : (DirichletCharacter.changeLevel hm₁ χ₀)
      * (DirichletCharacter.changeLevel hm₁ χ₀) = 1 := by
    have := changeLevel_sq hm₁ χ₀ hχ₀
    rwa [pow_two] at this
  constructor
  · intro h
    calc DirichletCharacter.changeLevel hm₂ χ
        = 1 * DirichletCharacter.changeLevel hm₂ χ := (one_mul _).symm
      _ = ((DirichletCharacter.changeLevel hm₁ χ₀)
            * (DirichletCharacter.changeLevel hm₁ χ₀))
            * DirichletCharacter.changeLevel hm₂ χ := by rw [hsq]
      _ = DirichletCharacter.changeLevel hm₁ χ₀
            * (DirichletCharacter.changeLevel hm₁ χ₀
              * DirichletCharacter.changeLevel hm₂ χ) := mul_assoc _ _ _
      _ = DirichletCharacter.changeLevel hm₁ χ₀ * 1 := by rw [h]
      _ = DirichletCharacter.changeLevel hm₁ χ₀ := mul_one _
  · intro h
    rw [h]
    exact hsq

/-- 四因子支要的"非平凡"形式：`χ` 的提升与 `χ₀` 不同 ⇒ `χ₀χ ≠ 1`（否则二重极点回来）。 -/
theorem changeLevel_mul_ne_one (hm₁ : q₀ ∣ q₀ * q) (hm₂ : q ∣ q₀ * q)
    (χ₀ : DirichletCharacter ℂ q₀) (χ : DirichletCharacter ℂ q) (hχ₀ : χ₀ ^ 2 = 1)
    (hne : DirichletCharacter.changeLevel hm₂ χ ≠ DirichletCharacter.changeLevel hm₁ χ₀) :
    (DirichletCharacter.changeLevel hm₁ χ₀) * (DirichletCharacter.changeLevel hm₂ χ) ≠ 1 := by
  intro h
  exact hne ((changeLevel_mul_eq_one_iff hm₁ hm₂ χ₀ χ hχ₀).mp h)

end SiegelModulus
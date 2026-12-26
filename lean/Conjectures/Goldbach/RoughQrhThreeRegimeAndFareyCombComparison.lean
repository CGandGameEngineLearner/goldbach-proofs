import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.RoughQrhThreeRegimeAndFareyCombComparison : (by
  classical
  let alphaExc : ℝ → ℝ := fun Θ =>
    if Θ ≤ (11 : ℝ) / 20 then 2 * Θ - 1 / 2
    else if Θ ≤ (3 : ℝ) / 5 then (3 : ℝ) / 5
    else Θ
  exact
    (alphaExc (1 / 2) = 1 / 2 ∧ alphaExc ((11 : ℝ) / 20) = (3 : ℝ) / 5 ∧
      alphaExc ((3 : ℝ) / 5) = (3 : ℝ) / 5 ∧
      ∀ Θ : ℝ, (1 : ℝ) / 2 ≤ Θ → Θ < 1 →
        (1 : ℝ) / 2 ≤ alphaExc Θ ∧ alphaExc Θ < 1 ∧ Θ * alphaExc Θ < Θ) ∧
    (∀ Θ : ℝ, (1 : ℝ) / 2 < Θ → Θ < 1 →
      Θ * alphaExc Θ < ((5 : ℝ) / 2) * Θ - 1) ∧
    (∀ Θ : ℝ, (1 : ℝ) / 2 ≤ Θ → Θ < 1 →
      alphaExc Θ ≤ 2 * Θ - 1 / 2 ∧
      ((11 : ℝ) / 20 < Θ → alphaExc Θ < 2 * Θ - 1 / 2)) ∧
    (∀ (Θ N H B L : ℝ), (1 : ℝ) / 2 ≤ Θ → Θ < 1 → 1 ≤ N → 1 ≤ H → 0 < B → 0 < L →
      1 / (2 * B) ≤ H → H ≤ N ^ Θ →
      (1 / (2 * B)) * L ^ 2 ≤ 2 * N ^ (2 * Θ) * B * L ^ 2 ∧ 2 * Θ - 1 < Θ) ∧
    (∀ (d A B : ℝ), 1 ≤ d → 1 ≤ A → A ≤ B →
      ∫ t in A..B, (Real.log (d * t)) ^ 2 / (t ^ 2) ≤
        ((Real.log (d * A)) ^ 2 + 2 * Real.log (d * A) + 2) / A)) := by
  let α : ℝ → ℝ := fun θ =>
    if θ ≤ (11 : ℝ) / 20 then 2 * θ - 1 / 2
    else if θ ≤ (3 : ℝ) / 5 then (3 : ℝ) / 5
    else θ
  have cap (θ : ℝ) (h : (1 : ℝ) / 2 ≤ θ) :
      α θ ≤ 2 * θ - 1 / 2 ∧ (11 / 20 < θ → α θ < 2 * θ - 1 / 2) := by
    dsimp only [α]
    split_ifs <;> constructor <;> intros <;> linarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change α (1 / 2) = 1 / 2
    norm_num [α]
  · change α (11 / 20) = 3 / 5
    norm_num [α]
  · change α (3 / 5) = 3 / 5
    norm_num [α]
  · intro θ h g
    have bounds : 1 / 2 ≤ α θ ∧ α θ < 1 := by
      dsimp only [α]
      split_ifs <;> constructor <;> linarith
    exact ⟨bounds.1, bounds.2, mul_lt_of_lt_one_right (by linarith : 0 < θ) bounds.2⟩
  · intro θ h g
    have hh := mul_le_mul_of_nonneg_left (cap θ h.le).1 (by linarith : 0 ≤ θ)
    exact lt_of_le_of_lt hh (by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr g)])
  · exact fun θ h _ => cap θ h
  · intro Θ N H B L _ hΘ hN _ hB _ hBH hHN
    have hn : 0 ≤ N := by linarith
    have hb : 0 < 2 * B := by positivity
    have h : 1 / (2 * B) ≤ N ^ Θ := hBH.trans hHN
    have h1 : 1 ≤ N ^ Θ * (2 * B) := (div_le_iff₀ hb).mp h
    refine ⟨mul_le_mul_of_nonneg_right (h.trans ?_) (sq_nonneg L), by linarith⟩
    calc
      N ^ Θ = 1 * N ^ Θ := (one_mul _).symm
      _ ≤ N ^ Θ * (2 * B) * N ^ Θ :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn Θ)
      _ = 2 * N ^ (2 * Θ) * B := by
        rw [two_mul Θ, Real.rpow_add (by linarith : 0 < N)]
        ring
  · intro d A B hd hA hAB
    have hd0 : 0 < d := by linarith
    have hB0 : 0 < B := by linarith
    have hpos : ∀ x ∈ Set.uIcc A B, 0 < x := by
      rw [Set.uIcc_of_le hAB]
      exact fun x hx => lt_of_lt_of_le (by linarith : 0 < A) hx.1
    let F := fun x : ℝ => -((Real.log (d*x) ^ 2 + 2 * Real.log (d*x) + 2) / x)
    have hder : ∀ x ∈ Set.uIcc A B, HasDerivAt F (Real.log (d*x) ^ 2 / x ^ 2) x := by
      intro x hx
      have hx0 := hpos x hx
      have hl := ((hasDerivAt_id' x).const_mul d).log (mul_pos hd0 hx0).ne'
      have hn := ((hl.pow 2).add (hl.const_mul 2)).add_const 2
      refine (hn.fun_div (hasDerivAt_id' x) hx0.ne').neg.congr_deriv ?_
      simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      field_simp
      <;> ring
    have hcont : ContinuousOn (fun x => Real.log (d*x) ^ 2 / x ^ 2) (Set.uIcc A B) := by
      intro x hx
      have hx0 := hpos x hx
      have hl : ContinuousAt (fun y : ℝ => Real.log (d*y)) x :=
        (continuousAt_const.mul continuousAt_id).log (mul_pos hd0 hx0).ne'
      exact ((hl.pow 2).div (continuousAt_id.pow 2) (pow_ne_zero 2 hx0.ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    have hnn : 0 ≤ (Real.log (d*B) ^ 2 + 2 * Real.log (d*B) + 2) / B :=
      div_nonneg (by nlinarith [sq_nonneg (Real.log (d*B) + 1)]) hB0.le
    dsimp only [F]
    linarith only [hnn]

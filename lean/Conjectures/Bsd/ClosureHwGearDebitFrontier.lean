import Mathlib
import Conjectures.Bsd.ClosureHwEpsilonDebitRushCharge

/- Debit-constant frontier for arbitrary gear in the scalar bound
behind `ClutchGameSupply`: the debit constant is at most
`m ^ 2 / (1000000 * ε)` for every gear, at most
`max r m ^ 2 / (1000000 * ε)`, and of that order when `r ≤ m`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwGearDebitFrontierAux

lemma div_le_of_sq_le {a b ε : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
    (h : a ≤ b) :
    a ^ 2 / (1000000 * ε) ≤ b ^ 2 / (1000000 * ε) := by
  have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha h 2
  calc a ^ 2 / (1000000 * ε)
      = a ^ 2 * (1000000 * ε)⁻¹ := div_eq_mul_inv _ _
    _ ≤ b ^ 2 * (1000000 * ε)⁻¹ :=
        mul_le_mul_of_nonneg_right hsq
          (inv_nonneg.mpr (by positivity))
    _ = b ^ 2 / (1000000 * ε) := (div_eq_mul_inv _ _).symm

lemma base_le_m {r m : ℝ} (hr : 0 < r) (hm : 1 ≤ m) :
    (r + m) * Real.exp (-(r / m)) ≤ m := by
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm
  have h1 : Real.exp (-(r / m)) ≤ (1 + r / m)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_log (by positivity :
      (0 : ℝ) < 1 + r / m)]
    apply inv_anti₀ (Real.exp_pos _)
    apply Real.exp_le_exp.mpr
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 1 + r / m by positivity)
    linarith only [h]
  have h2 : (r + m) * (1 + r / m)⁻¹ = m := by
    have hm' : m ≠ 0 := hmpos.ne'
    have hrm : (1 : ℝ) + r / m ≠ 0 := by positivity
    field_simp
    ring
  calc (r + m) * Real.exp (-(r / m))
      ≤ (r + m) * (1 + r / m)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by linarith only [hr, hmpos])
    _ = m := h2

lemma base_le_r_of_log {r m : ℝ} (hr : 0 < r) (hm : 1 ≤ m)
    (hlog : Real.log (1 + m / r) ≤ r / m) :
    (r + m) * Real.exp (-(r / m)) ≤ r := by
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm
  have h1 : Real.exp (-(r / m)) ≤ (1 + m / r)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_log (by positivity :
      (0 : ℝ) < 1 + m / r)]
    apply inv_anti₀ (Real.exp_pos _)
    exact Real.exp_le_exp.mpr hlog
  have h2 : (r + m) * (1 + m / r)⁻¹ = r := by
    have hr' : r ≠ 0 := hr.ne'
    have hrm : (1 : ℝ) + m / r ≠ 0 := by positivity
    field_simp
  calc (r + m) * Real.exp (-(r / m))
      ≤ (r + m) * (1 + m / r)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by linarith only [hr, hmpos])
    _ = r := h2

end ClosureHwGearDebitFrontierAux

open ClosureHwGearDebitFrontierAux in
theorem Conjectures.Bsd.ClosureHwGearDebitFrontier : ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → ∀ ε : ℝ, 0 < ε → (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ G.m ^ 2 / (1000000 * ε) ∧ (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (max r G.m) ^ 2 / (1000000 * ε) ∧ (r ≤ G.m → G.m ^ 2 / (Real.exp 1 ^ 2 * (1000000 * ε)) ≤ (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε))) ∧ (G.m ^ 2 / (1000000 * ε) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2 → (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2) ∧ (∀ ε' : ℝ, ε ≤ ε' → ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε') ≤ (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε))) ∧ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) = ((Fintype.card (I × Bool) : ℝ)) * G.charge * 16 * L.d.fee ∧ 32 * G.charge * L.d.fee ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ (L.d.rank = false → L.d.fee = 1 ∧ 32 * G.charge ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none)) ∧ (L.d.rank = true → L.d.fee = L.d.η ^ 2 ∧ L.d.fee ≤ 1 / 100) := by
  intro I E _ _ L _ r G hr ε hε
  have hmpos : (0 : ℝ) < G.m := lt_of_lt_of_le zero_lt_one G.hm
  have hbase_nonneg : (0 : ℝ) ≤ (r + G.m) * Real.exp (-(r / G.m)) := by
    positivity
  have hle_m : ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
        (1000000 * ε) ≤ G.m ^ 2 / (1000000 * ε) :=
    div_le_of_sq_le hε hbase_nonneg (base_le_m hr G.hm)
  have hle_max : ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
        (1000000 * ε) ≤ (max r G.m) ^ 2 / (1000000 * ε) := by
    by_cases hmr : G.m ≤ r
    · have hlog : Real.log (1 + G.m / r) ≤ r / G.m := by
        have h1 : Real.log (1 + G.m / r) ≤ Real.log 2 := by
          apply Real.log_le_log (by positivity)
          have h2 : G.m / r ≤ 1 := by
            rw [div_le_one hr]
            exact hmr
          linarith only [h2]
        have hlog2 : Real.log 2 < 1 := by
          have h := Real.log_two_lt_d9
          linarith only [h]
        have hrm : (1 : ℝ) ≤ r / G.m := by
          rw [le_div_iff₀ hmpos]
          linarith only [hmr]
        linarith only [h1, hlog2, hrm]
      have hle_r := div_le_of_sq_le hε hbase_nonneg
        (base_le_r_of_log hr G.hm hlog)
      have hmax : max r G.m = r := max_eq_left hmr
      rw [hmax]
      exact hle_r
    · push_neg at hmr
      have hmax : max r G.m = G.m := max_eq_right hmr.le
      rw [hmax]
      exact hle_m
  have hlower : r ≤ G.m →
      G.m ^ 2 / (Real.exp 1 ^ 2 * (1000000 * ε)) ≤
        ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
          (1000000 * ε) := by
    intro hrm
    have hexp : Real.exp (-1 : ℝ) ≤ Real.exp (-(r / G.m)) := by
      apply Real.exp_le_exp.mpr
      have h1 : r / G.m ≤ 1 := by
        rw [div_le_one hmpos]
        exact hrm
      linarith only [h1]
    have hbase : G.m * Real.exp (-1 : ℝ) ≤
        (r + G.m) * Real.exp (-(r / G.m)) := by
      apply mul_le_mul _ hexp (Real.exp_pos _).le
        (by linarith only [hr, hmpos])
      linarith only [hr]
    have hsq : (G.m * Real.exp (-1 : ℝ)) ^ 2 ≤
        ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    have heq : G.m ^ 2 / (Real.exp 1 ^ 2 * (1000000 * ε)) =
        (G.m * Real.exp (-1 : ℝ)) ^ 2 / (1000000 * ε) := by
      rw [Real.exp_neg, mul_pow, inv_pow]
      field_simp
    rw [heq]
    calc (G.m * Real.exp (-1 : ℝ)) ^ 2 / (1000000 * ε)
        = (G.m * Real.exp (-1 : ℝ)) ^ 2 * (1000000 * ε)⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 *
            (1000000 * ε)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq
            (inv_nonneg.mpr (by positivity))
      _ = ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
            (1000000 * ε) := (div_eq_mul_inv _ _).symm
  have hmono : ∀ ε' : ℝ, ε ≤ ε' →
      ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε') ≤
        ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
          (1000000 * ε) := by
    intro ε' hε'
    have hε'pos : (0 : ℝ) < ε' := lt_of_lt_of_le hε hε'
    apply div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity)
    have h1 : (1000000 : ℝ) * ε ≤ 1000000 * ε' := by
      linarith only [hε']
    exact h1
  obtain ⟨hrush, hrush_lo, -, hrank_false, hrank_true,
      hcharge_lo, -, hcharge_hi, -⟩ :=
    Conjectures.Bsd.ClosureHwEpsilonDebitRushCharge.2 L G hr
  refine ⟨hle_m, hle_max, hlower, fun h => le_trans hle_m h, hmono,
    hrush, hrush_lo, hcharge_lo, hcharge_hi, hrank_false,
    hrank_true⟩

import Mathlib
import Conjectures.Bsd.ClosureHwGearGainBracketUpper
import Conjectures.Bsd.ClosureHwBadPairLedgerCert
import Conjectures.Bsd.ClosureHwGearChargeChoose

/- Chosen-regime gear debit absorption for the two-color scalar
bound behind `ClutchGameSupply`: a gear with g at most r, of any
m, has debit constant r^2 / (1000000 * eps), and the choose
construction parameters always lie in that regime. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwGearChosenDebit : (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → G.g ≤ r → (∀ ε : ℝ, 0 < ε → (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + r ^ 2 / (1000000 * ε)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ (r ≤ 250000 → r ^ 2 / 500000 ≤ G.charge / 4 ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ L.cover / 2 + G.charge / 4)) ∧ (∀ (r c : ℝ), 0 < r → c < r → ∃ (m v g δ : ℝ), 1 ≤ m ∧ 0 < g ∧ 0 < δ ∧ m * r * (Real.exp (2 / m) - 1) - 4 * g < -2 * c ∧ g ≤ r * Real.exp (-(r / m)) ∧ g < r ∧ ∀ (k : ℝ), |k| < δ → g * k ^ 2 ≤ (r - m * Real.exp (-v / 2)) * (k ^ 2 / (Real.exp (r / m) + k ^ 2))) := by
  constructor
  · intro I E _ _ _ L S hL r G hr hg_le_r
    have hgear := Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr
    have hcharge_lo : 2 * r ≤ G.charge := hgear.2.2.2.1
    have hcharge_hi : G.charge ≤ 15 * r := hgear.2.2.2.2.1
    have hdebit : ∀ ε : ℝ, 0 < ε →
        (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
          ε * L.cover + r ^ 2 / (1000000 * ε) := by
      intro ε hε
      have h1 := ClosureHwBadPairLedgerCertAux.epsilon_debit
        L S hL G ε hε
      have hsq : G.g ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ G.hg.le hg_le_r 2
      have hden : (0 : ℝ) < 1000000 * ε := mul_pos (by norm_num) hε
      have h2 : G.g ^ 2 / (1000000 * ε) ≤ r ^ 2 / (1000000 * ε) := by
        calc G.g ^ 2 / (1000000 * ε)
            = G.g ^ 2 * (1000000 * ε)⁻¹ := div_eq_mul_inv _ _
          _ ≤ r ^ 2 * (1000000 * ε)⁻¹ :=
              mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hden.le)
          _ = r ^ 2 / (1000000 * ε) := (div_eq_mul_inv _ _).symm
      linarith only [h1, h2]
    refine ⟨hdebit, hcharge_lo, hcharge_hi, fun hr250 => ?_⟩
    have hsq : r ^ 2 ≤ 250000 * r := by
      calc r ^ 2 = r * r := by ring
        _ ≤ 250000 * r := mul_le_mul_of_nonneg_right hr250 hr.le
    have h1 : r ^ 2 / 500000 ≤ G.charge / 4 := by
      linarith only [hsq, hcharge_lo]
    refine ⟨h1, ?_⟩
    have h2 := hdebit (1 / 2) (by norm_num)
    have heq : r ^ 2 / (1000000 * (1 / 2 : ℝ)) = r ^ 2 / 500000 := by
      norm_num
    rw [heq] at h2
    linarith only [h2, h1]
  · intro r c hr hc
    obtain ⟨m, v, g, δ, hm, hg, hδ, hcharge, hbracket⟩ :=
      Conjectures.Bsd.ClosureHwGearChargeChoose r c hr hc
    have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm
    have hk_abs : |δ / 2| < δ := by
      rw [abs_of_pos (by linarith only [hδ])]
      linarith only [hδ]
    have hk2 : (0 : ℝ) < (δ / 2) ^ 2 := by positivity
    have hineq := hbracket (δ / 2) hk_abs
    have hden_pos : (0 : ℝ) < Real.exp (r / m) + (δ / 2) ^ 2 := by
      positivity
    have hg_le_div : g ≤ (r - m * Real.exp (-v / 2)) /
        (Real.exp (r / m) + (δ / 2) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      have h2 : (g * (Real.exp (r / m) + (δ / 2) ^ 2)) * (δ / 2) ^ 2 ≤
          (r - m * Real.exp (-v / 2)) * (δ / 2) ^ 2 := by
        calc (g * (Real.exp (r / m) + (δ / 2) ^ 2)) * (δ / 2) ^ 2
            = (g * (δ / 2) ^ 2) * (Real.exp (r / m) + (δ / 2) ^ 2) := by ring
          _ ≤ ((r - m * Real.exp (-v / 2)) *
                ((δ / 2) ^ 2 / (Real.exp (r / m) + (δ / 2) ^ 2))) *
                (Real.exp (r / m) + (δ / 2) ^ 2) :=
              mul_le_mul_of_nonneg_right hineq hden_pos.le
          _ = (r - m * Real.exp (-v / 2)) * (δ / 2) ^ 2 := by
              field_simp
      exact le_of_mul_le_mul_right h2 hk2
    have hg_le : g ≤ r * Real.exp (-(r / m)) := by
      refine hg_le_div.trans ?_
      have hnum_le : r - m * Real.exp (-v / 2) ≤ r := by
        have hpos : (0 : ℝ) < m * Real.exp (-v / 2) :=
          mul_pos hmpos (Real.exp_pos _)
        linarith only [hpos]
      have heq : r * Real.exp (-(r / m)) = r / Real.exp (r / m) := by
        rw [Real.exp_neg]
        exact (div_eq_mul_inv r _).symm
      rw [heq, div_le_div_iff₀ hden_pos (Real.exp_pos _)]
      calc (r - m * Real.exp (-v / 2)) * Real.exp (r / m)
          ≤ r * Real.exp (r / m) :=
            mul_le_mul_of_nonneg_right hnum_le (Real.exp_pos _).le
        _ ≤ r * (Real.exp (r / m) + (δ / 2) ^ 2) := by
            have h1 : (0 : ℝ) ≤ r * (δ / 2) ^ 2 :=
              mul_nonneg hr.le hk2.le
            have heq2 : r * (Real.exp (r / m) + (δ / 2) ^ 2) =
                r * Real.exp (r / m) + r * (δ / 2) ^ 2 := by ring
            linarith only [h1, heq2]
    have hg_lt : g < r := by
      refine lt_of_le_of_lt hg_le ?_
      have h1 : Real.exp (-(r / m)) < 1 := by
        rw [Real.exp_lt_one_iff]
        have h2 : (0 : ℝ) < r / m := div_pos hr hmpos
        linarith only [h2]
      calc r * Real.exp (-(r / m)) < r * 1 :=
            mul_lt_mul_of_pos_left h1 hr
        _ = r := mul_one r
    exact ⟨m, v, g, δ, hm, hg, hδ, hcharge, hg_le, hg_lt, hbracket⟩

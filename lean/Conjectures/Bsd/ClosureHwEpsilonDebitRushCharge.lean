import Mathlib
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Epsilon-Young debit bound and rush/charge gear verification for
the two-color scalar bound behind `ClutchGameSupply`.  Total debit is
at most `g * A / 500` for the false-slot coefficient sum `A` with
`A^2 <= cover`, hence at most `eps * cover + g^2 / (1000000 * eps)`
for every `eps > 0` and at most `g * sqrt cover / 500`.  The rush
slot sum is exactly slot count times `charge * 16 * fee`, at least
`32 * charge * fee` for a nonempty layout, with `fee = 1` when
`rank = false` and `fee = eta^2 <= 1/100` when `rank = true`; gear
charge satisfies `2 * r <= charge <= 2 * exp 2 * r <= 15 * r`.  Thus
`g^2 / 500000 <= rush sum + charge / 2` holds under
`g^2 <= 500000 * r` or `g^2 <= 250000 * charge`, and for
`rank = false` also under `g^2 <= 16250000 * charge`; unconditional
validity depends on `g` versus `r` and `charge`, since the rush term
can be arbitrarily small for `rank = true` with small `eta`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwEpsilonDebitRushChargeAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma fee_pos (d : Recipe) : 0 < d.fee := by
  by_cases h : d.rank = true
  · unfold Recipe.fee
    rw [if_pos h]
    exact pow_pos d.jitter 2
  · unfold Recipe.fee
    rw [if_neg h]
    norm_num

lemma fee_of_rank_true {d : Recipe} (h : d.rank = true) :
    d.fee = d.η ^ 2 := by
  unfold Recipe.fee
  rw [if_pos h]

lemma fee_of_rank_false {d : Recipe} (h : d.rank = false) :
    d.fee = 1 := by
  unfold Recipe.fee
  rw [if_neg (by simp [h])]

lemma charge_bounds {r : ℝ} (G : Gear r) (hr : 0 < r) :
    2 * r ≤ G.charge ∧ G.charge ≤ 2 * Real.exp 2 * r ∧
    G.charge ≤ 15 * r := by
  have hm : 1 ≤ G.m := G.hm
  have hmpos : 0 < G.m := by linarith only [hm]
  have hcharge : G.charge = G.m * r * (Real.exp (2 / G.m) - 1) := rfl
  have hexp_lo : 1 + 2 / G.m ≤ Real.exp (2 / G.m) := by
    have h := Real.add_one_le_exp (2 / G.m)
    linarith only [h]
  have hmul : G.m * r * (2 / G.m) = 2 * r := by
    field_simp
  have hlo : 2 * r ≤ G.charge := by
    rw [hcharge, ← hmul]
    exact mul_le_mul_of_nonneg_left (by linarith only [hexp_lo])
      (mul_nonneg hmpos.le hr.le)
  have hexp_le : Real.exp (2 / G.m) - 1 ≤
      (2 / G.m) * Real.exp (2 / G.m) := by
    have h1 : 1 - 2 / G.m ≤ Real.exp (-(2 / G.m)) := by
      have h := Real.add_one_le_exp (-(2 / G.m))
      linarith only [h]
    have h2 : 1 - Real.exp (-(2 / G.m)) ≤ 2 / G.m := by linarith only [h1]
    have h3 : Real.exp (2 / G.m) * (1 - Real.exp (-(2 / G.m))) ≤
        Real.exp (2 / G.m) * (2 / G.m) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have h4 : Real.exp (2 / G.m) * (1 - Real.exp (-(2 / G.m))) =
        Real.exp (2 / G.m) - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_comm (2 / G.m) (Real.exp (2 / G.m))]
    linarith only [h3, h4]
  have h2m : 2 / G.m ≤ 2 := by
    rw [div_le_iff₀ hmpos]
    nlinarith only [hm]
  have hhi : G.charge ≤ 2 * Real.exp 2 * r := by
    have h1 : G.m * r * (Real.exp (2 / G.m) - 1) ≤
        G.m * r * ((2 / G.m) * Real.exp (2 / G.m)) :=
      mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hmpos.le hr.le)
    have h2 : G.m * r * ((2 / G.m) * Real.exp (2 / G.m)) =
        2 * r * Real.exp (2 / G.m) := by
      field_simp
    have h3 : 2 * r * Real.exp (2 / G.m) ≤ 2 * Real.exp 2 * r := by
      have hexp : Real.exp (2 / G.m) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr h2m
      nlinarith only [hexp, hr, Real.exp_pos (2 / G.m)]
    rw [hcharge]
    linarith only [h1, h2, h3]
  have hexp2 : Real.exp 2 ≤ 15 / 2 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h2 := Real.exp_one_lt_d9
    have h3 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    nlinarith only [h1, h2, h3]
  exact ⟨hlo, hhi, by nlinarith only [hhi, hexp2, hr]⟩

end ClosureHwEpsilonDebitRushChargeAux

open ClosureHwEpsilonDebitRushChargeAux in
theorem Conjectures.Bsd.ClosureHwEpsilonDebitRushCharge : (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ G.g * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ) / 500 ∧ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ) ^ 2 ≤ L.cover ∧ 0 ≤ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ) ∧ (∀ ε : ℝ, 0 < ε → (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + G.g ^ 2 / (1000000 * ε)) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ G.g * Real.sqrt L.cover / 500 ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ L.cover / 2 + G.g ^ 2 / 500000) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I] {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) = (Fintype.card (I × Bool) : ℝ) * G.charge * 16 * L.d.fee ∧ 32 * G.charge * L.d.fee ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) ∧ 0 < L.d.fee ∧ (L.d.rank = false → L.d.fee = 1 ∧ 32 * G.charge ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none)) ∧ (L.d.rank = true → L.d.fee = L.d.η ^ 2 ∧ L.d.fee ≤ 1 / 100) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 2 * Real.exp 2 * r ∧ G.charge ≤ 15 * r ∧ (G.g ^ 2 ≤ 500000 * r → G.g ^ 2 / 500000 ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2) ∧ (G.g ^ 2 ≤ 250000 * G.charge → G.g ^ 2 / 500000 ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2) ∧ (L.d.rank = false → G.g ^ 2 ≤ 16250000 * G.charge → G.g ^ 2 / 500000 ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2)) := by
  constructor
  · intro I E _ _ L S hL r G hr
    obtain ⟨hA2, hmass_le, -⟩ :=
      Conjectures.Bsd.ClosureHwCoverDebitAggregate.1 L S hL
    obtain ⟨hedge0, hedge_le, hdebit_half⟩ :=
      Conjectures.Bsd.ClosureHwCoverDebitAggregate.2.1 L S hL G
    have hmass_nonneg : 0 ≤ ∑ j, (L.slot j).mass := by
      have h := (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L
        (fun _ => 0)).2.2.1
      unfold Layout.mass at h
      exact h
    set A : ℝ := ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
      (L.slot (i, false)).ℓ with hAdef
    have hA0 : 0 ≤ A := by
      rw [hAdef]
      refine Finset.sum_nonneg fun i _ => ?_
      exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le
        (strip_b_pos _).le) (L.slot (i, false)).pos.le
    have hdebit_eq : (∑ i, recipeEdge L.d G * (L.slot i).mass) =
        recipeEdge L.d G * (∑ j, (L.slot j).mass) := by
      rw [Finset.mul_sum]
    have hdebit_gA : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
        G.g * A / 500 := by
      rw [hdebit_eq]
      have h := mul_le_mul hedge_le hmass_le hmass_nonneg G.hg.le
      linarith only [h]
    have hepsilon : ∀ ε : ℝ, 0 < ε →
        (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
          ε * L.cover + G.g ^ 2 / (1000000 * ε) := by
      intro ε hε
      have hyoung : G.g * A / 500 ≤
          ε * L.cover + G.g ^ 2 / (1000000 * ε) := by
        have hsq : 0 ≤ ε * (A - G.g / (1000 * ε)) ^ 2 :=
          mul_nonneg hε.le (sq_nonneg _)
        have heq : ε * (A - G.g / (1000 * ε)) ^ 2 =
            ε * A ^ 2 - G.g * A / 500 + G.g ^ 2 / (1000000 * ε) := by
          field_simp
          ring
        have hεA : ε * A ^ 2 ≤ ε * L.cover :=
          mul_le_mul_of_nonneg_left hA2 hε.le
        linarith only [hsq, heq, hεA]
      linarith only [hdebit_gA, hyoung]
    have hsqrt : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
        G.g * Real.sqrt L.cover / 500 := by
      have hAsqrt : A ≤ Real.sqrt L.cover := Real.le_sqrt_of_sq_le hA2
      have h1 : G.g * A ≤ G.g * Real.sqrt L.cover :=
        mul_le_mul_of_nonneg_left hAsqrt G.hg.le
      linarith only [hdebit_gA, h1]
    exact ⟨hdebit_gA, hA2, hA0, hepsilon, hsqrt, hdebit_half⟩
  · intro I E _ _ L hne r G hr
    obtain ⟨i0⟩ := hne
    have hfee := fee_pos L.d
    have hcharge0 : 0 ≤ G.charge := G.charge_nonneg hr
    obtain ⟨hcharge_lo, hcharge_hi, hcharge_15⟩ := charge_bounds G hr
    have hrush_eq : (∑ i : I × Bool, G.charge * rush L.d none) =
        (Fintype.card (I × Bool) : ℝ) * G.charge * 16 * L.d.fee := by
      have hrush : rush L.d none = 16 * L.d.fee := rfl
      calc (∑ i : I × Bool, G.charge * rush L.d none)
          = ∑ _i : I × Bool, G.charge * (16 * L.d.fee) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hrush]
        _ = (Fintype.card (I × Bool) : ℝ) * G.charge * 16 * L.d.fee := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hcard : 2 ≤ Fintype.card (I × Bool) := by
      have hcardI : 1 ≤ Fintype.card I :=
        Fintype.card_pos_iff.mpr ⟨i0⟩
      rw [Fintype.card_prod, Fintype.card_bool]
      omega
    have hcard_real : (2 : ℝ) ≤ Fintype.card (I × Bool) := by
      exact_mod_cast hcard
    have hrush_ge : 32 * G.charge * L.d.fee ≤
        ∑ i : I × Bool, G.charge * rush L.d none := by
      rw [hrush_eq]
      nlinarith only [hcard_real, hcharge0, hfee,
        mul_nonneg hcharge0 hfee.le]
    have hrush_nonneg : 0 ≤ ∑ i : I × Bool, G.charge * rush L.d none := by
      linarith only [hrush_ge, mul_nonneg hcharge0 hfee.le]
    refine ⟨hrush_eq, hrush_ge, hfee, ?_, ?_, hcharge_lo, hcharge_hi,
      hcharge_15, ?_, ?_, ?_⟩
    · intro hfalse
      have hfee1 : L.d.fee = 1 := fee_of_rank_false hfalse
      refine ⟨hfee1, ?_⟩
      rw [hfee1] at hrush_ge
      linarith only [hrush_ge]
    · intro htrue
      have hfee_eq : L.d.fee = L.d.η ^ 2 := fee_of_rank_true htrue
      refine ⟨hfee_eq, ?_⟩
      rw [hfee_eq]
      nlinarith only [L.d.jitter, L.d.small]
    · intro hg
      linarith only [hg, hcharge_lo, hrush_nonneg]
    · intro hg
      linarith only [hg, hrush_nonneg]
    · intro hfalse hg
      have hfee1 : L.d.fee = 1 := fee_of_rank_false hfalse
      rw [hfee1] at hrush_ge
      linarith only [hg, hrush_ge]

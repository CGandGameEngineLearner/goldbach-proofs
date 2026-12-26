import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDiagAbsorption
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwGearGainBracketUpper
import Conjectures.Bsd.ClosureHwClutchScalarKmono
import Conjectures.Bsd.ClosureHwRetErrorSignCases

/- Error-aware Budgets assembly: the uniform cover ratio `A`
(which does not exist for unbounded `S` at `theta = pi/2`) is
replaced by an error lower bound `e0`, so `4C * cover` and the
debit `cover / 4` are absorbed by `K * layoutError`.  The LB
ratio `B` and `e0` are explicit hypotheses; uniform Budgets is
not proved unconditionally. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwErrorAwareBudgetsAssemblyAux

lemma debit_le {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (S : Set Nat.Primes) (hL : L.Legal S)
    {r : ℝ} (G : Gear r) (hr : 0 < r) (hg : G.g ≤ r)
    (hr_le : r ≤ 31250) :
    L.debit G ≤ L.cover / 4 + G.charge / 4 := by
  obtain ⟨hA2, hmass_le, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverDebitAggregate.1 L S hL
  set A : ℝ := ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
    (L.slot (i, false)).ℓ with hAdef
  have hA_nonneg : (0 : ℝ) ≤ A := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hb : (0 : ℝ) < (L.slot (i, false)).b :=
      lt_of_lt_of_le zero_lt_one (L.slot (i, false)).bank_one
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le hb.le)
      (L.slot (i, false)).pos.le
  have hcharge_ge : 2 * r ≤ G.charge :=
    (Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr).2.2.2.1
  have hg_sq : G.g ^ 2 / 62500 ≤ G.charge / 4 := by
    have h1 : G.g ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ G.hg.le hg 2
    have h2 : r ^ 2 ≤ 31250 * r := by
      calc r ^ 2 = r * r := by ring
        _ ≤ 31250 * r := mul_le_mul_of_nonneg_right hr_le hr.le
    linarith only [h1, h2, hcharge_ge]
  have hmass_eq : L.mass = ∑ j, (L.slot j).mass := rfl
  have hdebit_le : L.debit G ≤ G.g * A / 250 := by
    unfold Layout.debit
    by_cases hrank : L.d.rank = true
    · rw [if_pos hrank]
      have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
      have hcoeff : (2 : ℝ) - 2 / L.d.N ≤ 2 := by
        have h : (0 : ℝ) ≤ 2 / (L.d.N : ℝ) := by positivity
        linarith only [h]
      have hmass_nonneg : (0 : ℝ) ≤ L.mass :=
        (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L
          (fun _ => 0)).2.2.1
      have h1 : (2 - 2 / (L.d.N : ℝ)) * G.g * L.mass ≤
          2 * G.g * (A / 500) := by
        have hstep : (2 - 2 / (L.d.N : ℝ)) * G.g * L.mass ≤
            2 * G.g * L.mass := by
          have h := mul_le_mul_of_nonneg_right hcoeff
            (mul_nonneg G.hg.le hmass_nonneg)
          linarith only [h]
        have hstep2 : 2 * G.g * L.mass ≤ 2 * G.g * (A / 500) := by
          have h := mul_le_mul_of_nonneg_left
            (show L.mass ≤ A / 500 by
              rw [hmass_eq]; exact hmass_le)
            (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) G.hg.le)
          linarith only [h]
        linarith only [hstep, hstep2]
      linarith only [h1]
    · have hrank' : L.d.rank = false := by
        cases h : L.d.rank with
        | false => rfl
        | true => exact absurd h hrank
      rw [if_neg (by simp [hrank'])]
      have h : (0 : ℝ) ≤ G.g * A / 250 :=
        div_nonneg (mul_nonneg G.hg.le hA_nonneg) (by norm_num)
      exact h
  have hyoung : G.g * A / 250 ≤ L.cover / 4 + G.g ^ 2 / 62500 := by
    have hsq : (0 : ℝ) ≤ (A / 2 - G.g / 250) ^ 2 := sq_nonneg _
    nlinarith only [hsq, hA2]
  linarith only [hdebit_le, hyoung, hg_sq]


lemma cover_le_error_div {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (θ : Nat.Primes → ℝ) (e0 : ℝ)
    (he0 : 0 < e0) (herr : e0 ≤ L.ret.error L.d θ) :
    L.cover ≤ layoutError L θ / e0 := by
  obtain ⟨-, -, -, -, -, -, -, hlay_eq, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwRetErrorSignCases L θ
  have hcover_nonneg : (0 : ℝ) ≤ L.cover :=
    (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).1
  rw [le_div_iff₀ he0, hlay_eq]
  have h := mul_le_mul_of_nonneg_right herr hcover_nonneg
  have heq : L.cover * e0 = e0 * L.cover := by ring
  linarith only [h, heq]

end ClosureHwErrorAwareBudgetsAssemblyAux

open ClosureHwErrorAwareBudgetsAssemblyAux in
theorem Conjectures.Bsd.ClosureHwErrorAwareBudgetsAssembly : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → G.g ≤ r → r ≤ 31250 → ∀ e0 B : ℝ, 0 < e0 → 0 ≤ B → (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → e0 ≤ L.ret.error L.d θ) → (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) → ∃ K : ℝ, 1 ≤ K ∧ K ≤ 1 + 4 * C / e0 + B + 1 / (4 * e0) ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R Conjectures.Bsd.SeedTests.Window.clear K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R χ K) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (θ : Nat.Primes → ℝ) (e0 : ℝ), 0 < e0 → e0 ≤ L.ret.error L.d θ → L.cover ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / e0 ∧ (L.ret.ζ = -1 → e0 ≤ L.d.η → e0 ≤ L.ret.error L.d θ)) := by
  refine ⟨?_, ?_⟩
  · intro S hKF
    obtain ⟨C, hC, hθ⟩ :=
      Conjectures.Bsd.ClosureHwBadPairDiagAbsorption S hKF
    refine ⟨C, hC, fun θ => ?_⟩
    obtain ⟨R, hgauss, hlay⟩ := hθ θ
    refine ⟨R, hgauss, fun {r} G χ hr hg hr_le e0 B he0 hB
      herr_lb hlb_ratio => ?_⟩
    set K : ℝ := 1 + 4 * C / e0 + B + 1 / (4 * e0) with hKdef
    have hK1 : (1 : ℝ) ≤ K := by
      rw [hKdef]
      have h1 : (0 : ℝ) ≤ 4 * C / e0 := by positivity
      have h2 : (0 : ℝ) ≤ 1 / (4 * e0) := by positivity
      linarith only [h1, h2, hB]
    have hbound : ∀ (χ' : Color), Budget G R χ' K := by
      intro χ' I E _ _ L hL _
      letI : DecidableEq I := Classical.decEq I
      have hreward := (hlay L hL χ').2.1
      have hlb_term := hlb_ratio L hL
      have herr := herr_lb L hL
      have hcover0 : (0 : ℝ) ≤ L.cover :=
        (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).1
      have hlay_eq : layoutError L θ =
          L.ret.error L.d θ * L.cover := rfl
      have herr_cover : e0 * L.cover ≤ layoutError L θ := by
        rw [hlay_eq]
        exact mul_le_mul_of_nonneg_right herr hcover0
      have hcover_term : 4 * C * L.cover ≤
          (4 * C / e0) * layoutError L θ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ he0]
        have h := mul_le_mul_of_nonneg_left herr_cover
          (show (0 : ℝ) ≤ 4 * C by linarith only [hC])
        have heq : (4 * C) * (e0 * L.cover) =
            (4 * C * L.cover) * e0 := by ring
        linarith only [h, heq]
      have hcover_debit : L.cover / 4 ≤
          (1 / (4 * e0)) * layoutError L θ := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : (0:ℝ) < 4 * e0)]
        have heq : (L.cover / 4) * (4 * e0) = e0 * L.cover := by ring
        linarith only [herr_cover, heq]
      have hdebit := debit_le L S hL G hr hg hr_le
      have hcharge_ge : 2 * r ≤ G.charge :=
        (Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr).2.2.2.1
      have hcharge_pos : (0 : ℝ) < G.charge := by
        linarith only [hcharge_ge, hr]
      have hcharge_term : G.charge ≤
          G.charge * (1 + 30 / (L.d.N : ℝ)) := by
        have h : (0 : ℝ) ≤ G.charge * (30 / (L.d.N : ℝ)) :=
          mul_nonneg hcharge_pos.le
            (div_nonneg (by norm_num) (Nat.cast_nonneg _))
        linarith only [h]
      have hcost_nonneg : (0 : ℝ) ≤ L.cost := by
        unfold Layout.cost
        refine Finset.sum_nonneg fun j _ => ?_
        have h := Conjectures.Bsd.ClosureHwClutchScalarKmono.1
          (L.slot j) L.d
        unfold Strip.cost
        have hN' : (0 : ℝ) ≤ L.d.N := Nat.cast_nonneg _
        have hdiag : (0 : ℝ) ≤ (L.d.N : ℝ) * (L.slot j).diag L.d :=
          mul_nonneg hN' h.2.2.2.2.1
        have hfee : (0 : ℝ) ≤ L.d.fee := by
          unfold Recipe.fee
          split
          · exact (pow_pos L.d.jitter 2).le
          · norm_num
        linarith only [hdiag, h.2.2.2.2.2, hfee]
      have hcost_err_nonneg : (0 : ℝ) ≤ L.cost + layoutError L θ := by
        have herr0 : (0 : ℝ) ≤ layoutError L θ :=
          (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.1
        linarith only [hcost_nonneg, herr0]
      have hB_nonneg : (0 : ℝ) ≤ B * (L.cost + layoutError L θ) :=
        mul_nonneg hB hcost_err_nonneg
      unfold Layout.Bound
      have heq : L.ret.error L.d θ * L.cover = layoutError L θ := rfl
      rw [heq, hKdef]
      have hcross1 : (0 : ℝ) ≤ (4 * C / e0) * L.cost :=
        mul_nonneg (by positivity) hcost_nonneg
      have hcross2 : (0 : ℝ) ≤ (1 / (4 * e0)) * L.cost :=
        mul_nonneg (by positivity) hcost_nonneg
      nlinarith only [hreward, hlb_term, hcover_term, hdebit,
        hcharge_term, hcover_debit, hcover0, hcharge_pos,
        hcost_err_nonneg, hB_nonneg, hcross1, hcross2,
        hcost_nonneg]
    exact ⟨K, hK1, le_refl K, hbound clear, hbound χ⟩
  · intro I E _ _ L θ e0 he0 herr
    refine ⟨cover_le_error_div L θ e0 he0 herr, ?_⟩
    intro hζ he0η
    obtain ⟨-, -, -, -, hζcase, -, -, -, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwRetErrorSignCases L θ
    have h := (hζcase hζ).2.1
    linarith only [h, he0η]

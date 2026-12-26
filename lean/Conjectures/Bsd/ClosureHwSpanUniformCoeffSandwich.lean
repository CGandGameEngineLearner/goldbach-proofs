import Mathlib
import Conjectures.Bsd.ClosureHwSpanRecipeFactor

/- Uniform comparison of the span `logp + gap` with `log (N / eta)`
in the layoutBlemish coefficient of the absorbed scalar bound behind
`ClutchGameSupply`: with `M` the maximum of the two, the coefficient
is sandwiched between explicit lower bounds (forcing the card-scale
Cauchy factor into any admissible `K`) and an `M`-form upper bound. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwSpanUniformCoeffSandwich : ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], ∀ (C δ : ℝ), 0 < C → 0 < δ → δ < 2 → (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ (2 * C + 2 * C * Real.exp ((max (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) (Real.log ((L.d.N : ℝ) / L.d.η))) / 2) / Real.log (2 / δ)) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((Real.log 20 + (max (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) (Real.log ((L.d.N : ℝ) / L.d.η)))) / (32 * Real.log 20)) ∧ C * ((Finset.univ : Finset (I × Bool)).card : ℝ) / 32 ≤ (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ∧ C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) / (32 * Real.log (2 / δ)) ≤ (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ∧ (∀ K : ℝ, (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ K * (1 + (L.d.N : ℝ) / 4) → C * ((Finset.univ : Finset (I × Bool)).card : ℝ) / (32 * (1 + (L.d.N : ℝ) / 4)) ≤ K ∧ C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) / (32 * Real.log (2 / δ) * (1 + (L.d.N : ℝ) / 4)) ≤ K) ∧ (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) ≤ (max (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) (Real.log ((L.d.N : ℝ) / L.d.η))) ∧ Real.log ((L.d.N : ℝ) / L.d.η) ≤ (max (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) (Real.log ((L.d.N : ℝ) / L.d.η))) ∧ 3 / 2 ≤ (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) ∧ 0 ≤ Real.log ((L.d.N : ℝ) / L.d.η) ∧ 1 / 32 ≤ ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
  intro I E _ _ L _ C δ hC hδ hδ2
  have hspan_facts := Conjectures.Bsd.ClosureHwSpanRecipeFactor.1 L
  obtain ⟨j, hj5, hηeq, hlogeq, hlognn, hFge, hFeq, hrank0, hrank1⟩ :=
    Conjectures.Bsd.ClosureHwSpanRecipeFactor.2.1 L.d
  have hlogδ : (0 : ℝ) < Real.log (2 / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ]
    linarith only [hδ2]
  have hlog20 : (0 : ℝ) < Real.log 20 := Real.log_pos (by norm_num)
  -- Pair factor bounds.
  have hgap_nonneg : (0 : ℝ) ≤ L.ret.gap := by
    have hk : (1 : ℝ) ≤ L.ret.k := by exact_mod_cast L.ret.hk
    have hlogp : (1 : ℝ) / 2 ≤ logp L.ret.p := half_le_logp L.ret.p
    unfold Return.gap
    exact mul_nonneg (mul_nonneg (by norm_num)
      (by linarith only [hk])) (by linarith only [hlogp])
  set t : ℝ := Real.exp (-L.ret.gap / 2) with htdef
  have htpos : (0 : ℝ) < t := Real.exp_pos _
  have ht_le1 : t ≤ 1 := by
    rw [htdef, Real.exp_le_one_iff]
    linarith only [hgap_nonneg]
  have hexp_gap : Real.exp (-L.ret.gap) = t ^ 2 := by
    rw [htdef, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hratio_ge : (1 : ℝ) ≤ (1 + t) ^ 2 / (1 + t ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    nlinarith only [htpos.le]
  have hratio_le : (1 + t) ^ 2 / (1 + t ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    nlinarith only [sq_nonneg (1 - t)]
  have hcardI_pos : (0 : ℝ) < (Finset.univ : Finset I).card := by
    have h : 0 < (Finset.univ : Finset I).card :=
      Finset.card_pos.mpr ⟨Classical.arbitrary I, Finset.mem_univ _⟩
    exact_mod_cast h
  have hcard_eq : ((Finset.univ : Finset (I × Bool)).card : ℝ) =
      2 * ((Finset.univ : Finset I).card : ℝ) := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    push_cast
    ring
  set PF : ℝ := ((Finset.univ : Finset I).card : ℝ) *
      ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
        (1 + Real.exp (-L.ret.gap))) with hPFdef
  have hPF_eq : PF = ((Finset.univ : Finset I).card : ℝ) *
      ((1 + t) ^ 2 / (1 + t ^ 2)) := by
    rw [hPFdef, hexp_gap]
  have hPF_ge : ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ PF := by
    rw [hcard_eq, hPF_eq]
    have h := mul_le_mul_of_nonneg_left hratio_ge hcardI_pos.le
    linarith only [h]
  have hPF_le : PF ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
    rw [hcard_eq, hPF_eq]
    have h := mul_le_mul_of_nonneg_left hratio_le hcardI_pos.le
    linarith only [h]
  have hPF_nonneg : (0 : ℝ) ≤ PF := by
    have hcard_nonneg : (0 : ℝ) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) := by positivity
    linarith only [hPF_ge, hcard_nonneg]
  -- Coefficient factor bounds.
  set Acoef : ℝ := 2 * C + (2 * C *
      Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))
    with hAdef
  set M : ℝ := max (logp L.ret.p + L.ret.gap)
    (Real.log ((L.d.N : ℝ) / L.d.η)) with hMdef
  have hspan_le_M : logp L.ret.p + L.ret.gap ≤ M := le_max_left _ _
  have hlog_le_M : Real.log ((L.d.N : ℝ) / L.d.η) ≤ M := le_max_right _ _
  have hexp_term_nonneg : (0 : ℝ) ≤ 2 * C *
      Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ) :=
    div_nonneg (by positivity) hlogδ.le
  have hA_nonneg : (0 : ℝ) ≤ Acoef := by
    rw [hAdef]
    linarith only [hC, hexp_term_nonneg]
  have hA_ge : 2 * C ≤ Acoef := by
    rw [hAdef]
    linarith only [hexp_term_nonneg]
  have hA_ge_exp : 2 * C *
      Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ) ≤
      Acoef := by
    rw [hAdef]
    linarith only [hC]
  have hA_le_M : Acoef ≤
      2 * C + 2 * C * Real.exp (M / 2) / Real.log (2 / δ) := by
    rw [hAdef]
    have hexp_le : Real.exp ((logp L.ret.p + L.ret.gap) / 2) ≤
        Real.exp (M / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hspan_le_M])
    have h1 : 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
        Real.log (2 / δ) ≤
        2 * C * Real.exp (M / 2) / Real.log (2 / δ) := by
      apply div_le_div_of_nonneg_right _ hlogδ.le
      exact mul_le_mul_of_nonneg_left hexp_le (by linarith only [hC])
    linarith only [h1]
  have hAM_nonneg : (0 : ℝ) ≤
      2 * C + 2 * C * Real.exp (M / 2) / Real.log (2 / δ) := by
    have h1 : (0 : ℝ) ≤ 2 * C * Real.exp (M / 2) / Real.log (2 / δ) :=
      div_nonneg (by positivity) hlogδ.le
    linarith only [hC, h1]
  set F : ℝ := (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
    (32 * Real.log 20) with hFdef
  have hF_nonneg : (0 : ℝ) ≤ F := by linarith only [hFge]
  have hF_le_M : F ≤ (Real.log 20 + M) / (32 * Real.log 20) := by
    rw [hFdef]
    exact div_le_div_of_nonneg_right
      (by linarith only [hlog_le_M])
      (by positivity : (0 : ℝ) ≤ 32 * Real.log 20)
  have hFM_nonneg : (0 : ℝ) ≤ (Real.log 20 + M) / (32 * Real.log 20) := by
    refine le_trans hF_nonneg hF_le_M
  have hcard_nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) := by positivity
  -- Upper bound.
  have hupper : Acoef * PF * F ≤
      (2 * C + 2 * C * Real.exp (M / 2) / Real.log (2 / δ)) *
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        ((Real.log 20 + M) / (32 * Real.log 20)) :=
    mul_le_mul (mul_le_mul hA_le_M hPF_le hPF_nonneg hAM_nonneg)
      hF_le_M hF_nonneg (mul_nonneg hAM_nonneg hcard_nonneg)
  -- Lower bounds.
  have hlower1 : C * ((Finset.univ : Finset (I × Bool)).card : ℝ) / 32 ≤
      Acoef * PF * F := by
    have heq : C * ((Finset.univ : Finset (I × Bool)).card : ℝ) / 32 =
        (2 * C) * (((Finset.univ : Finset (I × Bool)).card : ℝ) / 2) *
          (1 / 32) := by ring
    rw [heq]
    exact mul_le_mul (mul_le_mul hA_ge hPF_ge
      (by linarith only [hcard_nonneg]) hA_nonneg) hFge (by norm_num)
      (mul_nonneg hA_nonneg hPF_nonneg)
  have hlower2 : C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) *
        ((Finset.univ : Finset (I × Bool)).card : ℝ) /
        (32 * Real.log (2 / δ)) ≤ Acoef * PF * F := by
    have heq : C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) *
          ((Finset.univ : Finset (I × Bool)).card : ℝ) /
          (32 * Real.log (2 / δ)) =
        (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log (2 / δ)) *
          (((Finset.univ : Finset (I × Bool)).card : ℝ) / 2) *
          (1 / 32) := by
      field_simp
    rw [heq]
    exact mul_le_mul (mul_le_mul hA_ge_exp hPF_ge
      (by linarith only [hcard_nonneg]) hA_nonneg) hFge (by norm_num)
      (mul_nonneg hA_nonneg hPF_nonneg)
  have hK_lower : ∀ K : ℝ, Acoef * PF * F ≤ K * (1 + (L.d.N : ℝ) / 4) →
      C * ((Finset.univ : Finset (I × Bool)).card : ℝ) /
          (32 * (1 + (L.d.N : ℝ) / 4)) ≤ K ∧
      C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) *
          ((Finset.univ : Finset (I × Bool)).card : ℝ) /
          (32 * Real.log (2 / δ) * (1 + (L.d.N : ℝ) / 4)) ≤ K := by
    intro K hLB
    have hD : (0 : ℝ) < 1 + (L.d.N : ℝ) / 4 := by
      have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
      linarith only [hN]
    constructor
    · rw [div_le_iff₀ (by positivity :
        (0 : ℝ) < 32 * (1 + (L.d.N : ℝ) / 4))]
      have h := le_trans hlower1 hLB
      have heq : K * (32 * (1 + (L.d.N : ℝ) / 4)) =
          32 * (K * (1 + (L.d.N : ℝ) / 4)) := by ring
      rw [heq]
      linarith only [h]
    · rw [div_le_iff₀ (by positivity :
        (0 : ℝ) < 32 * Real.log (2 / δ) * (1 + (L.d.N : ℝ) / 4))]
      have h := le_trans hlower2 hLB
      have hlog_ne : Real.log (2 / δ) ≠ 0 := hlogδ.ne'
      have h2 : C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) *
            ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
          (K * (1 + (L.d.N : ℝ) / 4)) * (32 * Real.log (2 / δ)) := by
        have h3 := mul_le_mul_of_nonneg_right h
          (by positivity : (0 : ℝ) ≤ 32 * Real.log (2 / δ))
        have heq : C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) *
              ((Finset.univ : Finset (I × Bool)).card : ℝ) /
              (32 * Real.log (2 / δ)) * (32 * Real.log (2 / δ)) =
            C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) *
              ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
          field_simp
        rw [heq] at h3
        exact h3
      have heq : K * (32 * Real.log (2 / δ) * (1 + (L.d.N : ℝ) / 4)) =
          (K * (1 + (L.d.N : ℝ) / 4)) * (32 * Real.log (2 / δ)) := by
        ring
      rw [heq]
      exact h2
  exact ⟨hupper, hlower1, hlower2, hK_lower, hspan_le_M, hlog_le_M,
    hspan_facts.2.1, hlognn, hFge, hPF_ge, hPF_le⟩

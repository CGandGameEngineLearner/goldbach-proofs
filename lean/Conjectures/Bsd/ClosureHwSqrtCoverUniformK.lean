import Mathlib
import Conjectures.Bsd.ClosureHwFinalAggregationLedger
import Conjectures.Bsd.ClosureHwClutchScalarKmono
import Conjectures.Bsd.ClosureHwBandSplitRewardGap

/- Sqrt factor and uniform-`K` criterion for the two-color scalar
bound behind `ClutchGameSupply`.  If the band-split factor
`M = C (logp ret.p + gap + 2) exp ((logp ret.p + 2) / 2)` satisfies
`M <= 20 * K` and the debit constant is covered by the charge-rush
sum plus the tour margin, then `LedgerCert` scores exist: since
`layoutBlemish <= 8 * buy-loss sum`, the `2 * K` buy-loss budget
absorbs a further `K * layoutBlemish / 4` beyond `K * layoutBlemish`,
totalling `(5 / 4) * K * layoutBlemish >= M * layoutBlemish / 16`.
For a fixed layout with positive `layoutBlemish + 2 * buy-loss sum`
some `K >= 3200` always works, isolating the return-data dependence
of `K` in the band-split bound.  The remaining factor is at sqrt
scale: `exp ((logp p + 2) / 2) = e * exp (logp p / 2)` and
`exp (logp p / 2) ^ 2 = exp (logp p)`.  Uniformity in the return
data remains exactly whether `M <= 20 * K` can be ensured by a
layout-independent `K`, or the excess absorbed by cover. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwSqrtCoverUniformKAux

lemma gap_nonneg (e : Return) : 0 ≤ e.gap := by
  unfold Return.gap
  have h := (logp_pos e.p).le
  positivity

lemma fee_nonneg (d : Recipe) : 0 ≤ d.fee := by
  unfold Recipe.fee
  split <;> positivity

lemma invWidth_le (q : Strip) : invWidth q ≤ q.ℓ / q.s := by
  have he := Real.add_one_le_exp (-q.ℓ)
  rw [Real.exp_neg] at he
  unfold invWidth
  rw [Real.exp_add, mul_inv_rev, ← Strip.s, div_eq_mul_inv]
  have h : 1 - (Real.exp q.ℓ)⁻¹ ≤ q.ℓ := by linarith only [he]
  simpa only [sub_mul, one_mul] using
    mul_le_mul_of_nonneg_right h (inv_nonneg.mpr q.s_pos.le)

lemma blemish_le_diag (q : Strip) (d : Recipe) :
    blemish q ≤ 64 * q.diag d := by
  have hl := q.pos
  have hη := d.jitter
  have hlog : 0 ≤ Real.log (2 / q.ℓ) :=
    Real.log_nonneg ((le_div_iff₀ hl).mpr (by linarith only [q.short]))
  have htax : Real.log (2 / q.ℓ) ≤ q.taxLog d := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hl (mul_pos hη hl)]
    have hηn : d.η ≤ (d.N : ℝ) := by linarith only [d.small, d.casts]
    linarith only [mul_le_mul_of_nonneg_right hηn hl.le]
  have hamp : q.amp * (q.amp * (q.ℓ / q.s)) =
      64 * (q.ℓ * (q.b * q.m) ^ 2) := by
    have hs := Real.sqrt_pos.mpr q.s_pos
    unfold Strip.amp
    rw [← Real.sq_sqrt q.s_pos.le]
    simp only [Real.sqrt_sq hs.le]
    field_simp <;> ring
  calc blemish q ≤ q.amp * (q.amp * (q.ℓ / q.s)) * Real.log (2 / q.ℓ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (invWidth_le q) q.amp_pos.le)
        q.amp_pos.le) hlog
    _ ≤ 64 * q.diag d := by
      rw [hamp, Strip.diag, mul_assoc (64 : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htax (by positivity)) (by norm_num)

lemma layoutBlemish_le_buy {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    layoutBlemish L ≤
      8 * ∑ i, buy (L.slot i) * loss (L.slot i) L.d := by
  unfold layoutBlemish
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨-, -, -, heq, hdiag, hlin⟩ :=
    Conjectures.Bsd.ClosureHwClutchScalarKmono.1 (L.slot i) L.d
  have hb := blemish_le_diag (L.slot i) L.d
  have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
  nlinarith only [hb, heq, hdiag, hlin, hN,
    mul_nonneg hdiag (sub_nonneg.mpr hN)]

end ClosureHwSqrtCoverUniformKAux

open ClosureHwSqrtCoverUniformKAux in
theorem Conjectures.Bsd.ClosureHwSqrtCoverUniformK : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → 0 ≤ K → C * (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 2) * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 2) / 2) ≤ 20 * K → G.g ^ 2 / 500000 ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2 → (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ L.reward R χ ≤ C * (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 2) * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 2) / 2) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 8 * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → 0 < Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) → ∃ K : ℝ, 3200 ≤ K ∧ ∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ (∀ (p : Nat.Primes), Real.exp ((Conjectures.Bsd.SeedTests.Window.logp p + 2) / 2) = Real.exp 1 * Real.exp (Conjectures.Bsd.SeedTests.Window.logp p / 2) ∧ Real.exp (Conjectures.Bsd.SeedTests.Window.logp p / 2) ^ 2 = Real.exp (Conjectures.Bsd.SeedTests.Window.logp p) ∧ 0 < Conjectures.Bsd.SeedTests.Window.logp p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hKF
    obtain ⟨C, hC, hfin⟩ :=
      Conjectures.Bsd.ClosureHwFinalAggregationLedger.1 S hKF
    refine ⟨C, hC, ?_⟩
    intro θ R hR I E _ _ L _ hL r G K χ hr hK hM hg
    have hLB0 : 0 ≤ layoutBlemish L :=
      (Conjectures.Bsd.ClosureHwFinalAggregationLedger.2 L G K).2.2.2
    have hLB : layoutBlemish L ≤
        8 * ∑ i, buy (L.slot i) * loss (L.slot i) L.d :=
      layoutBlemish_le_buy L
    have hRBle : C * (logp L.ret.p + L.ret.gap + 2) *
          exp ((logp L.ret.p + 2) / 2) * (layoutBlemish L / 16) ≤
        K * layoutBlemish L +
          2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) := by
      have h1 : C * (logp L.ret.p + L.ret.gap + 2) *
            exp ((logp L.ret.p + 2) / 2) * (layoutBlemish L / 16) ≤
          (20 * K) * (layoutBlemish L / 16) :=
        mul_le_mul_of_nonneg_right hM (div_nonneg hLB0 (by norm_num))
      have h2 : K * layoutBlemish L ≤
          K * (8 * ∑ i, buy (L.slot i) * loss (L.slot i) L.d) :=
        mul_le_mul_of_nonneg_left hLB hK
      linarith only [h1, h2]
    have hcmp : C * (logp L.ret.p + L.ret.gap + 2) *
          exp ((logp L.ret.p + 2) / 2) * (layoutBlemish L / 16) +
          G.g ^ 2 / 500000 ≤
        (∑ i : I × Bool, G.charge * rush L.d none) +
          K * layoutBlemish L +
          2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) +
          G.charge / 2 := by
      linarith only [hRBle, hg]
    obtain ⟨hcert, -, -, -, hreward⟩ := hfin θ R hR L hL G K χ hr hK hcmp
    exact ⟨hcert, hreward, hLB⟩
  · intro S hKF
    obtain ⟨C, hC, hfin⟩ :=
      Conjectures.Bsd.ClosureHwFinalAggregationLedger.1 S hKF
    refine ⟨C, hC, ?_⟩
    intro θ R hR I E _ _ L _ hL r G χ hr hden
    have hLB0 : 0 ≤ layoutBlemish L :=
      (Conjectures.Bsd.ClosureHwFinalAggregationLedger.2 L G 0).2.2.2
    have hlogp := (logp_pos L.ret.p).le
    have hgap := gap_nonneg L.ret
    set RB : ℝ := C * (logp L.ret.p + L.ret.gap + 2) *
      exp ((logp L.ret.p + 2) / 2) * (layoutBlemish L / 16) with hRBdef
    have hRB0 : 0 ≤ RB :=
      mul_nonneg (mul_nonneg (mul_nonneg hC.le
        (by linarith only [hlogp, hgap])) (exp_pos _).le)
        (div_nonneg hLB0 (by norm_num))
    set den : ℝ := layoutBlemish L +
      2 * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) with hdendef
    have hden' : 0 < den := hden
    set K : ℝ := 3200 + (RB + G.g ^ 2 / 500000) / den with hKdef
    have hfrac : 0 ≤ (RB + G.g ^ 2 / 500000) / den :=
      div_nonneg (add_nonneg hRB0 (by positivity)) hden'.le
    have hK3200 : 3200 ≤ K := by linarith only [hfrac]
    have hK0 : 0 ≤ K := by linarith only [hK3200]
    have hcharge : 0 ≤ G.charge := G.charge_nonneg hr
    have hrush0 : 0 ≤ ∑ i : I × Bool, G.charge * rush L.d none := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hrush : rush L.d none = 16 * L.d.fee := rfl
      rw [hrush]
      exact mul_nonneg hcharge (mul_nonneg (by norm_num) (fee_nonneg L.d))
    have hKden : K * den = 3200 * den + (RB + G.g ^ 2 / 500000) := by
      rw [hKdef]
      field_simp
    have hcmp : RB + G.g ^ 2 / 500000 ≤
        (∑ i : I × Bool, G.charge * rush L.d none) +
          K * layoutBlemish L +
          2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) +
          G.charge / 2 := by
      have h1 : K * layoutBlemish L +
            2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) =
          K * den := by
        rw [hdendef]
        ring
      linarith only [h1, hKden, hrush0, hcharge, hden']
    obtain ⟨hcert, -, -, -, -⟩ := hfin θ R hR L hL G K χ hr hK0 hcmp
    exact ⟨K, hK3200, hcert⟩
  · intro p
    refine ⟨?_, ?_, logp_pos p⟩
    · rw [← Real.exp_add]
      congr 1
      ring
    · rw [pow_two, ← Real.exp_add]
      congr 1
      ring

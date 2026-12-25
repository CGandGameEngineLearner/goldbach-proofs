import Mathlib
import Conjectures.Bsd.ClosureHwPairFiberTentKernel
import Conjectures.Bsd.ClosureHwGearGainBracketUpper
import Conjectures.Bsd.ClosureHwTourSlackAllocation
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Gear debit conditional absorption with pair-sum final aggregation
for the two-color scalar bound behind `ClutchGameSupply`.  The
reward term in the scalar comparison is the pair sum
`(Cp / 5) * sum over slot pairs of m_j m_k b_j b_k exp ((x_k-x_j)/2)`
with `Cp` depending only on `S`, replacing the band-split factor
unbounded in the return; the debit constant uses
`g <= (r + m) * exp (-(r / m))` from the gear bracket in place of
the unproved `g <= r`.  The remaining obstruction is the uniform
comparison of the pair sum against cover/cost budgets and absorption
of the debit constant by charge/rush. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwGearDebitPairAggregationAux

lemma strip_b_ge (q : Strip) : 1000 ≤ q.b := by
  have h := q.bank
  have hc := q.clip
  linarith only [h, hc]

lemma coeff_absorb (q q' : Strip) :
    q.m * q'.m * q.b * q'.b + 3 * (q.m * q'.m) ≤
      2 * (q.m * q'.m * q.b * q'.b) := by
  have hb : (1000 : ℝ) ≤ q.b := strip_b_ge q
  have hb' : (1000 : ℝ) ≤ q'.b := strip_b_ge q'
  have hmm : (0 : ℝ) ≤ q.m * q'.m :=
    mul_nonneg q.weight.le q'.weight.le
  have hprod : (3 : ℝ) ≤ q.b * q'.b := by
    calc (3 : ℝ) ≤ 1000 * 1000 := by norm_num
      _ ≤ q.b * q'.b :=
          mul_le_mul hb hb' (by norm_num) (by linarith only [hb])
  have h1 : 3 * (q.m * q'.m) ≤ (q.m * q'.m) * (q.b * q'.b) := by
    rw [mul_comm 3 (q.m * q'.m)]
    exact mul_le_mul_of_nonneg_left hprod hmm
  have h2 : q.m * q'.m * q.b * q'.b = (q.m * q'.m) * (q.b * q'.b) := by
    ring
  linarith only [h1, h2]

lemma coeff_nonneg (q q' : Strip) :
    (0 : ℝ) ≤ q.m * q'.m * q.b * q'.b + 3 * (q.m * q'.m) := by
  have hb : (0 : ℝ) ≤ q.b := by linarith only [strip_b_ge q]
  have hb' : (0 : ℝ) ≤ q'.b := by linarith only [strip_b_ge q']
  have h1 : (0 : ℝ) ≤ q.m * q'.m * q.b * q'.b :=
    mul_nonneg (mul_nonneg (mul_nonneg q.weight.le q'.weight.le) hb) hb'
  have h2 : (0 : ℝ) ≤ 3 * (q.m * q'.m) :=
    mul_nonneg (by norm_num) (mul_nonneg q.weight.le q'.weight.le)
  linarith only [h1, h2]

lemma layoutBlemish_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ layoutBlemish L := by
  unfold layoutBlemish
  refine Finset.sum_nonneg fun i _ => ?_
  exact (Conjectures.Bsd.ClosureHwClutchScalarKmono.1 (L.slot i) L.d).1

lemma alloc_sum {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} (G : Gear r) (K : ℝ) :
    (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) =
      (∑ i : I × Bool, G.charge * rush L.d none) + K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) -
        ∑ i, recipeEdge L.d G * (L.slot i).mass := by
  have h1 : (∑ i : I × Bool, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) =
      (∑ i : I × Bool, G.charge * rush L.d none) +
        (∑ i : I × Bool, K * (blemish (L.slot i) +
          2 * buy (L.slot i) * loss (L.slot i) L.d)) -
        ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass := by
    calc (∑ i : I × Bool, (G.charge * rush L.d none +
            K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d) -
            recipeEdge L.d G * (L.slot i).mass))
        = (∑ i : I × Bool, (G.charge * rush L.d none +
            K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d))) -
            ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass :=
          Finset.sum_sub_distrib (s := (Finset.univ : Finset (I × Bool))) _ _
      _ = (∑ i : I × Bool, G.charge * rush L.d none) +
            (∑ i : I × Bool, K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d)) -
            ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass := by
          rw [Finset.sum_add_distrib]
  have h2 : (∑ i : I × Bool, K * (blemish (L.slot i) +
        2 * buy (L.slot i) * loss (L.slot i) L.d)) =
      K * layoutBlemish L +
        2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
    calc (∑ i : I × Bool, K * (blemish (L.slot i) +
            2 * buy (L.slot i) * loss (L.slot i) L.d))
        = ∑ i : I × Bool, (K * blemish (L.slot i) +
            2 * K * (buy (L.slot i) * loss (L.slot i) L.d)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : I × Bool, K * blemish (L.slot i)) +
            ∑ i : I × Bool, 2 * K * (buy (L.slot i) * loss (L.slot i) L.d) :=
          Finset.sum_add_distrib (s := (Finset.univ : Finset (I × Bool)))
      _ = K * layoutBlemish L +
            2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
          unfold layoutBlemish
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1, h2]
  ring

lemma epsilon_debit {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (S : Set Nat.Primes) (hL : L.Legal S) {r : ℝ} (G : Gear r)
    (ε : ℝ) (hε : 0 < ε) :
    (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      ε * L.cover + G.g ^ 2 / (1000000 * ε) := by
  obtain ⟨hA2, hmass_le, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverDebitAggregate.1 L S hL
  obtain ⟨hedge0, hedge_le, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverDebitAggregate.2.1 L S hL G
  have hmass_nonneg : 0 ≤ ∑ j, (L.slot j).mass := by
    have h := (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L
      (fun _ => 0)).2.2.1
    unfold Layout.mass at h
    exact h
  set A : ℝ := ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
    (L.slot (i, false)).ℓ with hAdef
  have hdebit_eq : (∑ i, recipeEdge L.d G * (L.slot i).mass) =
      recipeEdge L.d G * (∑ j, (L.slot j).mass) := by
    rw [Finset.mul_sum]
  have hdebit_gA : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      G.g * A / 500 := by
    rw [hdebit_eq]
    have h := mul_le_mul hedge_le hmass_le hmass_nonneg G.hg.le
    linarith only [h]
  have hyoung : G.g * A / 500 ≤ ε * L.cover + G.g ^ 2 / (1000000 * ε) := by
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

end ClosureHwGearDebitPairAggregationAux

open ClosureHwGearDebitPairAggregationAux in
theorem Conjectures.Bsd.ClosureHwGearDebitPairAggregation : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ Cp : ℝ, 0 < Cp ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → 0 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ((Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 + (1 - ε) * L.cover + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ → ((Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) / 2 + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 + (1 / 2 - ε) * L.cover + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / 2 → (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ L.reward R χ ≤ ((Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r := by
  intro S hKF
  obtain ⟨Cp, Cz, hCp, hCz, n, hmain⟩ :=
    Conjectures.Bsd.ClosureHwPairFiberTentKernel S hKF
  refine ⟨Cp, hCp, fun θ => ?_⟩
  obtain ⟨R, hgauss, hpair⟩ := hmain θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L _ hL r G K χ hr hK ε hε hεhalf hcmp1 hcmp2
  classical
  -- pair-sum reward bound
  have hpart : L.reward R χ =
      ∑ j, ∑ k, (∑ a ∈ (Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k)),
        (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) := by
    unfold Layout.reward
    calc (∑ a, (L.slot (L.step a).low).reward (L.slot (L.step a).high)
            L.d R χ (L.step a).q)
        = ∑ jk ∈ (Finset.univ : Finset (I × Bool)) ×ˢ
              (Finset.univ : Finset (I × Bool)),
            ∑ a ∈ Finset.univ.filter
                (fun a => ((L.step a).low, (L.step a).high) = jk),
              (L.slot (L.step a).low).reward (L.slot (L.step a).high)
                L.d R χ (L.step a).q :=
          (Finset.sum_fiberwise_of_maps_to
            (g := fun a => ((L.step a).low, (L.step a).high))
            (fun a _ => Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
            (fun a => (L.slot (L.step a).low).reward
              (L.slot (L.step a).high) L.d R χ (L.step a).q)).symm
      _ = ∑ j, ∑ k, (∑ a ∈ (Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k)),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr ?_ fun a ha => ?_
          · refine Finset.filter_congr fun a _ => ?_
            constructor
            · intro h1
              exact ⟨(Prod.ext_iff.mp h1).1, (Prod.ext_iff.mp h1).2⟩
            · rintro ⟨h1, h2⟩
              exact Prod.ext h1 h2
          · rw [Finset.mem_filter] at ha
            rw [ha.2.1, ha.2.2]
  have hreward : L.reward R χ ≤
      (Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m *
          (L.slot j).b * (L.slot k).b) *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
    have hsum_exp : L.reward R χ ≤
        (Cp / 10) * ∑ j, ∑ k, (((L.slot j).m * (L.slot k).m *
            (L.slot j).b * (L.slot k).b) +
          3 * ((L.slot j).m * (L.slot k).m)) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hfib := (hpair L hL χ j k).2.2.1
      have hkern := (hpair L hL χ j k).2.2.2.2.2.1
      have hc := coeff_nonneg (L.slot j) (L.slot k)
      have h1 := mul_le_mul_of_nonneg_left hkern hc
      refine hfib.trans ?_
      calc (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
              3 * ((L.slot j).m * (L.slot k).m)) *
            kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x)
          ≤ (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
              3 * ((L.slot j).m * (L.slot k).m)) *
            (Cp * Real.exp (((L.slot k).x - (L.slot j).x) / 2) / 10) := h1
        _ = (Cp / 10) * ((((L.slot j).m * (L.slot k).m * (L.slot j).b *
              (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)) := by ring
    refine hsum_exp.trans ?_
    have hCp10 : (0 : ℝ) ≤ Cp / 10 := by linarith only [hCp]
    calc (Cp / 10) * ∑ j, ∑ k, (((L.slot j).m * (L.slot k).m *
              (L.slot j).b * (L.slot k).b) +
            3 * ((L.slot j).m * (L.slot k).m)) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
        ≤ (Cp / 10) * ∑ j, ∑ k, (2 * ((L.slot j).m * (L.slot k).m *
              (L.slot j).b * (L.slot k).b)) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hCp10
          refine Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right
            (coeff_absorb (L.slot j) (L.slot k)) (Real.exp_pos _).le
      _ = (Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m *
              (L.slot j).b * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  -- gear bound and debit constant
  have hgear := Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr
  have hg_bound : G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) :=
    hgear.2.2.1
  have hcharge_lo : 2 * r ≤ G.charge := hgear.2.2.2.1
  have hcharge_hi : G.charge ≤ 15 * r := hgear.2.2.2.2.1
  have hdebit_eps := epsilon_debit L S hL G ε hε
  have hconst : G.g ^ 2 / (1000000 * ε) ≤
      ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) := by
    have hsq : G.g ^ 2 ≤ ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 :=
      pow_le_pow_left₀ G.hg.le hg_bound 2
    have hden : (0 : ℝ) < 1000000 * ε := by
      have h1 : (0 : ℝ) < 1000000 := by norm_num
      exact mul_pos h1 hε
    calc G.g ^ 2 / (1000000 * ε)
        = G.g ^ 2 * (1000000 * ε)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 *
            (1000000 * ε)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hden.le)
      _ = ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
            (1000000 * ε) := (div_eq_mul_inv _ _).symm
  have hdebit : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      ε * L.cover +
        ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) := by
    linarith only [hdebit_eps, hconst]
  -- final aggregation
  have hLB0 := layoutBlemish_nonneg L
  obtain ⟨-, -, hpeak, -, hwind_lo, hwind_hi⟩ :=
    Conjectures.Bsd.ClosureHwTourSlackAllocation.1 L.d
  have hcharge : 0 ≤ G.charge := G.charge_nonneg hr
  have hslack : G.charge / 2 ≤
      G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
        K * layoutBlemish L / 4 := by
    have h1 : G.charge / 2 ≤
        G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) := by
      have h2 := mul_le_mul_of_nonneg_left hpeak hcharge
      have h3 : G.charge * (1 / 2) ≤ G.charge * wind L.d :=
        mul_le_mul_of_nonneg_left hwind_lo hcharge
      linarith only [h2, h3]
    have h4 : 0 ≤ K * layoutBlemish L / 4 :=
      div_nonneg (mul_nonneg hK hLB0) (by norm_num)
    linarith only [h1, h4]
  have hscalar : wind L.d *
      (L.reward R χ - L.cover - K * layoutError L θ) ≤
      (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) +
      (G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
        K * layoutBlemish L / 4) := by
    rw [alloc_sum L G K]
    by_cases hb : 0 ≤ L.reward R χ - L.cover - K * layoutError L θ
    · have hwind_le : wind L.d *
          (L.reward R χ - L.cover - K * layoutError L θ) ≤
          (Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m *
              (L.slot j).b * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) -
            L.cover - K * layoutError L θ := by
        have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            L.reward R χ - L.cover - K * layoutError L θ :=
          mul_le_of_le_one_left hb hwind_hi
        linarith only [h1, hreward]
      linarith only [hwind_le, hcmp1, hdebit, hslack]
    · push_neg at hb
      have hwind_le : wind L.d *
          (L.reward R χ - L.cover - K * layoutError L θ) ≤
          ((Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m *
              (L.slot j).b * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) -
            L.cover - K * layoutError L θ) / 2 := by
        have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            (1 / 2) * (L.reward R χ - L.cover - K * layoutError L θ) :=
          mul_le_mul_of_nonpos_right hwind_lo hb.le
        linarith only [h1, hreward]
      linarith only [hwind_le, hcmp2, hdebit, hslack]
  obtain ⟨hcert, -⟩ :=
    Conjectures.Bsd.ClosureHwTourSlackAllocation.2.2 L G R χ K hr hK hscalar
  exact ⟨hcert, hscalar, hreward, hdebit, hg_bound, hcharge_lo,
    hcharge_hi⟩

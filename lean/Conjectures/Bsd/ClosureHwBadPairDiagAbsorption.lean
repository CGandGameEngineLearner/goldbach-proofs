import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDecomposition
import Conjectures.Bsd.ClosureHwSpanNoBadPair

/- Diag absorption of the bad-pair sum for the two-color scalar bound
behind `ClutchGameSupply`: the span bound and the taxLog threshold
absorb every bad pair into the diag Cauchy term, with the delta
interpolation endpoints quantified.  The diag term against the
layoutBlemish budget remains the obstruction. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

open ClosureHwBadPairDecompositionAux in
theorem Conjectures.Bsd.ClosureHwBadPairDiagAbsorption : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ δ : ℝ, 0 < δ → δ < 2 → (∑ j, ∑ k, if (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) < Real.exp (((L.slot k).x - (L.slot j).x) / 2) then (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0) ≤ (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ)) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ L.reward R χ ≤ (4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2) ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ L.reward R χ ≤ 2 * C * Real.exp (Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2)) * L.cover + 4 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, (L.slot j).diag L.d) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwBadPairDecomposition S hKF
  obtain ⟨C2, -, hθ2⟩ :=
    Conjectures.Bsd.ClosureHwSpanNoBadPair S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  obtain ⟨R2, -, hlay2⟩ := hθ2 θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ
  classical
  have hspan : ∀ j k : I × Bool,
      ((L.slot k).x - (L.slot j).x) < (logp L.ret.p + L.ret.gap) :=
    (hlay2 L hL χ).2.2.1
  have hdiag_sum : (∑ j, ∑ k,
        Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) =
      (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    exact Real.sqrt_mul (diag_nonneg (L.slot j) L.d) _
  have hgen : ∀ δ : ℝ, 0 < δ → δ < 2 →
      (∑ j, ∑ k, if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
          Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
        then (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0) ≤
        (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log (2 / δ)) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧
      L.reward R χ ≤ (4 * C / δ) * L.cover +
        (2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log (2 / δ)) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    intro δ hδ hδ2
    have hdec := hlay L hL χ δ hδ
    have hfiber_bound : ∀ j k : I × Bool,
        max (L.slot j).ℓ (L.slot k).ℓ < δ →
        Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) →
        (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
          2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b *
            (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
      fun j k h1 h2 => (hdec.2.2.1 j k h1 h2).2.2.2.2
    have htax_gt : ∀ j k : I × Bool,
        max (L.slot j).ℓ (L.slot k).ℓ < δ →
        Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) →
        Real.log (2 / δ) < (L.slot j).taxLog L.d ∧
          Real.log (2 / δ) < (L.slot k).taxLog L.d :=
      fun j k h1 h2 => ⟨(hdec.2.2.1 j k h1 h2).1,
        (hdec.2.2.1 j k h1 h2).2.1⟩

    have hlogδ_pos : (0 : ℝ) < Real.log (2 / δ) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hδ]
      linarith only [hδ2]
    have hcoeff_nonneg : (0 : ℝ) ≤
        2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ) := by
      apply div_nonneg _ hlogδ_pos.le
      positivity
    have hpoint_bad : ∀ j k : I × Bool,
        (if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
            Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
              Real.exp (((L.slot k).x - (L.slot j).x) / 2)
          then (∑ a ∈ Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k),
              (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0) ≤
          (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
            Real.log (2 / δ)) *
            Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by
      intro j k
      by_cases hbad : max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
          Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
      · rw [if_pos hbad]
        obtain ⟨htaxj, htaxk⟩ := htax_gt j k hbad.1 hbad.2
        have hsqrt_tax_ge : Real.log (2 / δ) ≤
            Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) := by
          calc Real.log (2 / δ)
              = Real.sqrt ((Real.log (2 / δ)) ^ 2) :=
                (Real.sqrt_sq hlogδ_pos.le).symm
            _ ≤ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) :=
                Real.sqrt_le_sqrt (by
                  nlinarith only [mul_pos (sub_pos.mpr htaxj)
                    (sub_pos.mpr htaxk),
                    mul_pos hlogδ_pos (sub_pos.mpr htaxj),
                    mul_pos hlogδ_pos (sub_pos.mpr htaxk)])
        have hccmin_nonneg : (0 : ℝ) ≤
            ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              min (L.slot j).ℓ (L.slot k).ℓ :=
          mul_nonneg (cc_nonneg (L.slot j) (L.slot k))
            (le_min (L.slot j).pos.le (L.slot k).pos.le)
        have hdiag_ge :
            ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
                min (L.slot j).ℓ (L.slot k).ℓ * Real.log (2 / δ) ≤
              Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by
          calc ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
                  min (L.slot j).ℓ (L.slot k).ℓ * Real.log (2 / δ)
              ≤ ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
                  min (L.slot j).ℓ (L.slot k).ℓ *
                  Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) :=
                mul_le_mul_of_nonneg_left hsqrt_tax_ge hccmin_nonneg
            _ ≤ Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
                sqrt_diag_ge (L.slot j) (L.slot k) L.d
        have hexp_le : Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤
            Real.exp ((logp L.ret.p + L.ret.gap) / 2) :=
          Real.exp_le_exp.mpr (by linarith only [hspan j k])
        calc (∑ a ∈ Finset.univ.filter
                (fun a => (L.step a).low = j ∧ (L.step a).high = k),
                (L.slot j).reward (L.slot k) L.d R χ (L.step a).q)
            ≤ 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b *
                (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ *
                Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
              hfiber_bound j k hbad.1 hbad.2
          _ ≤ 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b *
                (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ *
                Real.exp ((logp L.ret.p + L.ret.gap) / 2) :=
              mul_le_mul_of_nonneg_left hexp_le (by
                have h1 : (0 : ℝ) ≤ 2 * C * ((L.slot j).m * (L.slot k).m *
                    (L.slot j).b * (L.slot k).b) *
                    min (L.slot j).ℓ (L.slot k).ℓ := by
                  apply mul_nonneg _ (le_min (L.slot j).pos.le (L.slot k).pos.le)
                  exact mul_nonneg (mul_nonneg (by norm_num) hC.le)
                    (cc_nonneg (L.slot j) (L.slot k))
                exact h1)
          _ = (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
                Real.log (2 / δ)) *
                (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
                  min (L.slot j).ℓ (L.slot k).ℓ * Real.log (2 / δ)) := by
              field_simp
          _ ≤ (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
                Real.log (2 / δ)) *
                Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
              mul_le_mul_of_nonneg_left hdiag_ge hcoeff_nonneg
      · rw [if_neg hbad]
        exact mul_nonneg hcoeff_nonneg (Real.sqrt_nonneg _)
    have hbad_le : (∑ j, ∑ k, if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
            Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
              Real.exp (((L.slot k).x - (L.slot j).x) / 2)
          then (∑ a ∈ Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k),
              (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0) ≤
        (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log (2 / δ)) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
      calc (∑ j, ∑ k, if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
              Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
                Real.exp (((L.slot k).x - (L.slot j).x) / 2)
            then (∑ a ∈ Finset.univ.filter
                (fun a => (L.step a).low = j ∧ (L.step a).high = k),
                (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0)
          ≤ ∑ j, ∑ k, (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
                Real.log (2 / δ)) *
                Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
            Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => hpoint_bad j k
        _ = (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
              Real.log (2 / δ)) *
              (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
            rw [← hdiag_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    refine ⟨hbad_le, ?_⟩
    have heq : (2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log (2 / δ)) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 =
        2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 +
          (2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
            Real.log (2 / δ)) *
            (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by ring
    linarith only [hdec.1, hbad_le, heq]
  have hcauchy : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, (L.slot j).diag L.d) :=
    (hlay L hL χ 1 one_pos).2.1
  have hδ1 := (hgen 1 one_pos (by norm_num)).2
  have hcor1 : L.reward R χ ≤ 4 * C * L.cover +
      (2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
        Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    have heq1 : (4 * C / (1 : ℝ)) * L.cover = 4 * C * L.cover := by ring
    have heq2 : Real.log (2 / (1 : ℝ)) = Real.log 2 := by norm_num
    rw [heq1, heq2] at hδ1
    exact hδ1
  set E : ℝ := Real.exp ((logp L.ret.p + L.ret.gap) / 2) with hEdef
  have hEpos : (0 : ℝ) < E := Real.exp_pos _
  have hδ0pos : (0 : ℝ) < 2 * Real.exp (-E) := by positivity
  have hδ0lt : 2 * Real.exp (-E) < 2 := by
    have h1 : Real.exp (-E) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith only [hEpos]
    linarith only [h1]
  have hδ0 := (hgen (2 * Real.exp (-E)) hδ0pos hδ0lt).2
  have hcor2 : L.reward R χ ≤
      2 * C * Real.exp (Real.exp ((logp L.ret.p + L.ret.gap) / 2)) *
        L.cover + 4 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    have hlogδ0 : Real.log (2 / (2 * Real.exp (-E))) = E := by
      have harg : 2 / (2 * Real.exp (-E)) = Real.exp E := by
        rw [Real.exp_neg]
        field_simp
      rw [harg, Real.log_exp]
    have hcover_eq : (4 * C / (2 * Real.exp (-E))) * L.cover =
        2 * C * Real.exp E * L.cover := by
      rw [Real.exp_neg]
      field_simp
      ring
    have hdiag_eq : (2 * C + 2 * C * E / Real.log (2 / (2 * Real.exp (-E)))) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 =
        4 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
      rw [hlogδ0]
      field_simp
      ring
    rw [hcover_eq, hdiag_eq] at hδ0
    exact hδ0
  exact ⟨hgen, hcor1, hcor2, hcauchy⟩

import Conjectures.Goldbach.LayerdataBudgetOfficialBridge.MobiusFrozenLayerDecomposition
import Conjectures.Goldbach.LayerdataBudgetOfficialBridge.MobiusGlobalQuadraticReduction

/-!
Round 35 core bridge.  The migrated quadratic reduction already proves that a
uniform corrected-weight average, with the explicit `globalError` reserve,
implies the frozen finite loss.  This file identifies that conclusion with the
official `OfficialTarget` statement.  It does not assert the missing corrected
average estimate.
-/
namespace MobiusRound35CoreOfficialBridge20261220

open scoped BigOperators
open MobiusFrozenLayer20261215
open MobiusWeightedFiberReduction
open MobiusStrictSupport
open MobiusGlobalQuadraticReduction

theorem officialTarget_of_eventual_corrected_average
    (haverage : ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N → ∀ E : Finset ℕ, E ⊆ layers N →
        (∑ s ∈ E, correctedWeightLayer N s) ≤
          (roughMass N : ℝ) / 6 - globalError N) :
    OfficialTarget := by
  rcases haverage with ⟨N₀, hN₀, hN⟩
  have hfreeze :=
    MobiusGlobalQuadraticReduction.frozen_statement_of_eventual_corrected_average
      N₀ hN₀ hN
  rcases hfreeze with ⟨N₁, hN₁, hNfreeze⟩
  refine ⟨N₁, hN₁, ?_⟩
  intro N hge heven
  simpa [centralI, stripF, layer, actualM] using hNfreeze N hge heven

theorem officialTarget_of_eventual_strict_weight_average
    (haverage : ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N → ∀ E : Finset ℕ, E ⊆ layers N →
        (∑ s ∈ E, strictWeightLayer N s) ≤
          (roughMass N : ℝ) / 6) :
    OfficialTarget := by
  rcases haverage with ⟨N₀, hN₀, hN⟩
  have hfreeze :=
    MobiusStrictSupport.frozen_statement_of_eventual_strict_weight_average
      N₀ hN₀ hN
  rcases hfreeze with ⟨N₁, hN₁, hNfreeze⟩
  refine ⟨N₁, hN₁, ?_⟩
  intro N hge heven
  simpa [centralI, stripF, layer, actualM] using hNfreeze N hge heven


end MobiusRound35CoreOfficialBridge20261220

theorem Conjectures.Goldbach.LayerdataBudgetOfficialBridge :
    let h : ℝ → ℝ := fun x => (-1633/192 : ℝ)*x + (4805/192 : ℝ)*x^2 + (-733/24 : ℝ)*x^3 + (625/48 : ℝ)*x^4
  let arithmeticWeight : ℕ → ℝ := fun b => ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) * h (Real.log ((b / d : ℕ) : ℝ) / Real.log (b : ℝ))
  let generalizedMangoldt : ℕ → ℕ → ℝ := fun b j => ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((b / d : ℕ) : ℝ)^j
  let fixedDenominatorMoment : ℕ → ℕ → ℝ → ℝ := fun b j L => generalizedMangoldt b j / L^j
  let quadraticPolynomial : ℕ → ℝ → ℝ := fun j u => 1 + (j : ℝ)*u + ((j : ℝ)*((j : ℝ)+1)/2)*u^2
  let quadraticWeight : ℕ → ℝ → ℝ → ℝ := fun b L u => (-1633/192 : ℝ)*fixedDenominatorMoment b 1 L*quadraticPolynomial 1 u + (4805/192 : ℝ)*fixedDenominatorMoment b 2 L*quadraticPolynomial 2 u + (-733/24 : ℝ)*fixedDenominatorMoment b 3 L*quadraticPolynomial 3 u + (625/48 : ℝ)*fixedDenominatorMoment b 4 L*quadraticPolynomial 4 u
  let centralPrimes : ℕ → Finset ℕ := fun N => ((Finset.range N).filter Nat.Prime).filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
  let layers : ℕ → Finset ℕ := fun N => (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)
  let fiber : ℕ → ℕ → Finset ℕ := fun N s => (centralPrimes N).filter (fun p => (N-p).minFac = s)
  let strictFiber : ℕ → ℕ → Finset ℕ := fun N s => (fiber N s).filter (fun p => ¬ s ∣ (N-p)/s)
  let roughMass : ℕ → ℕ := fun N => ((centralPrimes N).filter (fun p => N < (N-p).minFac^5)).card
  let layerLog : ℕ → ℕ → ℝ := fun N s => Real.log (N : ℝ) - Real.log (s : ℝ)
  let defect : ℕ → ℕ → ℝ := fun N p => Real.log (N : ℝ) - Real.log ((N-p : ℕ) : ℝ)
  let relativeDefect : ℕ → ℕ → ℕ → ℝ := fun N s p => defect N p / layerLog N s
  let errorScale : ℕ → ℝ := fun N => (17305/48 : ℝ) * (5*Real.log 3/(4*Real.log (N : ℝ)))^3
  let globalError : ℕ → ℝ := fun N => (N : ℝ)*errorScale N
  let strictWeightLayer : ℕ → ℕ → ℝ := fun N s => ∑ p ∈ strictFiber N s, arithmeticWeight ((N-p)/s)
  let correctedWeightLayer : ℕ → ℕ → ℝ := fun N s => ∑ p ∈ strictFiber N s, quadraticWeight ((N-p)/s) (layerLog N s) (relativeDefect N s p)
  let strictBudget : Prop := ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → ∀ E : Finset ℕ, E ⊆ layers N → (∑ s ∈ E, strictWeightLayer N s) ≤ (roughMass N : ℝ)/6
  let correctedBudget : Prop := ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → ∀ E : Finset ℕ, E ⊆ layers N → (∑ s ∈ E, correctedWeightLayer N s) ≤ (roughMass N : ℝ)/6 - globalError N
  let officialConclusion : Prop := ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → let P := (Finset.range N).filter Nat.Prime
    let I := P.filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
    let M := (I.filter (fun p => N < (N-p).minFac^5)).card
    let F := (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)
    (∑ s ∈ F, max 0 (-(∑ p ∈ I.filter (fun p => (N-p).minFac = s), (ArithmeticFunction.moebius (N-p) : ℝ)))) ≤ (M : ℝ)/6
  (strictBudget → officialConclusion) ∧ (correctedBudget → officialConclusion) := by
  dsimp only
  constructor
  · intro hbudget
    exact MobiusRound35CoreOfficialBridge20261220.officialTarget_of_eventual_strict_weight_average hbudget
  · intro hbudget
    exact MobiusRound35CoreOfficialBridge20261220.officialTarget_of_eventual_corrected_average hbudget

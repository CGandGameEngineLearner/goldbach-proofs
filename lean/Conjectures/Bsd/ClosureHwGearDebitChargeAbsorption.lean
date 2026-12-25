import Mathlib
import Conjectures.Bsd.ClosureHwMeetTrapezoidFiber
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwGearDebitRegime
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwClutchScalarKmono

open Finset Conjectures.Bsd
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open OAI.NumberTheory.RankCircuits.Assembly

namespace PairBudget

private lemma debit {d g m a c ε : ℝ}
    (pd : 0 ≤ d) (dg : d ≤ g) (ma : m ≤ a/500) (ac : a^2 ≤ c)
    (pa : 0 ≤ a) (pe : 0 < ε) :
    d*m ≤ ε*c + g^2 / (1000000*ε) := by
  refine (mul_le_mul_of_nonneg_left ma pd).trans
    ((mul_le_mul_of_nonneg_right dg (by positivity : 0 ≤ a / 500)).trans ?_)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (1000 * ε * a - g),
    mul_le_mul_of_nonneg_left ac (sq_nonneg ε)]

end PairBudget

theorem Conjectures.Bsd.ClosureHwGearDebitChargeAbsorption : (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → ∀ ε : ℝ, 0 < ε → (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) ∧ (G.m ≤ r → (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + r ^ 2 / (1000000 * ε) ∧ G.g ≤ r ∧ (r ≤ 250000 → G.g ^ 2 / 500000 ≤ G.charge / 2)) ∧ (r ≤ G.m → (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + (2 * G.m * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) ∧ G.g ≤ 2 * G.m * Real.exp (-(r / G.m))) ∧ G.g ≤ G.m ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r) := by
  intro I E _ _ _ L S legal r G hr ε pe
  obtain ⟨a,b,c,d,_,f,g,_,_,_,h⟩ := ClosureHwGearDebitRegime G hr
  obtain ⟨cover,mass,_⟩ := ClosureHwCoverDebitAggregate.1 L S legal
  obtain ⟨pd,dg,_⟩ := ClosureHwCoverDebitAggregate.2.1 L S legal G
  have price (u : ℝ) (bound : G.g ≤ u) :
      (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + u^2 / (1000000*ε) := by
    rw [← mul_sum]
    exact PairBudget.debit pd (dg.trans bound) mass cover (sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (L.slot _).weight.le (zero_le_one.trans (L.slot _).bank_one))
        (L.slot _).pos.le) pe
  exact ⟨price _ a, fun y => ⟨price _ (c y),c y,h y⟩,
    fun y => ⟨price _ (d y),d y⟩,b,f,g⟩

import Conjectures.Bsd.ClosureDotPort02.C15MetricPlaceNorms
import Conjectures.Bsd.ClosurePlaceIntegralOfFin

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Source RankCircuits/Place/Basic, blob 8a5323228106bbca0f6c8056d2fe8a975793ba90.
-- Actual finite-place integrality and common denominator support.
-- The cofinite assertion is the prime-level form used by the metric costs.
-- PC verification pending.
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.MetricCarrier

open Conjectures.Bsd.SeedPlace NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K]

theorem integral_of_fin {x : K} (hx : ∀ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ ≤ 1) :
    IsIntegral ℤ x := by
  apply Conjectures.Bsd.ClosurePlaceIntegralOfFin
  intro p hp v
  let q : Nat.Primes := ⟨p, hp.out⟩
  exact hx q (show FinEmb K q from v)

lemma integral_multiple (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple

lemma cofinite_fin_norm_le_one (x : K) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : FinEmb K p, ‖v x‖ ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n*x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  simpa [hu, norm_mul] using h

end Conjectures.Bsd.SeedEcTower.MetricCarrier

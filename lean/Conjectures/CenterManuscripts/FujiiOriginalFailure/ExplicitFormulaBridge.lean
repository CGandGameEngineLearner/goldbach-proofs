import Conjectures.CenterManuscripts.FujiiOriginalFailure.Basic
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

open Filter Asymptotics MeasureTheory
open scoped Topology

private theorem exp_sqrt_log_isBigO_div_pow {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ => x * Real.exp (-c * Real.sqrt (Real.log x)))
      =O[atTop] (fun x : ℝ => x / (Real.log x) ^ (4 : ℕ)) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hsq : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hexp := (isLittleO_exp_neg_mul_rpow_atTop hc (-8)).isBigO.comp_tendsto hsq
  have hpow : (fun x : ℝ => (Real.sqrt (Real.log x)) ^ (-8 : ℝ))
      =ᶠ[atTop] (fun x : ℝ => ((Real.log x) ^ (4 : ℕ))⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx
    change (Real.sqrt (Real.log x)) ^ (-8 : ℝ) = _
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hl]
    congr 1
    have he : (1 / 2 : ℝ) * 8 = (4 : ℕ) := by norm_num
    rw [he, Real.rpow_natCast]
  have hmain := hexp.congr' (Filter.EventuallyEq.rfl)
    (show (fun x : ℝ => (Real.sqrt (Real.log x)) ^ (-8 : ℝ)) =ᶠ[atTop]
      (fun x : ℝ => ((Real.log x) ^ (4 : ℕ))⁻¹) from hpow)
  simpa only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv] using
    (isBigO_refl (fun x : ℝ => x) atTop).mul hmain

namespace Fujii.ExplicitFormulaBridge

noncomputable def liFromTwo (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

theorem primeCounting_sub_liFromTwo_isBigO :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - liFromTwo x)
      =O[atTop] (fun x : ℝ => x / (Real.log x) ^ (4 : ℕ)) := by
  obtain ⟨c,hc,h⟩ := LixiangAnalyticNumberTheory.PrimeDistribution.primePi_sub_li_isBigO_exp
  simpa only [LixiangAnalyticNumberTheory.PrimeDistribution.primePi,
    LixiangAnalyticNumberTheory.PrimeDistribution.logIntegral, liFromTwo, one_div]
    using h.trans (exp_sqrt_log_isBigO_div_pow hc)

end Fujii.ExplicitFormulaBridge

namespace Fujii.ExplicitFormulaBridge
private theorem chi4_at_three : Fujii.chi4 ((3 : ℤ) : ZMod 4) = -1 := by
  change ((ZMod.χ₄ ((3 : ℤ) : ZMod 4) : ℤ) : ℂ) = -1
  rw [ZMod.χ₄_int_three_mod_four (by decide : (3 : ℤ) % 4 = 3)]
  norm_num


theorem chi4_isPrimitive : Fujii.chi4.IsPrimitive := by
  have htwo : ¬Fujii.chi4.FactorsThrough 2 := by
    rintro ⟨hd, ψ, hχ⟩
    have hc : IsCoprime (3 : ℤ) (4 : ℤ) := ⟨-1, 1, by norm_num⟩
    have h3 : Fujii.chi4 ((3 : ℤ) : ZMod 4) = 1 := calc
      _ = (DirichletCharacter.changeLevel hd ψ) ((3 : ℤ) : ZMod 4) := by rw [hχ]
      _ = ψ ((3 : ℤ) : ZMod 2) := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hc
      _ = 1 := by rw [show ((3 : ℤ) : ZMod 2) = 1 by decide, map_one]
    exact (by norm_num : (-1 : ℂ) ≠ 1) (chi4_at_three.symm.trans h3)
  change Fujii.chi4.conductor = 4
  by_contra hne
  have proper : ∀ d : ℕ, d ∣ 4 → d ≠ 4 → d ∣ 2 := by
    intro d hd h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases d <;> norm_num at *
  exact htwo (DirichletCharacter.FactorsThrough.mono Fujii.chi4 Fujii.chi4.factorsThrough_conductor
    (proper _ Fujii.chi4.conductor_dvd_level hne) (by decide))



theorem chi4_nonzero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : Fujii.chi4.LFunction s ≠ 0 := by
  have hχ : Fujii.chi4 ≠ 1 := by
    intro heq
    have h1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
    have h4 : Fujii.chi4.conductor = 4 := chi4_isPrimitive
    omega
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re Fujii.chi4 (Or.inl hχ) hs



theorem chi4_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => Fujii.chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) s ∧
      LSeries (fun n : ℕ => Fujii.chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        -(deriv Fujii.chi4.LFunction s) / Fujii.chi4.LFunction s := by
  refine ⟨Fujii.chi4.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  rw [Fujii.chi4.deriv_LFunction_eq_deriv_LSeries hs, Fujii.chi4.LFunction_eq_LSeries hs]
  exact Fujii.chi4.LSeries_twist_vonMangoldt_eq hs


end Fujii.ExplicitFormulaBridge

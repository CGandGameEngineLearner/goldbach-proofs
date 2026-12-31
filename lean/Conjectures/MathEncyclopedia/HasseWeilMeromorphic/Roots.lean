import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Hasse
import GaussianModel.Foundations.SlidingFunctions.EllipticCurves.SymmetricPowerSystems
-- SPDX-License-Identifier: Apache-2.0

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous, Apache-2.0. Via Conjectures.Bsd.PortErStripZeroFree.L090 and L106
from the Goldbach library. These lemmas complete the elliptic-curve portion
of GaussianModel used below.
-/

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic.Encyclopedia
open NumberField IsDedekindDomain WeierstrassCurve Polynomial Filter EllipticCurves

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem trace_sq_le (g : IsGood E 𝔭) : trace E 𝔭 ^ 2 ≤ 4 * 𝔭.asIdeal.absNorm := by
  have := (hasGoodReduction_iff_isElliptic_reduction _).1 g
  rw [trace, ← card_residue]
  let _ : Finite (IsLocalRing.ResidueField (𝔭.adicCompletionIntegers K)) :=
    Nat.finite_of_card_ne_zero (card_residue 𝔭 ▸ (one_lt_norm 𝔭).ne_bot)
  exact hasse _

theorem factor_good (g : IsGood E 𝔭) : factor E 𝔭 = 1 - C (trace E 𝔭) * X + C (𝔭.asIdeal.absNorm : ℤ) * X ^ 2 := by
  rw [trace, ← card_residue]
  exact ite_eq_left g

theorem factor_bad (g : ¬IsGood E 𝔭) : ∃ a : ℤ, |a| ≤ 1 ∧ factor E 𝔭 = 1 - C a * X := by
  rw [show factor E 𝔭 = _ from ite_eq_right g]
  split_ifs
  exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩]

theorem trace_eq_cos (g : EllipticCurves.IsGood E 𝔭) : trace E 𝔭 = 2 * √𝔭.asIdeal.absNorm * (angle E 𝔭).cos := by
  have pos : 0 < 2 * √𝔭.asIdeal.absNorm := by have := (one_lt_norm 𝔭).pos; positivity
  have := abs_le_of_sq_le_sq' (a := (trace E 𝔭 : ℝ)) (by rw [mul_pow, Real.sq_sqrt (by simp)]; exact mod_cast trace_sq_le g) pos.le
  rw [angle, Real.cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 this.2), mul_div_cancel₀ _ pos.ne']

variable (E 𝔭) in
theorem exists_roots : ∃ u v : ℂ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (EllipticCurves.IsGood E 𝔭 → {u, v} = symAngles 1 (angle E 𝔭)) ∧
    (EllipticCurves.factor E 𝔭).map (Int.castRingHom ℂ) = (1 - C (√𝔭.asIdeal.absNorm * u) * X) * (1 - C (√𝔭.asIdeal.absNorm * v) * X) := by
  by_cases g : EllipticCurves.IsGood E 𝔭
  · obtain ⟨s, p⟩ := sum_and_product (trace_eq_cos g)
    refine ⟨.exp (angle E 𝔭 * .I), .exp (-angle E 𝔭 * .I), by simp, by simp [Complex.norm_exp], fun _ => ?_, ?_⟩
    · rw [Multiset.pair_comm]; norm_num [symAngles, Multiset.range_succ]
    simp only [factor_good g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_C, map_X,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [s, p]; simp only [C_add, C_mul]; ring
  obtain ⟨a, l, e⟩ := factor_bad g
  have one : 1 ≤ √𝔭.asIdeal.absNorm := Real.one_le_sqrt.2 (mod_cast (one_lt_norm 𝔭).le)
  refine ⟨a / √𝔭.asIdeal.absNorm, 0, ?_, by simp, g.elim, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (by positivity), Complex.norm_intCast]
    exact div_le_one_of_le₀ (.trans (mod_cast l) one) (by positivity)
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]; simp [e]

end GaussianFoundations.SlidingFunctions.Elliptic.Encyclopedia

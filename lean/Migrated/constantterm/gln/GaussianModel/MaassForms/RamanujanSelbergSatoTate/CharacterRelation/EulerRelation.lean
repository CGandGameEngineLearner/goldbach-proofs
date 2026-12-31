-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.RamanujanSelbergSatoTate.Statement
import GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Order
import GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Character
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace Maass.Further.Relation
open Filter Topology Complex Finset Statement

variable {N m p : ℕ} {a : ℕ → ℂ} {z w s : ℂ}

theorem norm_cpow_le (h : p.Prime) (k : 1 ≤ s.re) : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have two : (2 : ℝ) ≤ p := mod_cast h.two_le
  rw [norm_natCast_cpow_of_pos h.pos, neg_re, Real.rpow_neg (by positivity), one_div]
  exact inv_anti₀ two_pos (two.trans (Real.self_le_rpow_of_one_le (by linarith) k))

theorem norm_cpow_lt (h : p.Prime) (k : 1 ≤ s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := (norm_cpow_le h k).trans_lt (by norm_num)

theorem analyticAt_cpow (h : p.Prime) (s : ℂ) : AnalyticAt ℂ (fun s => (p : ℂ) ^ (-s)) s :=
  (differentiable_neg.const_cpow (.inl (mod_cast h.ne_zero))).analyticAt s

structure IsPower (N : ℕ) (a : ℕ → ℂ) (m : ℕ) (L : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic L
  hasProd : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → HasProd (fun p : Unramified N => symmetricFactor a m s p) (L s)

variable (r : ∀ p : Unramified N, ‖satake (a p)‖ = 1)
include r

end Maass.Further.Relation

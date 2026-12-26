import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup027

-- Mint
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

open Sound

lemma tilt_first (hp : p.Prime) (hw : 0 ≤ W p) (hh : W p ≤ 4) (hy : 0 < y)
    (he : Real.log p ≤ y) :
    tilt (1-1/y) W p ≤ W p / p + 12 * (Real.log p / p) / y := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  have hp0 : 0 < (p:ℝ) := by linarith
  let u := Real.log p / y
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hp') hy.le
  have hv : u ≤ 1 := (div_le_iff₀ hy).mpr (by linarith only [he])
  have hc : Real.exp u ≤ 3 := (Real.exp_le_exp.mpr hv).trans (by linarith only [Real.exp_one_lt_d9])
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hm
  have ha := mul_le_mul_of_nonneg_left (show Real.exp u ≤ 1+3*u from
    by linarith only [hm,mul_le_mul_of_nonneg_right hc hu]) hw
  have hb := mul_le_mul_of_nonneg_right hh hu
  rw [tilt,Real.rpow_sub hp0,Real.rpow_one,div_div_eq_mul_div,Real.rpow_def_of_pos hp0,
    mul_one_div]
  calc
    _ ≤ (W p + 12*u) / p := div_le_div_of_nonneg_right (by change W p*Real.exp u ≤ W p + 12*u;linarith only [ha,hb])
      hp0.le
    _ = _ := by unfold u; ring

lemma first_cost (hw : PosMul W) (hg : gentle W) (hN : 1 ≤ Real.log N) :
    cash 1 (1-1/Real.log N) W (small N) ≤
      Real.exp (pop (small N) W + 12 * (∑ p ∈ small N, Real.log p / p) / Real.log N) := by
  refine (cash_cost hw _ _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [pop,mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun p hh => ?_
  obtain ⟨hp,hn⟩ := mem_small.mp hh
  rw [tail,sum_range_one,zero_add,pow_one]
  exact tilt_first hp (hw.nn _) (hg.val hp) (by linarith)
    (Real.log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ)) (Nat.cast_le.mpr hn))


end Sift
end DM
end

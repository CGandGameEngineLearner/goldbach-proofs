-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Zeros.EulerProduct.IntegratedFormula

noncomputable section
namespace GaussianFoundations.Zeros
open Complex Filter Topology Set MeasureTheory LFun

variable {d : ℝ} {m : ℂ} {n n' : ℝ → ℂ}

namespace LFun

theorem Sparse.add (h : Sparse n) (h' : Sparse n') : Sparse fun γ => n γ + n' γ :=
  ⟨fun T => ((h.finite T).union (h'.finite T)).subset (by grind),
    (h.summable.add h'.summable).of_nonneg_of_le (fun _ => by positivity) fun γ => by grw [norm_add_le, add_div]⟩

theorem Sparse.shift (h : Sparse n) (τ : ℝ) : Sparse fun γ => n (γ - τ) := by
  refine ⟨fun T => ((h.finite (T + |τ|)).preimage (sub_left_injective (b := τ)).injOn).subset fun γ hγ =>
    ⟨by grw [abs_sub, hγ.1], hγ.2⟩, ?_⟩
  refine ((h.summable.comp_injective (sub_left_injective (b := τ))).mul_right (2 + 2 * τ ^ 2)).of_nonneg_of_le
    (fun _ => by positivity) fun γ => ?_
  rw [Function.comp, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  gcongr
  nlinarith [sq_nonneg (γ + τ), sq_nonneg (γ * τ)]

end LFun

end GaussianFoundations.Zeros

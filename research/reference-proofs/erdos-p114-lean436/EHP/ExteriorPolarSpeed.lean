module

public import EHP.ExteriorTwoRaySpeed
public import EHP.RootPairSeries

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric
open scoped Topology BigOperators ENNReal NNReal ComplexConjugate

namespace EHP

def polarInverseRoot (n : ℕ) (ρ θ : ℝ) : ℂ :=
  ((ρ^((n : ℝ)⁻¹) : ℝ) : ℂ)*Complex.exp (((θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I)

theorem polarInverseRoot_norm (n : ℕ) (ρ θ : ℝ) (hρ : 0 < ρ) :
    ‖polarInverseRoot n ρ θ‖ = ρ^((n : ℝ)⁻¹) := by
  simp only [polarInverseRoot, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρ _)]

theorem polarInverseRoot_pow (n : ℕ) (hn : 0 < n) (ρ θ : ℝ) (hρ : 0 < ρ) :
    (polarInverseRoot n ρ θ)^n = (ρ : ℂ)*Complex.exp ((θ : ℂ)*I) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp : (ρ^((n : ℝ)⁻¹))^n = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, inv_mul_cancel₀ hnR, Real.rpow_one]
  rw [polarInverseRoot, mul_pow, ← Complex.ofReal_pow, hp, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp [hnC]

theorem polarInverseRoot_inv (n : ℕ) (ρ θ : ℝ) (hρ : 0 < ρ) :
    (polarInverseRoot n ρ θ)⁻¹ =
      ((ρ^(-(n : ℝ)⁻¹) : ℝ) : ℂ)*Complex.exp (((-θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) := by
  rw [polarInverseRoot, mul_inv_rev, ← Complex.exp_neg, ← Complex.ofReal_inv,
    ← Real.rpow_neg hρ.le]
  have he : -(((θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) = (((-θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) := by
    push_cast
    ring
  rw [he, mul_comm]

/-- The complete inverse-speed formula at an arbitrary exterior polar
target. It applies in particular to both curved arms. -/
theorem exterior_inverse_speed_polar (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (ρ θ : ℝ) (hρ : 1 < ρ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let q : ℂ := ((ρ^(-x) : ℝ) : ℂ)*Complex.exp (((-θ*x : ℝ) : ℂ)*I)
    inverseSpeed p ((ρ : ℂ)*Complex.exp ((θ : ℂ)*I)) =
      ENNReal.ofReal (ρ^(x-1)*((∑ ν : ZMod p.natDegree, ‖H (q*ZMod.stdAddChar ν)‖^2)/p.natDegree)) := by
  dsimp only
  have hnR : 0 < (p.natDegree : ℝ) := by exact_mod_cast hn
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw : 1 < ‖polarInverseRoot p.natDegree ρ θ‖ := by
    rw [polarInverseRoot_norm _ _ _ hρ0]
    exact Real.one_lt_rpow hρ (inv_pos.mpr hnR)
  have hh := exterior_inverse_speed_root_sum p hn hcv g H hg0 hga hg hH hp
    (polarInverseRoot p.natDegree ρ θ) hw
  rw [polarInverseRoot_pow _ hn _ _ hρ0, inverse_root_direction_sum,
    polarInverseRoot_inv _ _ _ hρ0, polarInverseRoot_norm _ _ _ hρ0] at hh
  have he : (ρ^((p.natDegree : ℝ)⁻¹))^(p.natDegree-1) =
      ρ^(1-(p.natDegree : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le,
      Nat.cast_sub (by omega : 1 ≤ p.natDegree), Nat.cast_one]
    congr 1
    field_simp
  rw [he] at hh
  rw [hh]
  congr 1
  rw [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg hρ0.le, neg_sub]
  ring

end EHP

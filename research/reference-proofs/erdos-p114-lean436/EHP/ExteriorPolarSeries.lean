module

public import EHP.ExteriorPolarSpeed

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set
open scoped Topology BigOperators ENNReal ComplexConjugate

namespace EHP

def polarTaylorPoint (x ρ θ : ℝ) : ℂ :=
  ((ρ^(-x) : ℝ) : ℂ)*Complex.exp (((-θ*x : ℝ) : ℂ)*I)

theorem polarTaylorPoint_pow (x ρ θ : ℝ) (hρ : 0 < ρ) (j : ℕ) :
    (polarTaylorPoint x ρ θ)^j =
      ((ρ^(-(j : ℝ)*x) : ℝ) : ℂ)*Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I) := by
  have hr : (ρ^(-x))^j = ρ^(-(j : ℝ)*x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [polarTaylorPoint, mul_pow, ← Complex.ofReal_pow, hr, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem polarTaylorPoint_conj (x ρ θ : ℝ) :
    conj (polarTaylorPoint x ρ θ) = polarTaylorPoint x ρ (-θ) := by
  simp only [polarTaylorPoint, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I]
  congr 1
  congr 1
  push_cast
  ring

theorem polar_pair_term (x ρ θ : ℝ) (hρ : 0 < ρ) (a b : ℂ) (j k : ℕ) :
    ((ρ^(x-1) : ℝ) : ℂ)*
      ((polarTaylorPoint x ρ θ)^j*a)*conj ((polarTaylorPoint x ρ θ)^k*b) =
      a*conj b*((ρ^(-1-((j : ℝ)+(k : ℝ)-1)*x) : ℝ) : ℂ)*
        Complex.exp (((-((j : ℝ)-(k : ℝ))*x*θ : ℝ) : ℂ)*I) := by
  rw [map_mul, map_pow, polarTaylorPoint_conj,
    polarTaylorPoint_pow x ρ θ hρ j, polarTaylorPoint_pow x ρ (-θ) hρ k]
  have hr : ρ^(x-1)*ρ^(-(j : ℝ)*x)*ρ^(-(k : ℝ)*x) =
      ρ^(-1-((j : ℝ)+(k : ℝ)-1)*x) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1
    ring
  have he : Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I)*
      Complex.exp (((-(k : ℝ)*x*(-θ) : ℝ) : ℂ)*I) =
      Complex.exp (((-((j : ℝ)-(k : ℝ))*x*θ : ℝ) : ℂ)*I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = a*conj b*((ρ^(x-1)*ρ^(-(j : ℝ)*x)*ρ^(-(k : ℝ)*x) : ℝ) : ℂ) *
        (Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I)*
         Complex.exp (((-(k : ℝ)*x*(-θ) : ℝ) : ℂ)*I)) := by push_cast; ring
    _ = _ := by rw [hr, he]

/-- The pair expansion of the actual full inverse speed. The congruence
condition and complex phases are retained exactly. -/
theorem exterior_inverse_speed_pair_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (ρ θ : ℝ) (hρ : 1 < ρ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk : ℕ × ℕ =>
      if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree) then
        a jk.1*conj (a jk.2)*
          ((ρ^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
          Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)
      else 0)
      ((inverseSpeed p ((ρ : ℂ)*Complex.exp ((θ : ℂ)*I))).toReal : ℂ) := by
  classical
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn)
  have hq : ‖polarTaylorPoint x ρ θ‖ < 1 := by
    simp only [polarTaylorPoint, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρ0 _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hρ (neg_neg_of_pos hx)
  have hs := (analytic_root_pair_hasSum p.natDegree H hHa
    (polarTaylorPoint x ρ θ) hq).mul_left ((ρ^(x-1) : ℝ) : ℂ)
  have ht (jk : ℕ × ℕ) :
      ((ρ^(x-1) : ℝ) : ℂ)*
        (if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree)
        then ((polarTaylorPoint x ρ θ)^jk.1*(iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ)))*
          conj ((polarTaylorPoint x ρ θ)^jk.2*(iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ))) else 0) =
      if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree) then
        (iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ))*
          conj (iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ))*
          ((ρ^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
          Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I) else 0 := by
    split_ifs
    · simpa only [mul_assoc] using polar_pair_term x ρ θ hρ0
        (iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ))
        (iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ)) jk.1 jk.2
    · exact mul_zero _
  simp only [ht] at hs
  have he := exterior_inverse_speed_polar p hp hn hcv g H hg0 hga hg hH ρ θ hρ
  dsimp only at he
  rw [he, ENNReal.toReal_ofReal (by positivity)]
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    x, polarTaylorPoint] using hs

end EHP

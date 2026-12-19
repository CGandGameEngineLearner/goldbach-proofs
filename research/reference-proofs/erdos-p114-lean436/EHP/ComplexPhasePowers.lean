module

public import EHP.RootExteriorModes
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

noncomputable section

open Complex Real
open scoped ComplexConjugate

namespace EHP

theorem exp_twice_arg (z : ℂ) (hz : z≠0) :
    Complex.exp (2*(z.arg : ℂ)*Complex.I)=z/conj z := by
  have hn : (‖z‖ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : Complex.exp ((z.arg : ℂ)*Complex.I)=z/(‖z‖ : ℂ) := by
    apply (eq_div_iff hn).mpr
    simpa only [mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  have hc : Complex.exp (-((z.arg : ℂ)*Complex.I))=conj z/(‖z‖ : ℂ) := by
    have hh := congrArg (conj : ℂ → ℂ) he
    simpa only [map_div₀,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_I,
      mul_neg,neg_mul] using hh
  rw [show 2*(z.arg : ℂ)*Complex.I=(z.arg : ℂ)*Complex.I-
    (-((z.arg : ℂ)*Complex.I)) by ring,Complex.exp_sub,he,hc]
  field_simp

theorem exp_phase_difference (V G : ℂ) (hV : V≠0) (hG : G≠0) (k q : ℕ) :
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I)=
      ((V/conj V)^k/(G/conj G))^q := by
  rw [show 2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I=
    (q : ℂ)*((k : ℂ)*(2*(V.arg : ℂ)*Complex.I)-2*(G.arg : ℂ)*Complex.I) by
      push_cast; ring]
  rw [Complex.exp_nat_mul,Complex.exp_sub,Complex.exp_nat_mul,
    exp_twice_arg V hV,exp_twice_arg G hG]

theorem sqrt_mode_product (A B H : ℂ) (hH : ‖H‖^2=‖A‖) (k q : ℕ) :
    (H*(A^k/B)^q)*conj (H*(B/A^k)^q)=
      (‖A‖ : ℂ)*((A/conj A)^k/(B/conj B))^q := by
  simp only [map_mul,map_pow,map_div₀]
  have hn : H*conj H=(‖A‖ : ℂ) := by
    rw [Complex.mul_conj',← Complex.ofReal_pow,hH]
  calc
    _ = (H*conj H)*((A^k/B)*(conj B/conj A^k))^q := by
      rw [mul_pow]; ring
    _ = _ := by
      rw [hn]
      congr 2
      rw [div_pow,div_div]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring

end EHP

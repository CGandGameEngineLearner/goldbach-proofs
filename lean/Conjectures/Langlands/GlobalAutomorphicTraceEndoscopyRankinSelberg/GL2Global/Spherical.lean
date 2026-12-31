
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.LocalEvaluation
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.EulerLog

/-! Convert the spherical recurrence into the Euler factor, with the q^(k/2)
normalization of each Whittaker value carried by the radial sequence. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global.Local
open scoped ComplexConjugate

structure Spherical (a b : ℂ) (w : ℕ → ℂ) : Prop where
  at_one : w 0 = 1
  first : w 1 = a + b
  recurrence : ∀ n, w (n+2) = (a+b) * w (n+1) - a*b*w n

theorem Spherical.formula {a b : ℂ} {w : ℕ → ℂ} (h : Spherical a b w) : w = chi a b :=
  spherical_unique a b w h.at_one h.first h.recurrence

theorem factor_as_fraction (a b : Roots) (q : ℝ) (s : ℂ) :
    eulerFactor a b q s =
    (denominator (a 0) (a 1) (conj (b 0)) (conj (b 1)) (parameter q s))⁻¹ := by
  simp only [eulerFactor, Fin.prod_univ_two, denominator, mul_inv]
  ring

theorem normalized_sum {a b c d u : ℂ} {w v : ℕ → ℂ}
    (hw : Spherical a b w) (hv : Spherical c d v)
    (hr : max ‖a‖ ‖b‖ * max ‖c‖ ‖d‖ * ‖u‖ < 1)
    (hd : denominator a b c d u ≠ 0) (hc : 1 - a*b*c*d*u^2 ≠ 0) :
    (1 - a*b*c*d*u^2)⁻¹ * (∑' n, w n * v n * u^n) = (denominator a b c d u)⁻¹ := by
  rw [hw.formula, hv.formula, unramified a b c d u hr hd, div_eq_mul_inv,
    ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem spherical_factor {a b : Roots} {q : ℝ} {s : ℂ} {w v : ℕ → ℂ}
    (hw : Spherical (a 0) (a 1) w) (hv : Spherical (conj (b 0)) (conj (b 1)) v)
    (hr : max ‖a 0‖ ‖a 1‖ * max ‖conj (b 0)‖ ‖conj (b 1)‖ * ‖parameter q s‖ < 1)
    (hd : InDisk a b q s) :
    (1 - a 0 * a 1 * conj (b 0) * conj (b 1) * parameter q s ^ 2)⁻¹ *
      (∑' n, w n * v n * parameter q s ^ n) = eulerFactor a b q s := by
  rw [factor_as_fraction]
  refine normalized_sum hw hv hr ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (one_sub_ne (hd 0 0))
      (one_sub_ne (hd 0 1))) (one_sub_ne (hd 1 0))) (one_sub_ne (hd 1 1))
  · apply one_sub_ne
    rw [show a 0 * a 1 * conj (b 0) * conj (b 1) * parameter q s ^ 2 =
      (a 0 * conj (b 0) * parameter q s) * (a 1 * conj (b 1) * parameter q s) by ring, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hd 1 1).le).trans_lt (hd 0 0)

end LanglandsAutomorphic.GL2Global.Local

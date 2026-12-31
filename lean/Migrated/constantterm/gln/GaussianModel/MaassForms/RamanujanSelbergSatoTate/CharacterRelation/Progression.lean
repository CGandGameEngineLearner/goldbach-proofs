-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.EulerRelation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

noncomputable section
namespace Maass.Further.Relation
open Filter Topology Complex Finset Statement Polynomial
open scoped Real

variable {N ℓ p m : ℕ} {c s : ℂ}

def point (ℓ : ℕ) (s : ℂ) (n : ℤ) : ℂ := s + (n * (2 * π / Real.log ℓ) : ℝ) * I

@[simp] theorem point_re (n : ℤ) : (point ℓ s n).re = s.re := by rw [point, add_re, mul_I_re, ofReal_im, neg_zero, add_zero]

theorem point_im (n : ℤ) : (point ℓ s n).im = s.im + n * (2 * π / Real.log ℓ) := by rw [point, add_im, mul_I_im, ofReal_re]

theorem cpow_eq_exp (h : p.Prime) (s : ℂ) : (p : ℂ) ^ s = exp (Real.log p * s) := by
  rw [cpow_def_of_ne_zero (mod_cast h.ne_zero), natCast_log]

theorem cpow_point (h : ℓ.Prime) (n : ℤ) : (ℓ : ℂ) ^ (-point ℓ s n) = ℓ ^ (-s) := by
  have := ofReal_ne_zero.2 h.log_pos.ne'
  rw [cpow_eq_exp h, cpow_eq_exp h, exp_eq_exp_iff_exists_int, point]
  generalize Real.log ℓ = x at this
  refine ⟨-n, ?_⟩
  push_cast
  field_simp
  ring

theorem eventually_im_ne (h : ℓ.Prime) (s : ℂ) (y : ℝ) : ∀ᶠ n in cofinite, (point ℓ s n).im ≠ y :=
  (Function.Injective.tendsto_cofinite (f := fun n => (point ℓ s n).im) fun n k e => by
    have := h.log_pos
    simp only [point_im, add_right_inj] at e
    exact Int.cast_injective (mul_right_cancel₀ (div_pos Real.two_pi_pos this).ne' e)).eventually (eventually_cofinite_ne y)

theorem logs_independent (h : ℓ.Prime) (q : p.Prime) (ne : p ≠ ℓ) {n k : ℤ} (e : n * Real.log p = k * Real.log ℓ) : n = 0 := by
  have : p ^ n.natAbs = ℓ ^ k.natAbs := by
    have a := h.pos
    have b := q.pos
    refine Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_)
    simpa [abs_of_pos h.log_pos, abs_of_pos q.log_pos] using congr(|$e|)
  by_contra z
  exact ne (Nat.prime_eq_prime_of_dvd_pow q h (this ▸ dvd_pow_self p (by omega)))

theorem injective_cpow_point (h : ℓ.Prime) (q : p.Prime) (ne : p ≠ ℓ) (s : ℂ) : (fun n => (p : ℂ) ^ (-point ℓ s n)).Injective := by
  intro n k e
  simp only [cpow_eq_exp q, exp_eq_exp_iff_exists_int] at e
  obtain ⟨j, e⟩ := e
  have e := congr(im $e)
  have i : (j * (2 * π * I) : ℂ).im = j * (2 * π) := by simp
  simp only [add_im, i, im_ofReal_mul, neg_im, point_im] at e
  have := h.log_pos
  refine (sub_eq_zero.1 (logs_independent h q ne (n := k - n) (k := j) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_))).symm
  field_simp at e
  push_cast
  linear_combination e

theorem analyticAt_eval (q : p.Prime) (P : ℂ[X]) (s : ℂ) : AnalyticAt ℂ (fun s => P.eval ((p : ℂ) ^ (-s))) s :=
  (P.differentiable.analyticAt _).comp (analyticAt_cpow q s)

theorem hasOrder_other (h : ℓ.Prime) (q : p.Prime) (ne : p ≠ ℓ) {P : ℂ[X]} (z : P ≠ 0) (s : ℂ) :
    ∀ᶠ n in cofinite, HasOrder (fun s => P.eval ((p : ℂ) ^ (-s))) (point ℓ s n) 0 :=
  ((injective_cpow_point h q ne s).tendsto_cofinite.eventually P.roots.toFinset.eventually_cofinite_notMem).mono fun _ k =>
    .zero (analyticAt_eval q P _) (by simpa [z] using k)

theorem hasOrder_linear (h : ℓ.Prime) (c s : ℂ) : HasOrder (fun s => 1 - c * ℓ ^ (-s)) s (if c * ℓ ^ (-s) = 1 then 1 else 0) := by
  have a : AnalyticAt ℂ (fun s => 1 - c * ℓ ^ (-s)) s := analyticAt_const.sub (analyticAt_const.mul (analyticAt_cpow h s))
  split_ifs with e
  · refine .one a (by simp [e]) ?_
    rw [((((hasDerivAt_neg' s).const_cpow (c := ℓ) (.inl (mod_cast h.ne_zero))).const_mul c).const_sub 1).deriv, ← natCast_log]
    exact fun k => ofReal_ne_zero.2 h.log_pos.ne' (by linear_combination k - Real.log ℓ * e)
  · exact .zero a (sub_ne_zero.2 (Ne.symm e))

theorem hasOrder_gamma (h : ℓ.Prime) (μ s : ℂ) : ∀ᶠ n in cofinite, HasOrder (fun s => Gammaℝ (s + μ)) (point ℓ s n) 0 := by
  filter_upwards [eventually_im_ne h s (-μ.im)] with n ne
  have : HasOrder (fun s => (Gammaℝ (s + μ))⁻¹) (point ℓ s n) 0 :=
    .zero ((differentiable_Gammaℝ_inv.comp (differentiable_id.add_const μ)).analyticAt _) (inv_ne_zero fun e => by
      obtain ⟨k, e⟩ := Gammaℝ_eq_zero_iff.1 e
      exact ne (eq_neg_of_add_eq_zero_left (by simpa using congr(im $e))))
  simpa using this.inv

structure Reflects (ℓ m : ℕ) (L : ℂ → ℂ) (c : ℂ) : Prop where
  norm : ‖c‖ = 1 / √ℓ ^ m
  order (s : ℂ) : s.re < 0 → ∀ᶠ n in cofinite,
    meromorphicOrderAt L (point ℓ s n) = meromorphicOrderAt L (1 - point ℓ s n) + (if c * ℓ ^ (-s) = 1 then 1 else 0 : ℤ)

end Maass.Further.Relation

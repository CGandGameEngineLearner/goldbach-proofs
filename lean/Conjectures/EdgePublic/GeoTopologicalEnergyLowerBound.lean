import Mathlib

namespace X467
open scoped ComplexConjugate

theorem tangent (w : ℂ) (a b : ℝ) (f g : ℝ → ℂ) (hw : ‖w‖ = 1)
    (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) (hf0 : f 0 = w) (hg0 : g 0 = w) :
    Complex.im (starRingEnd ℂ (deriv f 0 - Complex.I * (a:ℂ) * w) *
      (deriv g 0 - Complex.I * (b:ℂ) * w)) = 0 := by
  have hu : w * conj w = 1 := by simp [Complex.mul_conj', hw]
  have orth (h : ℝ → ℂ) (c : ℝ) (hh : ∀ t, ‖h t‖ ≤ 1) (h0 : h 0 = w) :
      ((deriv h 0 - Complex.I * (c:ℂ) * w) * conj w).re = 0 := by
    have hd : (deriv h 0 * conj w).re = 0 := by
      by_cases he : DifferentiableAt ℝ h 0
      · have hm : IsLocalMax (fun t => ‖h t‖ ^ 2) 0 := by
          apply Filter.Eventually.of_forall
          intro t
          change ‖h t‖ ^ 2 ≤ ‖h 0‖ ^ 2
          rw [h0, hw]
          exact pow_le_pow_left₀ (norm_nonneg _) (hh t) _
        have e := hm.hasDerivAt_eq_zero he.hasDerivAt.norm_sq
        rw [h0, Complex.inner] at e
        linarith
      · simp [deriv_zero_of_not_differentiableAt he]
    rw [sub_mul, mul_assoc (Complex.I * (c:ℂ)), hu, mul_one, Complex.sub_re, hd]
    simp
  have cancel (x y : ℂ) : conj x * y = conj (x * conj w) * (y * conj w) := by
    rw [map_mul, starRingEnd_self_apply, show conj x * w * (y * conj w) =
      conj x * y * (w * conj w) by ring, hu, mul_one]
  rw [cancel, Complex.mul_im, Complex.conj_re, orth f a hf hf0, orth g b hg hg0,
    zero_mul, mul_zero, add_zero]

end X467

namespace X467

theorem bound (x y : ℂ) (B r ell : ℝ) (he : 1 ≤ ell) :
    |B*r + 2*Complex.im (starRingEnd ℂ x*y)| ≤ ‖x‖^2+‖y‖^2+B^2+ell*r^2/4 := by
  have hi := Complex.abs_im_le_norm (starRingEnd ℂ x*y)
  rw [norm_mul, Complex.norm_conj] at hi
  have h1 : |B*r| ≤ B^2+ell*r^2/4 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (2*|B| - |r|), sq_abs B, sq_abs r,
      mul_nonneg (sub_nonneg.mpr he) (sq_nonneg r)]
  have h2 : |2*Complex.im (starRingEnd ℂ x*y)| ≤ ‖x‖^2 + ‖y‖^2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact (abs_add_le _ _).trans (by linarith)

open MeasureTheory

theorem combine (f g : ℂ → ℝ) (n : ℤ) (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) (hn : (∫ z : ℂ, g z) = (n:ℝ))
    (h : ∀ z, Real.pi*|g z| ≤ f z) : Real.pi*(n.natAbs:ℝ) ≤ ∫ z : ℂ, f z := by
  have h1 := norm_integral_le_integral_norm g (μ := volume)
  simp only [Real.norm_eq_abs, hn] at h1
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  refine (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (hg.abs.const_mul _) hf h

end X467

theorem Conjectures.EdgePublic.GeoTopologicalEnergyLowerBound : (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2
let trunc := fun (U : Field) (z : ℂ) => if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖:ℂ)
let dxT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*trunc U z
let dyT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*trunc U z
let dens := fun (ell : ℝ) (U : Field) (z : ℂ) => (‖X U z‖^2+‖Y U z‖^2+B U z^2+ell*(1-‖U.1 z‖^2)^2/4)/2
let en := fun ell U => ∫ z : ℂ, dens ell U z
let degreeDensity := fun (U : Field) (z : ℂ) => (B U z*(1-‖trunc U z‖^2)+2*Complex.im (starRingEnd ℂ (dxT U z)*dyT U z))/(2*Real.pi)
let deg := fun U => ∫ z : ℂ, degreeDensity U z
∀ (ell : ℝ) (n : ℤ) (U : Field), 1 ≤ ell → ok U → MeasureTheory.Integrable (dens ell U) → MeasureTheory.Integrable (degreeDensity U) → deg U = (n:ℝ) → Real.pi*(n.natAbs:ℝ) ≤ en ell U)) := by
  classical
  intro Field dx dy B X Y ok trunc dxT dyT dens en degreeDensity deg ell n U hell hok hi hj hn
  refine X467.combine (dens ell U) (degreeDensity U) n hi hj hn (fun z => ?_)
  have hu (w : ℂ) (hw : 1 ≤ ‖U.1 w‖) : ‖trunc U w‖ = 1 := by
    dsimp [trunc]
    split
    · exact le_antisymm (by assumption) hw
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self (by linarith)
  have hle (w : ℂ) : ‖trunc U w‖ ≤ 1 := by
    rcases le_total 1 ‖U.1 w‖ with h|h
    · exact (hu w h).le
    · simpa only [trunc, ite_eq_left h] using h
  by_cases h : ‖U.1 z‖ < 1
  · have ht (a : ℝ → ℂ) (ha : Continuous a) (h0 : a 0 = z) :
        deriv (fun t => trunc U (a t)) 0 = deriv (fun t => U.1 (a t)) 0 := by
      apply Filter.EventuallyEq.deriv_eq
      have cf : Continuous (fun t => ‖U.1 (a t)‖) :=
        (hok.1.continuous.comp ha).norm
      filter_upwards [cf.continuousAt.eventually (gt_mem_nhds (show ‖U.1 (a 0)‖ < 1 by rwa [h0]))] with t ht
      exact ite_eq_left (le_of_lt ht)
    have hz : trunc U z = U.1 z := ite_eq_left h.le
    have hx : dxT U z = X U z := by
      unfold dxT X
      rw [hz,ht (fun t => z+(t:ℂ)) (by fun_prop) (by simp)]
    have hy : dyT U z = Y U z := by
      unfold dyT Y
      rw [hz,ht (fun t => z+Complex.I*(t:ℂ)) (by fun_prop) (by simp)]
    dsimp only [degreeDensity,dens]
    rw [hx,hy,hz,abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    have hp := Real.pi_pos
    field_simp
    linarith [X467.bound (X U z) (Y U z) (B U z) (1-‖U.1 z‖^2) ell hell]
  · have hw := hu z (le_of_not_gt h)
    have ht : Complex.im (starRingEnd ℂ (dxT U z)*dyT U z) = 0 :=
      X467.tangent (trunc U z) (U.2.1 z) (U.2.2 z)
        (fun t => trunc U (z+(t:ℂ))) (fun t => trunc U (z+Complex.I*(t:ℂ)))
        hw (fun _ => hle _) (fun _ => hle _) (by simp) (by simp)
    dsimp only [degreeDensity,dens]
    rw [hw,ht]
    simp only [one_pow, sub_self, mul_zero, add_zero, zero_div, abs_zero]
    have hx : 0 < ell := by linarith
    positivity


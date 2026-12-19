module

public import EHP.GeneralSlices
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section

open Polynomial Set Filter
open scoped Topology

namespace EHP

/-- A lower harmonic cannot have the opposite sign to the higher sine
throughout a half circle. Two consecutive internal zeros suffice. -/
theorem exists_positive_sine_product (N M a b : ℝ) (hN : 2 < N)
    (hM : 0 < M) (hMN : M < N) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ θ ∈ Ioo 0 Real.pi,
      0 < Real.sin (N * θ) * (a * Real.sin (M * θ) + b * Real.cos (M * θ)) := by
  by_contra hnot
  have hneg : ∀ θ ∈ Ioo 0 Real.pi,
      Real.sin (N * θ) * (a * Real.sin (M * θ) + b * Real.cos (M * θ)) ≤ 0 := by
    intro θ hθ
    exact le_of_not_gt (fun h => hnot ⟨θ, hθ, h⟩)
  let g := fun θ : ℝ => a * Real.sin (M * θ) + b * Real.cos (M * θ)
  let f := fun θ : ℝ => Real.sin (N * θ) * g θ
  have hNpos : 0 < N := by linarith
  have hd (θ : ℝ) : HasDerivAt f
      (Real.cos (N * θ) * N * g θ + Real.sin (N * θ) *
        (a * (Real.cos (M * θ) * M) + b * (-Real.sin (M * θ) * M))) θ := by
    simpa only [f, g, mul_one, id_eq, Pi.mul_apply, Pi.add_apply] using!
      (((hasDerivAt_id θ).const_mul N).sin).mul
      ((((hasDerivAt_id θ).const_mul M).sin.const_mul a).add
        (((hasDerivAt_id θ).const_mul M).cos.const_mul b))
  have hz (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi)
      (hs : Real.sin (N * θ) = 0) (hc : Real.cos (N * θ) ≠ 0) : g θ = 0 := by
    have hfzero : f θ = 0 := by simp only [f, hs, zero_mul]
    have hmax : IsLocalMax f θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      rw [hfzero]
      exact hneg t ht
    have H := hmax.deriv_eq_zero
    rw [(hd θ).deriv, hs, zero_mul, add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hc hNpos.ne')
  have hx1 : Real.pi / N ∈ Ioo 0 Real.pi := by
    constructor
    · positivity
    · apply (div_lt_iff₀ hNpos).mpr
      nlinarith [Real.pi_pos]
  have hx2 : 2 * Real.pi / N ∈ Ioo 0 Real.pi := by
    constructor
    · positivity
    · apply (div_lt_iff₀ hNpos).mpr
      nlinarith [Real.pi_pos]
  have hN1 : N * (Real.pi / N) = Real.pi := by field_simp
  have hN2 : N * (2 * Real.pi / N) = 2 * Real.pi := by field_simp
  have h1 := hz (Real.pi / N) hx1 (by rw [hN1, Real.sin_pi])
    (by rw [hN1, Real.cos_pi]; norm_num)
  have h2 := hz (2 * Real.pi / N) hx2 (by rw [hN2, Real.sin_two_pi])
    (by rw [hN2, Real.cos_two_pi]; norm_num)
  let δ := M * (Real.pi / N)
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδπ : δ < Real.pi := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hNpos).mpr
    nlinarith [Real.pi_pos]
  have hspos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  change a * Real.sin δ + b * Real.cos δ = 0 at h1
  change a * Real.sin (M * (2 * Real.pi / N)) + b * Real.cos (M * (2 * Real.pi / N)) = 0 at h2
  rw [show M * (2 * Real.pi / N) = 2 * δ by dsimp only [δ]; ring,
    Real.sin_two_mul, Real.cos_two_mul] at h2
  have hb : b = 0 := by linear_combination 2 * Real.cos δ * h1 - h2
  have ha : a = 0 := by rw [hb, zero_mul, add_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right hspos.ne'
  exact hab.elim (fun h => h ha) (fun h => h hb)

theorem exists_same_sign_slice_direction (n m : ℕ) (hn : 3 ≤ n) (hm : 0 < m)
    (hmn : m < n) (a : ℂ) (ha : a ≠ 0) :
    ∃ θ ∈ Ioo 0 Real.pi,
      0 < (Complex.exp ((θ : ℂ) * Complex.I) ^ n).im *
        (a * Complex.exp ((θ : ℂ) * Complex.I) ^ m).im := by
  have hab : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (Complex.ext h.1 h.2)
  obtain ⟨θ, hθ, hpos⟩ := exists_positive_sine_product n m a.re a.im
    (by exact_mod_cast hn) (by exact_mod_cast hm) (by exact_mod_cast hmn) hab
  refine ⟨θ, hθ, ?_⟩
  have he (k : ℕ) : Complex.exp ((θ : ℂ) * Complex.I) ^ k =
      Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simpa only [he, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] using hpos

end EHP

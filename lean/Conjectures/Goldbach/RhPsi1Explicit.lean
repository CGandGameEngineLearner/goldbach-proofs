import Mathlib
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi

/-!
Explicit RH bound for the weighted psi summatory function
=========================================================

Assuming the Riemann hypothesis, this module certifies the fully explicit
estimate, valid for all real 'x >= 2' and 'T >= 3',

  |sum_{1 <= n <= x} (x - n) Lambda(n) - x^2 / 2|
      <= x^(3/2) / 20 + 2 x^2 (log T + 5) / T + 4 x,

where 'Lambda' is the von Mangoldt function. The Cesaro-type weight '(x - n)'
turns the Riemann zero sum of the truncated explicit formula
(Conjectures.Goldbach.ZetaTruncatedExplicitPsi) into an absolutely convergent
series with weights '1 / (rho (rho + 1))'. Under RH each summand is bounded
by the Hadamard kernel 'Re (1/(1-rho) + 1/rho)', and the Hadamard product of
the completed zeta function, evaluated at 's = 1', shows that the total
kernel mass of all zeta zeros is '2 * xiConst < 1/20', a universal constant
proved in the verified Riemann-von Mangoldt machinery. Hence the whole zero
contribution is bounded by 'x^(3/2) / 20' with no zero counting needed.

The auxiliary namespace exposes the reusable pieces: the kernel comparison
lemma, the uniform kernel-mass bound over any finite set of critical zeros,
and the RH strip normalisation bridge.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace RhPsi1Explicit_aux

theorem spec (x T : ℝ) (hx : 2 ≤ x) (hT : 3 ≤ T)
    (hRH : ∀ s : ℂ, 0 < s.re ∧ s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) :
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) ∧
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n - x ^ 2 / 2| ≤
        x ^ (3 / 2 : ℝ) * ∑ ρ ∈ Z,
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖ +
          (2 * x ^ 2 * (Real.log T + 5) / T + 4 * x) := by
  obtain ⟨Z, hmem, hZ⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x T hx hT
  refine ⟨Z, hmem, ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  have hρ (ρ : ℂ) (hr : ρ ∈ Z) : ρ.re = 1 / 2 := by
    have h := (hmem ρ).mp hr
    exact hRH ρ ⟨h.1, h.2.1⟩ h.2.2.2
  have hpow (ρ : ℂ) (hr : ρ ∈ Z) : ‖((x : ℝ) : ℂ) ^ (ρ + 1)‖ = x ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.add_re, Complex.one_re, hρ ρ hr]
    norm_num
  have hterm (ρ : ℂ) (hr : ρ ∈ Z) :
      ‖((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ =
        x ^ (3 / 2 : ℝ) * (((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖) := by
    have hm := (hmem ρ).mp hr
    have hne0 : ρ ≠ 0 := by
      intro e
      rw [e, Complex.zero_re] at hm
      linarith [hm.1]
    have hne1 : ρ + 1 ≠ 0 := by
      intro e
      have hr' : (ρ + 1).re = (0 : ℂ).re := congrArg Complex.re e
      rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hr'
      linarith [hm.1, hm.2.1, hr']
    have hn : ‖((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ)‖ =
        (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      simp
    rw [norm_div, norm_mul, hn, hpow ρ hr]
    ring
  have hsum : ‖(((x ^ 2 / 2 : ℝ) : ℂ) -
        ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
          (ρ * (ρ + 1))) - ((x ^ 2 / 2 : ℝ) : ℂ)‖ =
      ‖∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
        (ρ * (ρ + 1))‖ := by
    rw [sub_sub_cancel_left, norm_neg]
  have h2 : ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
      ((x ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      (2 * x ^ 2 * (Real.log T + 5) / T + 4 * x) +
        ‖∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
          (ρ * (ρ + 1))‖ := by
    have key :
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
          ((x ^ 2 / 2 : ℝ) : ℂ) =
        (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
            (((x ^ 2 / 2 : ℝ) : ℂ) -
              ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
                (ρ * (ρ + 1)))) +
          ((((x ^ 2 / 2 : ℝ) : ℂ) -
              ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
                (ρ * (ρ + 1))) - ((x ^ 2 / 2 : ℝ) : ℂ)) := by
      ring
    rw [key]
    refine (norm_add_le _ _).trans ?_
    rw [hsum]
    exact add_le_add_left hZ _
  have h3 : ‖∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
      (ρ * (ρ + 1))‖ ≤
      x ^ (3 / 2 : ℝ) * ∑ ρ ∈ Z,
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖ := by
    calc ‖∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
          (ρ * (ρ + 1))‖ ≤
          ∑ ρ ∈ Z,
            ‖((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
              (ρ * (ρ + 1))‖ := norm_sum_le Z _
      _ = ∑ ρ ∈ Z, x ^ (3 / 2 : ℝ) *
            (((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖) :=
          Finset.sum_congr rfl fun ρ hr => hterm ρ hr
      _ = x ^ (3 / 2 : ℝ) * ∑ ρ ∈ Z,
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖ :=
          (Finset.mul_sum _ _ _).symm
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n - x ^ 2 / 2|
        = ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
            ((x ^ 2 / 2 : ℝ) : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (2 * x ^ 2 * (Real.log T + 5) / T + 4 * x) +
          ‖∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((x : ℝ) : ℂ) ^ (ρ + 1) /
            (ρ * (ρ + 1))‖ := h2
    _ ≤ (2 * x ^ 2 * (Real.log T + 5) / T + 4 * x) +
          x ^ (3 / 2 : ℝ) * ∑ ρ ∈ Z,
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖ :=
          (add_le_add (le_refl _) h3)
    _ = x ^ (3 / 2 : ℝ) * ∑ ρ ∈ Z,
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖ +
          (2 * x ^ 2 * (Real.log T + 5) / T + 4 * x) := by ring

noncomputable def ker (w : ℂ) : ℝ := (1 / (1 - w) + 1 / w).re

lemma ker_alg {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    (1 : ℂ) / (1 - w) + 1 / w = 1 / (w * (1 - w)) := by
  field_simp [h0, h1]
  ring

lemma ker_nonneg {w : ℂ} (h : 0 < w.re ∧ w.re < 1) : 0 ≤ ker w := by
  obtain ⟨hl, hr1⟩ := h
  have h0 : w ≠ 0 := by
    intro e
    rw [e, Complex.zero_re] at hl
    linarith
  have h1 : w ≠ 1 := by
    intro e
    rw [e, Complex.one_re] at hr1
    linarith
  unfold ker
  rw [ker_alg h0 h1, Complex.div_re]
  simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, zero_div, add_zero]
  have hw : (w * (1 - w)).re = w.re * (1 - w.re) + w.im ^ 2 := by
    rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [hw]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  nlinarith [sq_nonneg w.im, hl.le, sub_nonneg.mpr hr1.le]

lemma inv_norm_le_ker {w : ℂ} (hw : w.re = 1 / 2) : (1 : ℝ) / ‖w * (w + 1)‖ ≤ ker w := by
  have h0 : w ≠ 0 := by
    intro e
    rw [e, Complex.zero_re] at hw
    norm_num at hw
  have h1 : w ≠ 1 := by
    intro e
    rw [e, Complex.one_re] at hw
    norm_num at hw
  have hke : ker w = (w * (1 - w)).re / Complex.normSq (w * (1 - w)) := by
    unfold ker
    rw [ker_alg h0 h1, Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, zero_div, add_zero]
  have hx0 : (0 : ℝ) < 1 / 4 + w.im ^ 2 := by nlinarith [sq_nonneg w.im]
  have hw2 : w * (1 - w) = ((1 / 4 + w.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, hw] <;>
      ring
  have hkr : ker w = 1 / (1 / 4 + w.im ^ 2) := by
    rw [hke, hw2, Complex.ofReal_re, Complex.normSq_ofReal]
    field_simp
  have hn1 : ‖w‖ ^ 2 = 1 / 4 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw]
    ring
  have hn2 : ‖w + 1‖ ^ 2 = 9 / 4 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, hw]
    ring
  have hge : 1 / 4 + w.im ^ 2 ≤ ‖w‖ * ‖w + 1‖ := by
    have hsq : (1 / 4 + w.im ^ 2) ^ 2 ≤ (‖w‖ * ‖w + 1‖) ^ 2 := by
      rw [mul_pow, hn1, hn2]
      nlinarith [sq_nonneg w.im]
    have e1 : Real.sqrt ((1 / 4 + w.im ^ 2) ^ 2) = 1 / 4 + w.im ^ 2 := Real.sqrt_sq hx0.le
    have e2 : Real.sqrt ((‖w‖ * ‖w + 1‖) ^ 2) = ‖w‖ * ‖w + 1‖ :=
      Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [← e1, ← e2]
    exact Real.sqrt_le_sqrt hsq
  have hnrm : (0 : ℝ) < ‖w‖ * ‖w + 1‖ := by
    refine mul_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr ?_)
    · intro e
      rw [e, Complex.zero_re] at hw
      norm_num at hw
    · intro e
      have hre := congrArg Complex.re e
      rw [Complex.add_re, Complex.one_re, hw, Complex.zero_re] at hre
      norm_num at hre
  rw [hkr, norm_mul]
  exact (one_div_le_one_div hnrm hx0).mpr hge

theorem zero_sum_le
    (hRH : ∀ s : ℂ, 0 < s.re ∧ s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    (Z : Finset ℂ)
    (hmem : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) :
    ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      2 * SchoenfeldRH.xiConst := by
  classical
  have hform : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
      Complex.riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 :=
    fun s hs0 hs1 => Complex.riemannXi_eq_mul_completedRiemannZeta hs0 hs1
  have hξ (ρ : ℂ) (hρ : ρ ∈ Z) : Complex.riemannXi ρ = 0 :=
    (XiZetaOrder.zero_iff Complex.riemannXi hform ρ ⟨(hmem ρ hρ).1, (hmem ρ hρ).2.1⟩).mp
      (hmem ρ hρ).2.2
  have hord (ρ : ℂ) (hρ : ρ ∈ Z) :
      analyticOrderNatAt riemannZeta ρ = analyticOrderNatAt Complex.riemannXi ρ :=
    XiZetaOrder.order_eq Complex.riemannXi hform Complex.differentiable_riemannXi ρ
      ⟨(hmem ρ hρ).1, (hmem ρ hρ).2.1⟩
  have hRHξ (w : {ρ : ℂ // Complex.riemannXi ρ = 0}) : (w : ℂ).re = 1 / 2 := by
    have hst := SchoenfeldRH.riemannXi_zero_re_mem w.property
    exact hRH w ⟨hst.1, hst.2⟩
      ((XiZetaOrder.zero_iff Complex.riemannXi hform w ⟨hst.1, hst.2⟩).mpr w.property)
  have hnonneg (i : {ρ : ℂ // Complex.riemannXi ρ = 0}) :
      0 ≤ (analyticOrderNatAt Complex.riemannXi i : ℝ) * ker i :=
    mul_nonneg (Nat.cast_nonneg _) (ker_nonneg (SchoenfeldRH.riemannXi_zero_re_mem i.property))
  have hne : Complex.riemannXi (1 : ℂ) ≠ 0 := by
    rw [SchoenfeldRH.riemannXi_one]
    norm_num
  have hH : HasSum (fun ρ : {ρ : ℂ // Complex.riemannXi ρ = 0} =>
      ((analyticOrderNatAt Complex.riemannXi ρ : ℕ) : ℂ) * (1 / (1 - (ρ : ℂ)) + 1 / (ρ : ℂ)))
      ((2 * SchoenfeldRH.xiConst : ℝ) : ℂ) := by
    have h := SchoenfeldRH.hasSum_hadamard_riemannXi (s := (1 : ℂ)) hne
    convert h using 1
    · rw [SchoenfeldRH.deriv_div_riemannXi_one]
      push_cast
      ring
  have hHr : HasSum (fun ρ : {ρ : ℂ // Complex.riemannXi ρ = 0} =>
      (analyticOrderNatAt Complex.riemannXi ρ : ℝ) * ker ρ) (2 * SchoenfeldRH.xiConst) := by
    convert Complex.hasSum_re hH using 1
    · simp [ker, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, sub_zero]
  have hle2 : ∑' ρ : {ρ : ℂ // Complex.riemannXi ρ = 0},
      (analyticOrderNatAt Complex.riemannXi ρ : ℝ) * ker ρ = 2 * SchoenfeldRH.xiConst :=
    hHr.tsum_eq
  let g' : {ρ : ℂ // ρ ∈ Z} → {ρ : ℂ // Complex.riemannXi ρ = 0} :=
    fun ρ => ⟨ρ.val, hξ ρ.val ρ.property⟩
  have hgi : Set.InjOn g' (↑Z.attach : Set _) := by
    intro a _ b _ e
    exact Subtype.ext (congrArg (fun x : {ρ : ℂ // Complex.riemannXi ρ = 0} => (x : ℂ)) e)
  have hcore (a : {ρ : ℂ // ρ ∈ Z}) :
      ((analyticOrderNatAt riemannZeta a.val : ℕ) : ℝ) / ‖a.val * (a.val + 1)‖ ≤
        (analyticOrderNatAt Complex.riemannXi (g' a) : ℝ) * ker (g' a) := by
    have h1 : (g' a : ℂ) = a.val := rfl
    rw [h1, hord a.val a.property]
    have h := inv_norm_le_ker (hRHξ ⟨a.val, hξ a.val a.property⟩)
    have hpos : (0 : ℝ) ≤ (analyticOrderNatAt Complex.riemannXi a.val : ℝ) := Nat.cast_nonneg _
    rw [← inv_eq_one_div] at h
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h hpos
  calc ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖
      = ∑ a ∈ Z.attach, ((analyticOrderNatAt riemannZeta a.val : ℕ) : ℝ) / ‖a.val * (a.val + 1)‖ :=
        (Finset.sum_attach Z _).symm
    _ ≤ ∑ a ∈ Z.attach, (analyticOrderNatAt Complex.riemannXi (g' a) : ℝ) * ker (g' a) :=
        Finset.sum_le_sum fun a _ => hcore a
    _ = ∑ x ∈ Z.attach.image g', (analyticOrderNatAt Complex.riemannXi x : ℝ) * ker x :=
        (Finset.sum_image
          (f := fun x : {ρ : ℂ // Complex.riemannXi ρ = 0} =>
            (analyticOrderNatAt Complex.riemannXi x : ℝ) * ker x) hgi).symm
    _ ≤ ∑' ρ : {ρ : ℂ // Complex.riemannXi ρ = 0},
          (analyticOrderNatAt Complex.riemannXi ρ : ℝ) * ker ρ :=
        Summable.sum_le_tsum (Z.attach.image g') (fun i _ => hnonneg i) hHr.summable
    _ = 2 * SchoenfeldRH.xiConst := hle2

theorem core (x T : ℝ) (hx : 2 ≤ x) (hT : 3 ≤ T)
    (hRH : ∀ s : ℂ, 0 < s.re ∧ s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n - x ^ 2 / 2| ≤
      x ^ (3 / 2 : ℝ) * (2 * SchoenfeldRH.xiConst) +
        (2 * x ^ 2 * (Real.log T + 5) / T + 4 * x) := by
  obtain ⟨Z, hmem, hZ⟩ := spec x T hx hT hRH
  have hb := zero_sum_le hRH Z fun ρ hρ => by
    have h := (hmem ρ).mp hρ
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  have hpow0 : (0 : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _
  refine calc _ ≤ x ^ (3 / 2 : ℝ) * ∑ ρ ∈ Z,
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ * (ρ + 1)‖ + _ := hZ
    _ ≤ x ^ (3 / 2 : ℝ) * (2 * SchoenfeldRH.xiConst) + _ := by
        have hmul := mul_le_mul_of_nonneg_left hb hpow0
        linarith

end RhPsi1Explicit_aux

end Conjectures.Goldbach

theorem Conjectures.Goldbach.RhPsi1Explicit (x T : ℝ) (hx : 2 ≤ x) (hT : 3 ≤ T)
    (hRH : RiemannHypothesis) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n - x ^ 2 / 2| ≤
      x ^ (3 / 2 : ℝ) / 20 + (2 * x ^ 2 * (Real.log T + 5) / T + 4 * x) := by
  have hst : ∀ s : ℂ, 0 < s.re ∧ s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
    intro s hs hz
    refine hRH s hz ?_ ?_
    · intro hex
      obtain ⟨n, hn⟩ := hex
      have h1 := congrArg Complex.re hn
      have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp at h1
      linarith
    · intro e
      rw [e, Complex.one_re] at hs
      linarith [hs.2]
  have hbound := Conjectures.Goldbach.RhPsi1Explicit_aux.core x T hx hT hst
  have hxi : (2 : ℝ) * SchoenfeldRH.xiConst ≤ 1 / 20 := SchoenfeldRH.two_mul_xiConst_lt.le
  have hx0 : (0 : ℝ) < x := by linarith
  have hp : (0 : ℝ) < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hmul := mul_le_mul_of_nonneg_left hxi (le_of_lt hp)
  linarith

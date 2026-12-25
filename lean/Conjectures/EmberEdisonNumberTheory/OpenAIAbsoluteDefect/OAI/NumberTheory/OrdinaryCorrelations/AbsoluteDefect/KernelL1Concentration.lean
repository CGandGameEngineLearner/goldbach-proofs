import Conjectures.EmberEdisonNumberTheory.OpenAIAbsoluteDefect.OAI.NumberTheory.OrdinaryCorrelations.AbsoluteDefect.KernelWindow

namespace OAI

noncomputable section
open scoped BigOperators
open MeasureTheory intervalIntegral
open Finset
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Filter
open MeasureTheory Filter
open MeasureTheory
open MeasureTheory Set
open Set MeasureTheory Complex
open Set
open Finset Filter
open ArithmeticFunction
open MeasureTheory Finset

namespace OrdinarySharpWindow
open MeasureTheory Finset

private lemma concentration_quadratic {q : ℝ} (hq : 0 < q) (r : ℝ) :
    r ≤ q + r ^ 2 / (4 * q) := by
  have h4 : 0 < 4 * q := mul_pos (by norm_num) hq
  have hs : (r - q) * (4 * q) ≤ r ^ 2 := by
    nlinarith only [sq_nonneg (r - 2 * q)]
  have hd : r - q ≤ r ^ 2 / (4 * q) := (le_div_iff₀ h4).mpr hs
  linarith only [hd]

private lemma concentration_outside_distance {c x t : ℝ} (hlo : c ≤ t)
    (hhi : t ≤ c + 1) (hx : x ∉ Set.Icc (c - 1) (c + 2)) :
    1 ≤ |x - t| := by
  have hout : x < c - 1 ∨ c + 2 < x := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hx
  rcases hout with hleft | hright
  · linarith only [hlo, hleft, neg_le_abs (x - t)]
  · linarith only [hhi, hright, le_abs_self (x - t)]

private lemma concentration_tail_bound {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (u : ι → ℝ) {G : ℝ → ℝ} (hG0 : ∀ z, 0 ≤ G z) (x : ℝ)
    (hfar : ∀ n ∈ s, 1 ≤ |x - u n|) :
    ‖kernelWindow s a u G x‖ ≤ ∑ n ∈ s, ‖a n‖ * (G (x - u n) * |x - u n|) := by
  unfold kernelWindow
  refine (norm_sum_le s (fun n => a n * (G (x - u n) : ℂ))).trans ?_
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
  calc
    ‖a n‖ * G (x - u n) = (‖a n‖ * G (x - u n)) * 1 := (mul_one _).symm
    _ ≤ (‖a n‖ * G (x - u n)) * |x - u n| :=
      mul_le_mul_of_nonneg_left (hfar n hn) (mul_nonneg (norm_nonneg _) (hG0 _))
    _ = ‖a n‖ * (G (x - u n) * |x - u n|) := mul_assoc _ _ _

private lemma concentration_pointwise {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (u : ι → ℝ) {G : ℝ → ℝ} (hG0 : ∀ z, 0 ≤ G z) {c q : ℝ}
    (hcentres : ∀ n ∈ s, c ≤ u n ∧ u n ≤ c + 1) (hq : 0 < q) (x : ℝ) :
    ‖kernelWindow s a u G x‖ ≤
      (Set.Icc (c - 1) (c + 2)).indicator (fun _ : ℝ => q) x +
        ‖kernelWindow s a u G x‖ ^ 2 / (4 * q) +
        ∑ n ∈ s, ‖a n‖ * (G (x - u n) * |x - u n|) := by
  by_cases hx : x ∈ Set.Icc (c - 1) (c + 2)
  · rw [Set.indicator_of_mem hx]
    have htail : 0 ≤ ∑ n ∈ s, ‖a n‖ * (G (x - u n) * |x - u n|) :=
      Finset.sum_nonneg (fun n _ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hG0 _) (abs_nonneg _)))
    exact (concentration_quadratic hq ‖kernelWindow s a u G x‖).trans
      (le_add_of_nonneg_right htail)
  · rw [Set.indicator_of_notMem hx, zero_add]
    have hfar (n : ι) (hn : n ∈ s) : 1 ≤ |x - u n| :=
      concentration_outside_distance (hcentres n hn).1 (hcentres n hn).2 hx
    have h4 : 0 ≤ 4 * q := mul_nonneg (by norm_num) hq.le
    have hdiv : 0 ≤ ‖kernelWindow s a u G x‖ ^ 2 / (4 * q) :=
      div_nonneg (sq_nonneg _) h4
    exact (concentration_tail_bound s a u hG0 x hfar).trans (le_add_of_nonneg_left hdiv)

private lemma concentration_indicator (c q : ℝ) :
    Integrable ((Set.Icc (c - 1) (c + 2)).indicator (fun _ : ℝ => q)) ∧
    (∫ x : ℝ, (Set.Icc (c - 1) (c + 2)).indicator (fun _ : ℝ => q) x) = 3 * q := by
  constructor
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const («μ» := volume) (s := Set.Icc (c - 1) (c + 2))
        (by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_ne_top))
  · have hlength : c + 2 - (c - 1) = 3 := by ring
    rw [MeasureTheory.integral_indicator_const q measurableSet_Icc, Real.volume_real_Icc,
      hlength, max_eq_left (show (0 : ℝ) ≤ 3 by norm_num), smul_eq_mul]

private lemma concentration_moment {ι : Type*} (s : Finset ι) (a : ι → ℂ) (u : ι → ℝ)
    {G : ℝ → ℝ} (hG1 : Integrable (fun z : ℝ => G z * |z|)) :
    Integrable (fun x : ℝ => ∑ n ∈ s, ‖a n‖ * (G (x - u n) * |x - u n|)) ∧
    (∫ x : ℝ, ∑ n ∈ s, ‖a n‖ * (G (x - u n) * |x - u n|)) =
      (∑ n ∈ s, ‖a n‖) * (∫ z : ℝ, G z * |z|) := by
  have hterm (n : ι) : Integrable (fun x : ℝ => ‖a n‖ * (G (x - u n) * |x - u n|)) :=
    (hG1.comp_sub_right (u n)).const_mul (‖a n‖)
  refine ⟨integrable_finsetSum s (fun n _ => hterm n), ?_⟩
  rw [MeasureTheory.integral_finsetSum s (fun n _ => hterm n), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [MeasureTheory.integral_const_mul]
  exact congrArg (fun z : ℝ => ‖a n‖ * z)
    (integral_sub_right_eq_self (fun z : ℝ => G z * |z|) (u n))

private lemma concentration_integral_add_three {I D T : ℝ → ℝ}
    (hI : Integrable I) (hD : Integrable D) (hT : Integrable T) :
    (∫ x : ℝ, I x + D x + T x) =
      (∫ x : ℝ, I x) + (∫ x : ℝ, D x) + (∫ x : ℝ, T x) := by
  exact (MeasureTheory.integral_add (hI.add hD) hT).trans
    (congrArg (fun v : ℝ => v + (∫ x : ℝ, T x)) (MeasureTheory.integral_add hI hD))

private lemma concentration_integral_bound {F T : ℝ → ℝ} (hF : Integrable F)
    (hE : Integrable (fun x : ℝ => F x ^ 2)) (hT : Integrable T) (c q : ℝ)
    (hpointwise : ∀ x : ℝ, F x ≤
      (Set.Icc (c - 1) (c + 2)).indicator (fun _ : ℝ => q) x + F x ^ 2 / (4 * q) + T x) :
    (∫ x : ℝ, F x) ≤ 3 * q + (∫ x : ℝ, F x ^ 2) / (4 * q) + (∫ x : ℝ, T x) := by
  let I : ℝ → ℝ := (Set.Icc (c - 1) (c + 2)).indicator (fun _ : ℝ => q)
  let D : ℝ → ℝ := fun x => F x ^ 2 / (4 * q)
  have hI : Integrable I := (concentration_indicator c q).1
  have hD : Integrable D := hE.div_const (4 * q)
  have hI_integral : (∫ x : ℝ, I x) = 3 * q := (concentration_indicator c q).2
  have hD_integral : (∫ x : ℝ, D x) = (∫ x : ℝ, F x ^ 2) / (4 * q) :=
    MeasureTheory.integral_div (4 * q) (fun x : ℝ => F x ^ 2)
  have hsum : Integrable (I + D + T) := (hI.add hD).add hT
  have hle (x : ℝ) : F x ≤ (I + D + T) x := hpointwise x
  calc
    _ ≤ ∫ x : ℝ, I x + D x + T x := MeasureTheory.integral_mono hF hsum hle
    _ = (∫ x : ℝ, I x) + (∫ x : ℝ, D x) + (∫ x : ℝ, T x) :=
      concentration_integral_add_three hI hD hT
    _ = _ := congrArg (fun v : ℝ => v + (∫ x : ℝ, T x))
      (congrArg₂ (fun a b : ℝ => a + b) hI_integral hD_integral)

set_option maxHeartbeats 2400000 in
theorem kernel_l1_concentration {ι : Type*} (s : Finset ι) (a : ι→ℂ) (u : ι→ℝ)
    {G : ℝ→ℝ} (hG : Integrable G) (hG0 : ∀z,0≤G z)
    (hG1 : Integrable (fun z : ℝ=>G z*|z|))
    (hE : Integrable (fun x : ℝ=>‖kernelWindow s a u G x‖^2))
    {c q : ℝ} (hcentres : ∀n∈s,c≤u n ∧ u n≤c+1) (hq : 0<q) :
    (∫x : ℝ,‖kernelWindow s a u G x‖)≤
      3*q+(∫x : ℝ,‖kernelWindow s a u G x‖^2)/(4*q)+
        (∑n∈s,‖a n‖)*(∫z : ℝ,G z*|z|) := by
  obtain ⟨hT, hT_integral⟩ := concentration_moment s a u hG1
  have hbound := concentration_integral_bound
    (kernelWindow_integrable s a u hG).norm hE hT c q
    (concentration_pointwise s a u hG0 hcentres hq)
  rw [hT_integral] at hbound
  exact hbound

end OrdinarySharpWindow

end

end OAI

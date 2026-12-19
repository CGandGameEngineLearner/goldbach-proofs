module

public import EHP.InverseSpeedComparison
public import EHP.FiniteDensityDifference

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal ComplexConjugate

namespace EHP

theorem inverse_circleThroughZero_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) :
    μH[1] (p.eval ⁻¹' circleThroughZero a t) < ⊤ := by
  rw [inverse_circleThroughZero_eq_lemniscate p a ha t ht]
  apply length_lt_top
  simpa only [natDegree_sub_C, natDegree_C_mul (Complex.ofReal_ne_zero.mpr ht)] using hn

theorem clippedCircleInverse_eq_preimage (p : ℂ[X]) (a : ℂ) (t R : ℝ) :
    clippedCircleInverse p a t R = p.eval ⁻¹' (closedBall 0 R ∩ circleThroughZero a t) := by
  ext z
  simp only [clippedCircleInverse, mem_ofPred_eq, mem_preimage, mem_inter_iff,
    mem_closedBall, dist_zero_right, and_comm]

theorem inverse_circleThroughZero_length_split (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) (R : ℝ) :
    (μH[1] (p.eval ⁻¹' circleThroughZero a t)).toReal =
      (μH[1] (clippedCircleInverse p a t R)).toReal +
      (μH[1] (p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal := by
  let S := p.eval ⁻¹' circleThroughZero a t
  let A := p.eval ⁻¹' closedBall (0 : ℂ) R
  have hfinite : μH[1] S < ⊤ := inverse_circleThroughZero_length_lt_top p hn a ha t ht
  have hA : MeasurableSet A := p.continuous.measurable isClosed_closedBall.measurableSet
  have H := measure_inter_add_sdiff (μ := μH[1]) S hA
  have h₁ : μH[1] (S ∩ A) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hfinite).ne
  have h₂ : μH[1] (S \ A) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hfinite).ne
  have he₁ : S ∩ A = clippedCircleInverse p a t R := by
    rw [clippedCircleInverse_eq_preimage]
    ext z
    exact and_comm
  have he₂ : S \ A = p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t) := by
    ext z
    exact and_comm
  have Hr := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add h₁ h₂, he₁, he₂] at Hr
  exact Hr.symm

/-- Uniform control of the difference of the two tail lengths. The
bound applies to whole parameter regions through their coefficient bound. -/
theorem circle_tail_length_difference_le (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0)
    (R : ℝ) (hR : 0 < R)
    (hlarge : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < R) :
    |(μH[1] (p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal -
      (μH[1] (q.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal| ≤
      8 * Real.pi * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        R ^ (-(p.natDegree : ℝ)⁻¹) / (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹)) := by
  have hnp : 0 < p.natDegree := by omega
  have hnq : 0 < q.natDegree := by rwa [hd]
  let S := (closedBall (0 : ℂ) R)ᶜ ∩ circleThroughZero a t
  let μ := (μH[1] : Measure ℂ).restrict S
  have hclosed : MeasurableSet (closedBall (0 : ℂ) R) := isClosed_closedBall.measurableSet
  have hpint : μH[1] (p.eval ⁻¹' S) = ∫⁻ w, inverseSpeed p w ∂μ :=
    inverse_length_compact_inter p hnp _ (isCompact_circleThroughZero a ha t ht)
      (circleThroughZero_length_lt_top a ha t ht) _ hclosed.compl
  have hqint : μH[1] (q.eval ⁻¹' S) = ∫⁻ w, inverseSpeed q w ∂μ :=
    inverse_length_compact_inter q hnq _ (isCompact_circleThroughZero a ha t ht)
      (circleThroughZero_length_lt_top a ha t ht) _ hclosed.compl
  have hpf : (∫⁻ w, inverseSpeed p w ∂μ) ≠ ⊤ := by
    rw [← hpint]
    exact ((measure_mono (preimage_mono inter_subset_right)).trans_lt
      (inverse_circleThroughZero_length_lt_top p hnp a ha t ht)).ne
  have hqf : (∫⁻ w, inverseSpeed q w ∂μ) ≠ ⊤ := by
    rw [← hqint]
    exact ((measure_mono (preimage_mono inter_subset_right)).trans_lt
      (inverse_circleThroughZero_length_lt_top q hnq a ha t ht)).ne
  have H := abs_toReal_lintegral_sub_le μ (inverseSpeed p) (inverseSpeed q)
    (inverseSpeed_measurable p hnp).aemeasurable (inverseSpeed_measurable q hnq).aemeasurable hpf hqf
  have Hinter : (∫⁻ w, ENNReal.ofReal
      |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ∂μ) ≤
      ∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal
        |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
          ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t)) := by
    change (∫⁻ w in S, _ ∂(μH[1] : Measure ℂ)) ≤ _
    rw [show S = (closedBall (0 : ℂ) R)ᶜ ∩ circleThroughZero a t from rfl,
      ← Measure.restrict_restrict hclosed.compl]
    apply lintegral_mono_set
    intro w hw
    exact (lt_of_not_ge (by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right] using hw)).le
  have Hbound := Hinter.trans
    (inverseSpeed_pair_circle_tail p q hp hq hn hd hcp hcq C₀ hC hpc hqc a ha t ht R hR hlarge)
  have Hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top Hbound
  rw [ENNReal.toReal_ofReal] at Hreal
  · simpa only [← hpint, ← hqint, S] using H.trans Hreal
  · have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
    have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hden : 0 < 1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hx))
    have hK : 0 ≤ (p.natDegree - 1 : ℝ) * C₀ := mul_nonneg (by linarith) hC
    positivity

end EHP

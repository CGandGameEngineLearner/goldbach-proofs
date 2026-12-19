module

public import EHP.CircleTailLengthComparison
public import EHP.ClippedLineDeficit
public import EHP.UniformCutoffLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate

namespace EHP

theorem exists_common_coefficient_bound (P : ℕ → ℂ[X]) (p q : ℂ[X])
    (hd : ∀ k, (P k).natDegree = p.natDegree) (hdq : q.natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ k j, j < (P k).natDegree → ‖(P k).coeff j‖ ≤ C₀) ∧
      ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀ := by
  let v : ℕ → Fin p.natDegree → ℂ := fun k j => (P k).coeff j
  have hv : Tendsto v atTop (𝓝 (fun j : Fin p.natDegree => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₁, hC₁, hbound⟩ := hv.cauchySeq.isBounded_range.exists_pos_norm_le
  let b : Fin p.natDegree → ℂ := fun j => q.coeff j
  refine ⟨C₁ + ‖b‖, by positivity, ?_, ?_⟩
  · intro k j hj
    have hjn : j < p.natDegree := by rwa [hd k] at hj
    exact ((norm_le_pi_norm (v k) ⟨j, hjn⟩).trans
      (hbound (v k) ⟨k, rfl⟩)).trans (by linarith [norm_nonneg b])
  · intro j hj
    have hjn : j < p.natDegree := by rwa [hdq] at hj
    exact (norm_le_pi_norm b ⟨j, hjn⟩).trans (by linarith)

/-- Full circle-to-line limit for differences of inverse lengths.
The comparison polynomial is arbitrary of the same degree. The proof
includes singular fibers and imposes no condition on critical values. -/
theorem tendsto_circle_inverse_length_difference
    (P : ℕ → ℂ[X]) (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hdq : q.natDegree = p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hcenter : ∀ k, IsCentered (P k)) (hcenterq : IsCentered q)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun k =>
      (μH[1] (q.eval ⁻¹' circleThroughZero (A k) (T k))).toReal -
      (μH[1] ((P k).eval ⁻¹' circleThroughZero (A k) (T k))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a) - affineLineDeficit q 0 (conj a))) := by
  have hnp : 0 < p.natDegree := by omega
  have hnq : 0 < q.natDegree := by rwa [hdq]
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hnp
  obtain ⟨C₀, hC, hcP, hcq⟩ := exists_common_coefficient_bound P p q hd hdq hc
  let B := (p.natDegree + 1 : ℝ) * (C₀ + 1) *
    (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree
  let K := 8 * Real.pi * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀))
  let E : ℝ → ℝ := fun R => K * (R ^ p.natDegree) ^ (-(p.natDegree : ℝ)⁻¹) /
    (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))
  let f : ℝ → ℕ → ℝ := fun R k =>
    (μH[1] (clippedCircleInverse q (A k) (T k) (R ^ p.natDegree))).toReal -
    (μH[1] (clippedCircleInverse (P k) (A k) (T k) (R ^ p.natDegree))).toReal
  let g : ℝ → ℝ := fun R =>
    (μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree))).toReal -
    (μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree))).toReal
  apply tendsto_of_uniform_cutoff _ f g E _ (max 1 B)
  · intro R hR
    have hRpos : 0 < R := lt_trans (by norm_num : (0 : ℝ) < 1)
      ((le_max_left 1 B).trans_lt hR)
    have hpfin := clippedCircle_zero_length_lt_top p hp hnp a ha R
    have hqfin : μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree)) < ⊤ := by
      simpa only [hdq] using clippedCircle_zero_length_lt_top q hq hnq a ha R
    have HP := (ENNReal.tendsto_toReal hpfin.ne).comp
      (tendsto_clippedCircle_length P p hp hnp hP hd hc A a hA ha haT T hT hTlim
        (R ^ p.natDegree) (pow_nonneg hRpos.le _))
    have HQ := (ENNReal.tendsto_toReal hqfin.ne).comp
      (tendsto_clippedCircle_length (fun _ => q) q hq hnq (fun _ => hq) (fun _ => rfl)
        (fun _ => tendsto_const_nhds) A a hA ha haT T hT hTlim
          (R ^ p.natDegree) (pow_nonneg hRpos.le _))
    exact HQ.sub HP
  · intro R hR k
    have hR1 : 1 < R := (le_max_left 1 B).trans_lt hR
    have hRpos : 0 < R := lt_trans (by norm_num) hR1
    have hpow : R ≤ R ^ p.natDegree := by
      simpa only [pow_one] using pow_le_pow_right₀ hR1.le (show 1 ≤ p.natDegree by omega)
    have hlarge : B < R ^ p.natDegree := ((le_max_right 1 B).trans_lt hR).trans_le hpow
    have H := circle_tail_length_difference_le (P k) q (hP k) hq
      (by simpa only [hd k] using hn) (by rw [hdq, hd k])
      (hcenter k) hcenterq C₀ hC.le (hcP k) hcq (A k) (hA k) (T k) (hT k)
      (R ^ p.natDegree) (pow_pos hRpos _) (by simpa only [hd k] using hlarge)
    rw [hd k] at H
    dsimp only [f, E, K]
    rw [inverse_circleThroughZero_length_split q hnq (A k) (hA k) (T k) (hT k)
        (R ^ p.natDegree),
      inverse_circleThroughZero_length_split (P k) (hnP k) (A k) (hA k) (T k) (hT k)
        (R ^ p.natDegree)]
    convert H using 1
    rw [abs_sub_comm]
    congr 1
    ring
  · have hnR : (0 : ℝ) < p.natDegree := by exact_mod_cast hnp
    have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr hnR
    have H := (((tendsto_rpow_neg_atTop hx).comp
      (tendsto_pow_atTop hnp.ne')).const_mul K).div_const
        (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))
    simpa only [mul_zero, zero_div, Function.comp_def, E] using H
  · exact tendsto_clippedLine_length_difference p q hp hq hnp hdq a ha

end EHP

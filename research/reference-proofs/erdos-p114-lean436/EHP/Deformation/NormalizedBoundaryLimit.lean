module

public import EHP.Deformation.TranslatedCircle
public import EHP.PowerCircleScaling
public import EHP.AffineLineChanges

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate

namespace EHP

theorem centered_sub_C (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (c : ℂ) :
    IsCentered (p - C c) := by
  simp only [IsCentered, natDegree_sub_C, coeff_sub, coeff_C,
    ite_eq_right (show p.natDegree - 1 ≠ 0 by omega), sub_zero]
  exact hc

theorem tendsto_mobiusTranslatedDirection (β : ℕ → ℂ) (ξ v : ℂ)
    (hβ : Tendsto β atTop (𝓝 ξ)) (hξ : ‖ξ‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    Tendsto (fun k => mobiusTranslatedDirection (β k) v) atTop (𝓝 (I * ξ)) := by
  have hc := (mobius_parameter_hasDerivAt hpole).continuousAt.tendsto.comp hβ
  have ht : Tendsto (fun k => 1 - ‖β k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hξ, one_pow, sub_self] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hβ.norm.pow 2))
  have htc := (Complex.continuous_ofReal.tendsto 0).comp ht
  have hconj := (Complex.continuous_conj.tendsto (mobius ξ v)).comp hc
  have H := (hβ.sub (htc.mul hconj)).const_mul I
  simpa only [ofReal_zero, zero_mul, sub_zero, Function.comp_def, mobiusTranslatedDirection] using H

theorem normalized_mobius_length_difference_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (β v : ℂ) (hβ : ‖β‖ < 1) (hv : ‖v‖ = 1) :
    (μH[1] ((fun z : ℂ => z ^ p.natDegree) ⁻¹'
      circleThroughZero (mobiusTranslatedDirection β v) (1 - ‖β‖ ^ 2))).toReal -
      (μH[1] ((p - C (mobius β v)).eval ⁻¹'
        circleThroughZero (mobiusTranslatedDirection β v) (1 - ‖β‖ ^ 2))).toReal =
    (1 - ‖β‖ ^ 2) ^ (-(p.natDegree : ℝ)⁻¹) *
      ((length (model p.natDegree)).toReal -
        (length (circleNormalizedPolynomial p β (circleNormalizationScale p.natDegree β))).toReal) := by
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have Hmodel := power_circleThroughZero_length p.natDegree hn
    (mobiusTranslatedDirection β v) (mobiusTranslatedDirection_norm β v hβ hv) _ ht
  obtain ⟨hs, hpow⟩ := circleNormalizationScale_spec p.natDegree hn β hβ
  have Hnorm := congrArg ENNReal.toReal
    (circleNormalizedPolynomial_length p β hβ _ hs hpow)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le] at Hnorm
  rw [Hmodel, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    inverse_translated_mobius_circle p β v hβ hv, Hnorm]
  rw [Real.rpow_neg ht.le]
  change _ = (circleNormalizationScale p.natDegree β)⁻¹ * _
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  rfl

/-- The full normalized circle-to-line limit along an arbitrary
coefficient-convergent sequence. Critical values need not be simple. -/
theorem tendsto_normalized_mobius_length_difference_seq
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hcenter : ∀ k, IsCentered (P k))
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (β : ℕ → ℂ) (ξ : ℂ) (hβ : ∀ k, ‖β k‖ < 1) (hξ : ‖ξ‖ = 1)
    (hβlim : Tendsto β atTop (𝓝 ξ))
    (v : ℂ) (hv : ‖v‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    Tendsto (fun k => (1 - ‖β k‖ ^ 2) ^ (-(p.natDegree : ℝ)⁻¹) *
      ((length (model p.natDegree)).toReal -
        (length (circleNormalizedPolynomial (P k) (β k)
          (circleNormalizationScale p.natDegree (β k)))).toReal)) atTop
      (𝓝 (affineLineDeficit p (mobius ξ v) (conj (I * ξ)))) := by
  have hnp : 0 < p.natDegree := by omega
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hnp
  let G : ℕ → ℂ[X] := fun k => P k - C (mobius (β k) v)
  let g : ℂ[X] := p - C (mobius ξ v)
  have hg : g.Monic := monic_sub_C_of_positive_degree p hp hnp _
  have hgd : g.natDegree = p.natDegree := natDegree_sub_C
  have hG (k : ℕ) : (G k).Monic := monic_sub_C_of_positive_degree (P k) (hP k) (hnP k) _
  have hGd (k : ℕ) : (G k).natDegree = g.natDegree := by simp only [G, g, natDegree_sub_C, hd k]
  have hGcenter (k : ℕ) : IsCentered (G k) :=
    centered_sub_C (P k) (by rwa [hd k]) (hcenter k) _
  have hcv := (mobius_parameter_hasDerivAt hpole).continuousAt.tendsto.comp hβlim
  have hGc (j : ℕ) : Tendsto (fun k => (G k).coeff j) atTop (𝓝 (g.coeff j)) := by
    by_cases hj : j = 0
    · subst j
      simpa only [G, g, coeff_sub, coeff_C_zero, Function.comp_def] using (hc 0).sub hcv
    · simpa only [G, g, coeff_sub, coeff_C, ite_eq_right hj, sub_zero] using hc j
  have hA (k : ℕ) := mobiusTranslatedDirection_norm (β k) v (hβ k) hv
  have ha : ‖I * ξ‖ = 1 := by rw [norm_mul, norm_I, hξ, one_mul]
  have haT := tendsto_mobiusTranslatedDirection β ξ v hβlim hξ hpole
  have ht (k : ℕ) : 0 < 1 - ‖β k‖ ^ 2 := by nlinarith [norm_nonneg (β k), hβ k]
  have htlim : Tendsto (fun k => 1 - ‖β k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hξ, one_pow, sub_self] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hβlim.norm.pow 2))
  have H := tendsto_circle_inverse_model_difference G g hg (by rwa [hgd]) hG hGd hGcenter hGc
    (fun k => mobiusTranslatedDirection (β k) v) (I * ξ) hA ha haT
    (fun k => 1 - ‖β k‖ ^ 2) (fun k => (ht k).ne') htlim
  have hD : affineLineDeficit g 0 (conj (I * ξ)) =
      affineLineDeficit p (mobius ξ v) (conj (I * ξ)) := by
    have Hd := affineLineDeficit_add_C g (mobius ξ v) 0 (conj (I * ξ))
    simpa only [g, sub_add_cancel, zero_add] using Hd.symm
  rw [hD] at H
  apply H.congr'
  apply Eventually.of_forall
  intro k
  dsimp only [Function.comp_def]
  have He := normalized_mobius_length_difference_identity (P k) (hnP k) (β k) v (hβ k) hv
  simpa only [hd k, hgd, G] using He

/-- The sequence result yields the full approach from inside the unit
disk, with no restriction on the path approaching the boundary. -/
theorem tendsto_normalized_mobius_length_difference
    (F : ℂ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hF : ∀ β ∈ ball (0 : ℂ) 1,
      (F β).Monic ∧ (F β).natDegree = p.natDegree ∧ IsCentered (F β))
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hc : ∀ j, Tendsto (fun β => (F β).coeff j) (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (p.coeff j)))
    (v : ℂ) (hv : ‖v‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    Tendsto (fun β => (1 - ‖β‖ ^ 2) ^ (-(p.natDegree : ℝ)⁻¹) *
      ((length (model p.natDegree)).toReal -
        (length (circleNormalizedPolynomial (F β) β
          (circleNormalizationScale p.natDegree β))).toReal))
      (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (affineLineDeficit p (mobius ξ v) (conj (I * ξ)))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro β hβ
  have he := hβ.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hm (k : ℕ) : β (k + N) ∈ ball (0 : ℂ) 1 := hN (k + N) (by omega)
  have hshift := hβ.comp (tendsto_add_atTop_nat N)
  have H := tendsto_normalized_mobius_length_difference_seq
    (fun k => F (β (k + N))) p hp hn
    (fun k => (hF _ (hm k)).1) (fun k => (hF _ (hm k)).2.1)
    (fun k => (hF _ (hm k)).2.2) (fun j => (hc j).comp hshift)
    (fun k => β (k + N)) ξ
    (fun k => by simpa only [mem_ball, dist_zero_right] using hm k) hξ
    (hshift.mono_right nhdsWithin_le_nhds) v hv hpole
  exact (tendsto_add_atTop_iff_nat N).mp H

end EHP

module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace EHP

/-- Select a direction with no more than the mean cost, while excluding an
arbitrary null set of directions. -/
theorem exists_direction_integral_le (f : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (T H C : ℝ)
    (hT : 0<T) (_hC : 0≤C) (P : ℝ → Prop) (hP : ∀ᵐ θ : ℝ, P θ)
    (hbound : (∫⁻ θ in Icc (0:ℝ) T, ∫⁻ h in Ioo (0:ℝ) H, f θ h) ≤
      ENNReal.ofReal (T*C)) :
    ∃ θ ∈ Icc (0:ℝ) T, P θ ∧
      (∫⁻ h in Ioo (0:ℝ) H, f θ h) ≤ ENNReal.ofReal C := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) T)
  have hmass : μ univ=ENNReal.ofReal T := by
    simp [μ,Real.volume_Icc]
  have hμ : μ≠0 := by
    intro hz
    have hzero : ENNReal.ofReal T=0 := hmass.symm.trans (by rw [hz]; simp)
    exact (ENNReal.ofReal_pos.mpr hT).ne' hzero
  have hgood : ∀ᵐ θ ∂μ, θ∈Icc (0:ℝ) T ∧ P θ :=
    (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae hP)
  let N : Set ℝ := {θ | ¬(θ∈Icc (0:ℝ) T ∧ P θ)}
  have hN : μ N=0 := (ae_iff).mp hgood
  have hm : Measurable (fun θ => ∫⁻ h in Ioo (0:ℝ) H, f θ h) := hf.lintegral_prod_right
  obtain ⟨θ,hθ,havg⟩ := exists_notMem_null_le_laverage hμ hm.aemeasurable hN
  have hθgood : θ∈Icc (0:ℝ) T ∧ P θ := by simpa only [N,mem_ofPred_eq,not_not] using hθ
  refine ⟨θ,hθgood.1,hθgood.2,havg.trans ?_⟩
  rw [laverage_eq,hmass]
  have hb : (∫⁻ θ, (∫⁻ h in Ioo (0:ℝ) H, f θ h) ∂μ) ≤ ENNReal.ofReal (T*C) := hbound
  apply (ENNReal.div_le_div_right hb _).trans_eq
  rw [ENNReal.ofReal_mul hT.le,mul_comm,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top]

/-- Markov's inequality leaves a measurable proportion of heights with
uniformly bounded cost. The weak conclusion retains the threshold level. -/
theorem exists_many_heights_le (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (H c γ : ℝ) (hH : 0<H) (hc : 0<c) (_hγ : 0≤γ) (hγ1 : γ≤1)
    (hbound : (∫⁻ h in Ioo (0:ℝ) H, f h) ≤ ENNReal.ofReal (c*((1-γ)*H))) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E⊆Ioo 0 H ∧
      ENNReal.ofReal (γ*H) ≤ volume E ∧ ∀ h∈E, f h≤ENNReal.ofReal c := by
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) H)
  let B : Set ℝ := {h | ENNReal.ofReal c<f h}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hf
  have hBbound : μ B ≤ ENNReal.ofReal ((1-γ)*H) := by
    have hM := meas_ge_le_lintegral_div (μ:=μ) hf.aemeasurable
      (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
    have hsub : B ⊆ {h | ENNReal.ofReal c≤f h} := by
      intro h hh
      change ENNReal.ofReal c≤f h
      exact (show ENNReal.ofReal c<f h from hh).le
    refine ((measure_mono hsub).trans hM).trans ?_
    apply (ENNReal.div_le_div_right hbound _).trans_eq
    rw [ENNReal.ofReal_mul hc.le,mul_comm,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  let E := Ioo (0:ℝ) H \ B
  refine ⟨E,measurableSet_Ioo.diff hB,sdiff_subset,?_,?_⟩
  · have hm : μ univ=ENNReal.ofReal H := by simp [μ,Real.volume_Ioo]
    have he : volume E=μ (univ \ B) := by
      rw [Measure.restrict_apply (MeasurableSet.univ.diff hB)]
      congr 1
      ext h
      simp only [E,mem_inter_iff,Set.mem_sdiff,mem_univ,true_and,and_comm]
    rw [he]
    have hsub := (tsub_le_tsub_left hBbound (μ univ)).trans
      (le_measure_sdiff (μ:=μ) (s₁:=univ) (s₂:=B))
    rw [hm] at hsub
    have heq : ENNReal.ofReal H-ENNReal.ofReal ((1-γ)*H)=ENNReal.ofReal (γ*H) := by
      rw [← ENNReal.ofReal_sub H (mul_nonneg (sub_nonneg.mpr hγ1) hH.le)]
      congr 1
      ring
    rwa [heq] at hsub
  · intro h hh
    exact le_of_not_gt hh.2

end EHP

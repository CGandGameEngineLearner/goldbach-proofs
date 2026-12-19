module

public import EHP.BasicGeometry
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- A local inverse with nonzero derivative carries a finite-length target
set to a finite-length source set near the base point. -/
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)

/-- The Hausdorff length is finite when the unit circle contains no critical
value. The singular critical-level case is a separate proof obligation. -/
theorem length_lt_top_of_regular_level (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hregular : ∀ z ∈ lemniscate p, p.derivative.eval z ≠ 0) :
    length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro z hz
  have h := finiteAtFilter_preimage_of_nonzero_derivative p.eval z (p.derivative.eval z)
    (p.hasStrictDerivAt z) (hregular z hz) (Metric.sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
  rwa [← lemniscate_eq_preimage_sphere] at h

end EHP

module

public import EHP.ParallelSliceCost
public import EHP.SliceSelection
public import EHP.RealSliceInnerCount

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Polynomial Complex
open scoped ENNReal NNReal

namespace EHP

theorem ae_slice_regular_direction (n : ℕ) (hn : 0<n) :
    ∀ᵐ θ : ℝ, (Complex.exp ((θ:ℂ)*I)^n).im≠0 := by
  have hae : ∀ᵐ θ : ℝ, Real.sin ((n:ℝ)*θ)≠0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions n hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ:ℂ)*I)^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul,mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((n:ℝ)*θ)
  rwa [he]

/-- Direction and height selection with all exceptional slices removed.
The roots in this statement are arbitrary; the later application uses the
complete root multiset of a normalized higher derivative. -/
theorem exists_parallel_slices_cost_le {m : ℕ} (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) (ξ : Fin m → ℂ) (H γ C : ℝ)
    (hH : 0<H) (hγ : 0≤γ) (hγ1 : γ<1) (hC : 0<C)
    (hbudget : 2*(2*(∑ i,‖ξ i‖)+lineDeficit F) ≤ 2*Real.pi*C) :
    ∃ θ ∈ Icc (0:ℝ) (2*Real.pi),
      (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0 ∧
      ∃ E : Set ℝ, MeasurableSet E ∧ E⊆Ioo 0 H ∧
        ENNReal.ofReal (γ*H) ≤ volume E ∧
        ∀ h∈E, (∀ i,normalProjection θ (ξ i)≠h) ∧
          parallelSliceCost F ξ θ h ≤ ENNReal.ofReal (C/((1-γ)*H)) := by
  have hm := measurable_parallelSliceCost F ξ
  have hb : (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      parallelSliceCost F ξ θ h) ≤ ENNReal.ofReal ((2*Real.pi)*C) :=
    (parallelSliceCost_integral_le F hF hn ξ H).trans (ENNReal.ofReal_le_ofReal hbudget)
  obtain ⟨θ,hθ,hdir,hθint⟩ := exists_direction_integral_le (parallelSliceCost F ξ)
    hm (2*Real.pi) H C (by positivity) hC.le
    (fun θ => (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0)
    (ae_slice_regular_direction F.natDegree hn) hb
  have hd : 0<(1-γ)*H := mul_pos (sub_pos.mpr hγ1) hH
  have hθmeas : Measurable (parallelSliceCost F ξ θ) := by
    simpa only [Function.comp_def,Function.uncurry] using! hm.comp
      (show Measurable (fun h : ℝ => (θ,h)) by fun_prop)
  have heq : (C/((1-γ)*H))*((1-γ)*H)=C := div_mul_cancel₀ C hd.ne'
  have hθbound : (∫⁻ h in Ioo (0:ℝ) H, parallelSliceCost F ξ θ h) ≤
      ENNReal.ofReal ((C/((1-γ)*H))*((1-γ)*H)) := by rwa [heq]
  obtain ⟨E,hEm,hEs,hEv,hEc⟩ := exists_many_heights_le (parallelSliceCost F ξ θ)
    hθmeas H (C/((1-γ)*H)) γ hH (div_pos hC hd) hγ hγ1.le hθbound
  let B : Set ℝ := range (fun i => normalProjection θ (ξ i))
  have hB : B.Finite := Set.finite_range _
  have hBzero : volume B=0 := hB.measure_zero volume
  refine ⟨θ,hθ,hdir,E\B,hEm.diff hB.measurableSet,
    sdiff_subset.trans hEs,?_,?_⟩
  · rwa [measure_sdiff_null hBzero]
  · intro h hh
    refine ⟨?_,hEc h hh.1⟩
    intro i hi
    exact hh.2 ⟨i,hi⟩

end EHP

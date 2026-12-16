module

public import EHP.CircleTransversality
public import EHP.AnalyticRealCharts

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Metric Filter Complex
open scoped Topology ENNReal

namespace EHP

theorem exists_regular_line_tangent_arc (p : ℂ[X]) (z : ℂ)
    (hz : (p.eval z).im = 0) (hd : p.derivative.eval z ≠ 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right, p.derivative.eval (A.map t) * deriv A.map t = 1 := by
  obtain ⟨A, U, hU, hzU, hcover, _, hidentity⟩ :=
    exists_regular_analytic_real_arc_in p.eval z
      (AnalyticOnNhd.eval_polynomial p z (mem_univ _))
      (by simpa only [p.hasDerivAt z |>.deriv] using hd) hz univ isOpen_univ (mem_univ z)
  refine ⟨A, U, hU, hzU, hcover, ?_⟩
  intro t ht
  have htcc : t ∈ Icc A.left A.right := ⟨ht.1.le, ht.2.le⟩
  have H := ((p.hasDerivAt _).comp (t : ℂ)
    (A.analytic (t : ℂ) ⟨t, htcc, rfl⟩).hasStrictDerivAt.hasDerivAt).comp_ofReal
  have heq : (fun s : ℝ => p.eval (A.map (s : ℂ))) =ᶠ[𝓝 t] (fun s : ℝ => (s : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hidentity s ⟨hs.1.le, hs.2.le⟩
  exact (H.congr_of_eventuallyEq heq.symm).unique Complex.ofRealCLM.hasDerivAt

theorem line_tangent_offsets_null (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    volume (normalProjection θ '' {z | (p.eval z).im = 0 ∧
      (p.derivative.eval z * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := {z : ℂ | (p.eval z).im = 0} \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hnullC : volume (normalProjection θ '' C) = 0 :=
    (hC.image _).countable.measure_zero volume
  rcases G.eq_empty_or_nonempty with he | hne
  · apply measure_mono_null (t := normalProjection θ '' C) ?_ hnullC
    rintro h ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    by_contra hnot
    have H : z ∈ G := ⟨hz.1, hnot⟩
    simp only [he, mem_empty_iff_false] at H
  let : Nonempty G := hne.to_subtype
  have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
      {w | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right, p.derivative.eval (A.map t) * deriv A.map t = 1 := by
    apply exists_regular_line_tangent_arc p z.1 z.2.1
    intro hz
    exact z.2.2 ⟨z.1, hz, rfl⟩
  choose A U hU hzU hcover htan using hloc
  have hGcover : G ⊆ ⋃ z : G, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
    U hU hGcover
  let S : ℕ → Set ℝ := fun j => normalProjection θ ''
    {z | z ∈ (A (v j)).trace ∧ (p.derivative.eval z * exp ((θ : ℂ) * I)).im = 0}
  have hSj (j : ℕ) : volume (S j) = 0 :=
    (A (v j)).projection_tangent_values_null θ p.derivative.eval (htan (v j))
  apply measure_mono_null (t := normalProjection θ '' C ∪ ⋃ j, S j) ?_
    (measure_union_null hnullC (measure_iUnion_null hSj))
  rintro h ⟨z, hz, rfl⟩
  by_cases hzC : z ∈ C
  · exact Or.inl ⟨z, hzC, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hv (show z ∈ G from ⟨hz.1, hzC⟩))
  exact Or.inr (mem_iUnion.mpr ⟨j, ⟨z, ⟨hcover (v j) ⟨hj, hz.1⟩, hz.2⟩, rfl⟩⟩)

theorem realSlice_derivative_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).derivative.eval x =
      (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).im := by
  rw [realSlice, derivative_imaginaryPart, imaginaryPart_eval]
  simp only [derivative_comp, derivative_add, derivative_mul, derivative_C,
    derivative_X, zero_mul, mul_one, add_zero, eval_mul, eval_comp, eval_add, eval_C, eval_X,
    zero_add]
  rw [show u * (x : ℂ) + u * (h : ℂ) * I = u * ((x : ℂ) + (h : ℂ) * I) by ring]
  rw [mul_comm]

theorem ae_realSlice_simple_real_roots (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (realSlice p (exp ((θ : ℂ) * I)) h).eval x = 0 →
      (realSlice p (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (line_tangent_offsets_null p hn θ)] with h hh
  intro x hx hd
  rw [realSlice_eval] at hx
  rw [realSlice_derivative_eval] at hd
  exact hh ⟨exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I), ⟨hx, hd⟩,
    normalProjection_rotated_line θ h x⟩

end EHP

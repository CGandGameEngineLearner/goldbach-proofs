module

public import EHP.QuarticCriticalSum
public import EHP.QuarticCriticalParameters
public import EHP.ThreeValueInvariants
public import EHP.RegularFibers

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set

namespace EHP

/-- An elementary quartic coefficient bound obtained from the critical
values. It includes repeated critical points and coincident values. -/
theorem quartic_quadratic_coefficient_diameter (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    ‖p.coeff 2‖ ^ 2 ≤ 12 * (Metric.diam (criticalValues p) / 2) := by
  obtain ⟨s, t, hroots, hA, hB⟩ := centered_quartic_critical_parameters p hp hd hc
  have hne : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hmem (ζ : ℂ) (hζ : ζ ∈ ({s, t, -s - t} : Multiset ℂ)) :
      p.eval ζ ∈ criticalValues p := by
    refine ⟨ζ, ?_, rfl⟩
    change p.derivative.eval ζ = 0
    exact (mem_roots hne).mp (by simpa only [hroots] using hζ)
  have hs : p.eval s ∈ criticalValues p := hmem s (by simp)
  have ht : p.eval t ∈ criticalValues p := hmem t (by simp)
  have hu : p.eval (-s - t) ∈ criticalValues p := hmem (-s - t) (by simp)
  let δ := Metric.diam (criticalValues p) / 2
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hbound (v w : ℂ) (hv : v ∈ criticalValues p) (hw : w ∈ criticalValues p) :
      ‖v - w‖ ≤ 2 * δ := by
    have H := Metric.dist_le_diam_of_mem
      (criticalValues_finite p (by omega)).isBounded hv hw
    rw [dist_eq_norm] at H
    dsimp only [δ]
    linarith
  obtain ⟨hx, hy⟩ := three_value_invariant_bounds (p.eval s) (p.eval t) (p.eval (-s - t)) δ hδ
    (hbound _ _ hs ht) (hbound _ _ hs hu) (hbound _ _ ht hu)
  apply quartic_coefficient_bound_of_invariants (p.coeff 2) _ _ δ hδ hx hy
  have Hsum := quartic_sum_critical_values p hp hd hc
  rw [hroots] at Hsum
  simp at Hsum
  have hm : (p.eval s + p.eval t + p.eval (-s - t)) / 3 =
      p.coeff 0 - (p.coeff 2) ^ 2 / 6 := by linear_combination Hsum / 3
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have heval (z : ℂ) : p.eval z = z ^ 4 + p.coeff 2 * z ^ 2 + p.coeff 1 * z + p.coeff 0 := by
    conv_lhs => rw [hpoly]
    simp
  have H := quartic_critical_invariant_identity s t (p.coeff 2) (p.coeff 1) (p.coeff 0) hA hB
  dsimp only at H
  rw [← heval s, ← heval t, ← heval (-s - t), ← hm] at H
  exact H

end EHP

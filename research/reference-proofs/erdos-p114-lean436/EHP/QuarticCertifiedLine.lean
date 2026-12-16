module

public import EHP.QuarticGlobalLine
public import EHP.Certificates.Generated.Quartic.Branch0
public import EHP.Certificates.Generated.Quartic.Branch1
public import EHP.Certificates.Generated.Quartic.Branch2

@[expose] public section

noncomputable section

open Polynomial

namespace EHP

/-- The full closed chart coverage, proved from the 140 kernel-checked
parameter interval certificates. The conjugate fourth chart is included
by the algebraic reduction in `quarticComparison_of_three_charts`. -/
theorem quartic_all_chart_comparisons (sheet : Fin 3) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    QuarticNormalizedComparison (quarticChartValue ⟨sheet.val, by omega⟩ t) := by
  fin_cases sheet
  · exact QuarticCertificates.Branch0.all_parameters t ht
  · exact QuarticCertificates.Branch1.all_parameters t ht
  · exact QuarticCertificates.Branch2.all_parameters t ht

/-- An unconditional geometric line-deficit bound for every monic quartic
with distinct collinear critical values. All parameter boundaries and
critical collisions allowed by these hypotheses are covered. This theorem
does not yet assert the quartic lemniscate comparison. -/
theorem quartic_line_comparison (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    (29 / 20 : ℝ) * Real.sqrt (Real.sqrt (Metric.diam (criticalValues p) / 2)) <
      affineLineDeficit p w₀ u :=
  quartic_line_comparison_of_charts quartic_all_chart_comparisons p hp hn hpair w₀ u hu hline

end EHP

module

public import EHP.Deformation.MovingEvaluation
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

open Metric Set Filter
open scoped Topology

namespace EHP

theorem parameter_chain_rule (f g : ℂ → ℂ → ℂ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) V)
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) V)
    (hft : ∀ t ∈ U, ∀ z ∈ V, HasDerivAt (fun u => f u z) (g t z) t)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ V, ‖f t z‖ ≤ Bf ∧ ‖g t z‖ ≤ Bg)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y U) (hyV : MapsTo y U V)
    (β : ℂ) (hβ : β ∈ U) :
    HasDerivAt (fun t => f t (y t)) (g β (y β) + deriv (f β) (y β) * deriv y β) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (hyV hβ))
  obtain ⟨s, hs, Bf, Bg, hB⟩ := hbound β hβ
  have hclose : ∀ᶠ t in 𝓝 β, y t ∈ ball (y β) (ρ / 2) :=
    (hy β hβ).continuousAt.tendsto.eventually (ball_mem_nhds _ (by positivity))
  have hdclose : ∀ᶠ t in 𝓝 β, deriv y t ∈ ball (deriv y β) 1 :=
    (hy.deriv β hβ).continuousAt.tendsto.eventually (ball_mem_nhds _ (by norm_num))
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem hs (inter_mem (hU.mem_nhds hβ) (inter_mem hclose hdclose)))
  have hsubU : ball β r ⊆ U := fun t ht => (hrsub ht).2.1
  apply moving_evaluation_hasDerivAt f g y (deriv y) (ball β r) isOpen_ball β
    (mem_ball_self hr) ρ hρ
    (fun t ht => (hf t (hsubU ht)).mono hρV)
    (fun t ht => (hg t (hsubU ht)).mono hρV)
    (fun t ht w hw => hft t (hsubU ht) w (hρV hw))
    (fun t ht => (hy t (hsubU ht)).differentiableAt.hasDerivAt)
    (fun t ht => by
      have H : y t ∈ ball (y β) (ρ / 2) := (hrsub ht).2.2.1
      exact (show ‖y t - y β‖ < ρ / 2 from by simpa only [mem_ball, dist_eq_norm] using H).le)
    (max Bf 0) (max Bg 0) (‖deriv y β‖ + 1)
    (le_max_right _ _) (le_max_right _ _) (by positivity)
    (fun t ht w hw => ((hB t (hrsub ht).1 w (hρV hw)).1).trans (le_max_left _ _))
    (fun t ht w hw => ((hB t (hrsub ht).1 w (hρV hw)).2).trans (le_max_left _ _))
  intro t ht
  have H : ‖deriv y t - deriv y β‖ < 1 := by
    have H : deriv y t ∈ ball (deriv y β) 1 := (hrsub ht).2.2.2
    simpa only [mem_ball, dist_eq_norm] using H
  exact (norm_le_norm_sub_add (deriv y t) (deriv y β)).trans (by linarith)

theorem parameter_composition_analytic (f g : ℂ → ℂ → ℂ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) V)
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) V)
    (hft : ∀ t ∈ U, ∀ z ∈ V, HasDerivAt (fun u => f u z) (g t z) t)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ V, ‖f t z‖ ≤ Bf ∧ ‖g t z‖ ≤ Bg)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y U) (hyV : MapsTo y U V) :
    AnalyticOnNhd ℂ (fun t => f t (y t)) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro β hβ
  exact (parameter_chain_rule f g U V hU hV hf hg hft hbound y hy hyV β hβ
    ).differentiableAt.differentiableWithinAt

end EHP

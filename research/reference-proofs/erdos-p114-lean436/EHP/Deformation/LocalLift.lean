module

public import EHP.Deformation.SourceFlow
public import EHP.Deformation.Evaluation
public import EHP.Deformation.Mobius

@[expose] public section

noncomputable section

open Polynomial Metric Filter
open scoped Topology

namespace EHP

theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]

theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm

/-- A genuine local lift of the Mobius flow, separately at every initial
source point. The statement deliberately distinguishes this from a flow
on a uniform neighborhood of the entire lemniscate. -/
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)

end EHP

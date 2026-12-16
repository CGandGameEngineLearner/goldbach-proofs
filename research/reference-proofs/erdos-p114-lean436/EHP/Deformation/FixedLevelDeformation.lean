module

public import EHP.Deformation.LocalTargetDeformation
public import EHP.Deformation.RationalFlowNeighborhood
public import EHP.Deformation.GeneralSourceBounds
public import EHP.Deformation.AutonomousGroupLaw
public import EHP.Deformation.CompositionJacobian

@[expose] public section

noncomputable section

open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- A polynomial target flow, compensated by its reduced rational source
flow, produces a holomorphic deformation of the original level curve.
The coefficient of the first Jacobian variation is identified explicitly.
All domain, injectivity, and mixed-derivative assertions are proved here. -/
theorem exists_fixed_level_deformation (n : ℕ) (hn : 2 ≤ n)
    (p G N D : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hG : G ≠ 0) (hN : N ≠ 0)
    (hD : ∀ z ∈ lemniscate p, D.eval z ≠ 0)
    (hidentity : ∀ z, D.eval z ≠ 0 →
      p.derivative.eval z * (N.eval z / D.eval z) = G.eval (p.eval z)) :
    ∃ R > (0 : ℝ), ∃ V : Set ℂ, ∃ F : ℂ → ℂ[X], ∃ Ψ : ℂ → ℂ → ℂ,
      IsOpen V ∧ lemniscate p ⊆ V ∧ F 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n ∧ IsCentered (F t)) ∧
      (∀ z ∈ V, Ψ 0 z = z) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Ψ t) V) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Ψ t) V) ∧
      (∀ z ∈ V, AnalyticOnNhd ℂ (fun t => deriv (Ψ t) z) (ball (0 : ℂ) R)) ∧
      (∀ z ∈ V, deriv (Ψ 0) z = 1) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, deriv (Ψ t) z ≠ 0) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, (F t).eval (Ψ t z) = p.eval z) ∧
      (∀ z ∈ V, deriv (fun t => deriv (Ψ t) z) 0 =
        deriv (fun w => (((G.comp p / p.derivative) * D - N).eval w) / D.eval w) z) ∧
      ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R) := by
  have hn0 : 0 < p.natDegree := by omega
  obtain ⟨U, hU, hKU, hDU, B, hB, hUb⟩ :=
    exists_bounded_rational_neighborhood D (lemniscate p) (isCompact_lemniscate p hn0) hD
  have hzB (z : ℂ) (hz : z ∈ U) : ‖z‖ ≤ B :=
    (norm_fst_le (z, (D.eval z)⁻¹)).trans (hUb z hz)
  obtain ⟨A₀, hA₀⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    p.continuous.continuousOn
  let A := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hpU (z : ℂ) (hz : z ∈ U) : ‖p.eval z‖ ≤ A :=
    (hA₀ z (by simpa only [mem_closedBall, dist_zero_right] using hzB z hz)).trans (le_max_left _ _)
  obtain ⟨r₁, hr₁, _, _, BΦ, F, Φ, g, hF0, hF, hdF, hΦ0, hΦ, hΦa,
    hΦi, hΦd, hcomp, _, hΦB, hg0, hg, _⟩ :=
    exists_general_target_deformation n hn p G hp hd hc hG U hU B A hB.le hA hzB hpU
  obtain ⟨r₂, hr₂, M, hM, χ, hχ0, hχ, hχa, hχi, hχd, hχD, hχclose⟩ :=
    exists_regular_rational_flow N D hN U hU hDU B hB.le hUb
  obtain ⟨V, L, ρ, hρ, hV, hKV, hL, hLU, hbuffer⟩ :=
    exists_buffered_neighborhood (lemniscate p) U (isCompact_lemniscate p hn0) hU hKU
  have hVU : V ⊆ U := by
    intro z hz
    exact hLU (hbuffer z hz (mem_closedBall_self (by positivity)))
  let W : ℂ → ℂ := fun z => N.eval z / D.eval z
  have hWa : AnalyticOnNhd ℂ W U := by
    intro z hz
    exact ((AnalyticOnNhd.eval_polynomial N) z (mem_univ _)).div
      ((AnalyticOnNhd.eval_polynomial D) z (mem_univ _)) (hDU z hz)
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (hWa.continuousOn.mono hLU)
  let R := min r₁ (min r₂ (ρ / (M + 1)))
  have hR : 0 < R := lt_min hr₁ (lt_min hr₂ (div_pos hρ (by linarith)))
  have hR1 : R ≤ r₁ := min_le_left _ _
  have hR2 : R ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hRM : R ≤ ρ / (M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hχnear (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ V) :
      dist (χ t z) z ≤ ρ := by
    have htM : ‖t‖ ≤ ρ / (M + 1) :=
      (show ‖t‖ < R from by simpa only [mem_ball, dist_zero_right] using ht).le.trans hRM
    have htρ := (le_div_iff₀ (show 0 < M + 1 by linarith)).mp htM
    rw [dist_eq_norm]
    exact (hχclose z (hVU hz) t (ball_subset_ball hR2 ht)).trans (by nlinarith [norm_nonneg t])
  have hχbuffer (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ V) :
      χ t z ∈ L ∧ closedBall (χ t z) ρ ⊆ U :=
    buffered_ball_subset U V L ρ hρ.le hLU hbuffer z (χ t z) hz (hχnear t ht z hz)
  have hχmap (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : MapsTo (χ t) V U :=
    fun z hz => hLU (hχbuffer t ht z hz).1
  let Q : ℂ → ℂ → ℂ := fun t => (G.comp (F t) / (F t).derivative).eval
  have hFR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) := hF t (ball_subset_ball hR1 ht)
  have hΦaR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) := hΦa t (ball_subset_ball hR1 ht)
  have hχaR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :=
    (hχa t (ball_subset_ball hR2 ht)).mono hVU
  have hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hdF j t (ball_subset_ball hR1 ht)).continuousAt
  have hb := general_source_velocity_bound n (by omega) G F Φ U R BΦ
    (fun t ht => ⟨(hFR t ht).1, (hFR t ht).2.1⟩) hcoeff
    (fun t ht z hz => hΦB z hz t (ball_subset_ball hR1 ht))
  have hJ (t z : ℂ) (ht : t ∈ ball (0 : ℂ) R) (hz : z ∈ V) :=
    compensatedSource_jacobian Φ χ Q W U V hU hV R ρ BΦ C hρ hΦaR
      (fun t _ => AnalyticOnNhd.eval_polynomial _) hWa
      (fun w hw u hu => hΦ w hw u (ball_subset_ball hR1 hu)) hb
      (fun w hw u hu => hχ w (hVU hw) u (ball_subset_ball hR2 hu)) hχaR hχmap
      (fun u hu w hw => (hχbuffer u hu w hw).2)
      (fun u hu w hw => hΦB w hw u (ball_subset_ball hR1 hu))
      (fun u hu w hw => hC _ (hχbuffer u hu w hw).1) t z ht hz
  let Ψ := compensatedSource Φ χ
  have hΨa (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : AnalyticOnNhd ℂ (Ψ t) V :=
    (hΦaR t ht).comp (hχaR (-t) (hneg t ht)) (hχmap (-t) (hneg t ht))
  have hpW (z : ℂ) (hz : z ∈ U) : p.eval z ∈ ball (0 : ℂ) (A + 1) := by
    simpa only [mem_ball, dist_zero_right] using (hpU z hz).trans_lt (lt_add_one A)
  have hproj (z : ℂ) (hz : z ∈ U) (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      p.eval (χ t z) = g t (p.eval z) := by
    apply rational_flow_polynomial_projection p G N D (fun u => χ u z)
      (fun u => g u (p.eval z)) R hR hidentity
      (fun u hu => hχD z hz u (ball_subset_ball hR2 hu))
      (fun u hu => hχ z hz u (ball_subset_ball hR2 hu))
      (fun u hu => hg (p.eval z) (hpW z hz) u (ball_subset_ball hR1 hu))
      (by rw [hχ0 z hz, hg0 _ (hpW z hz)]) t ht
  refine ⟨R, hR, V, F, Ψ, hV, hKV, hF0, hFR, ?_, hΨa, ?_, ?_, ?_, ?_, ?_, ?_, hcoeff⟩
  · intro z hz
    simp only [Ψ, compensatedSource, neg_zero, hχ0 z (hVU hz), hΦ0 z (hVU hz)]
  · intro t ht z hz w hw he
    apply hχi (-t) (ball_subset_ball hR2 (hneg t ht)) (hVU hz) (hVU hw)
    exact hΦi t (ball_subset_ball hR1 ht) (hχmap (-t) (hneg t ht) hz)
      (hχmap (-t) (hneg t ht) hw) he
  · intro z hz
    exact DifferentiableOn.analyticOnNhd
      (fun t ht => (hJ t z ht hz).differentiableAt.differentiableWithinAt) isOpen_ball
  · intro z hz
    exact compensatedSource_initial_jacobian Φ χ U V hU hV hVU hΦ0
      (fun w hw => hχ0 w (hVU hw)) z hz
  · intro t ht z hz
    have hnt := hneg t ht
    have H := ((hΦaR t ht (χ (-t) z) (hχmap (-t) hnt hz)).differentiableAt.hasDerivAt).comp z
      (hχaR (-t) hnt z hz).differentiableAt.hasDerivAt
    change deriv (Φ t ∘ χ (-t)) z ≠ 0
    rw [H.deriv]
    exact mul_ne_zero (hΦd t (ball_subset_ball hR1 ht) _ (hχmap (-t) hnt hz))
      (hχd (-t) (ball_subset_ball hR2 hnt) z (hVU hz))
  · intro t ht z hz
    have hnt := hneg t ht
    change (F t).eval (Φ t (χ (-t) z)) = p.eval z
    rw [hcomp t (ball_subset_ball hR1 ht) _ (hχmap (-t) hnt hz), hproj z (hVU hz) (-t) hnt]
    apply autonomous_flow_inverse G.eval g (ball (0 : ℂ) (A + 1))
      ((AnalyticOnNhd.eval_polynomial G).mono (subset_univ _)) R hg0
      (fun w hw u hu => hg w hw u (ball_subset_ball hR1 hu)) t (p.eval z) ht (hpW z (hVU hz))
    rw [← hproj z (hVU hz) (-t) hnt]
    exact hpW _ (hχmap (-t) hnt hz)
  · intro z hz
    rw [(hJ 0 z (mem_ball_self hR) hz).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hV.mem_nhds hz] with w hw
    rw [compensatedVelocity_initial Φ χ Q W U V hU hVU hΦ0
      (fun a ha => hχ0 a (hVU ha)) w hw]
    dsimp only [Q, W]
    rw [hF0, eval_sub, eval_mul]
    field_simp [hDU w (hVU hw)]

end EHP

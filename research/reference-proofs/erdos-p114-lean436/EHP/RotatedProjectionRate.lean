module

public import EHP.RotatedProjectionData
public import EHP.ProjectionConvergenceRate
public import EHP.SampledDirections

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem exists_rotated_projection_uniform_rate (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ a θ T : ℝ, R ≤ T →
      Real.sin ((p.natDegree:ℝ)*(θ-a))≠0 →
      (∀ u ∈ nthRootsFinset (2*p.natDegree) (1:ℂ), normalProjection (θ-a) u≠0) →
      (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
        polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h)<⊤ ∧
      |modelProjectionSlope p.natDegree (θ-a)*T-
        projectionLength (targetDiskLineSlice p ((p.natDegree:ℝ)*a) T) θ-
        (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
          polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h).toReal| ≤ C/T := by
  obtain ⟨f,R₀,hR₀,hinj,hall,_,hO,hO'⟩ := exists_centered_exterior_cover p hp hn hc
  obtain ⟨C,R₁,hC,hR₁,hb⟩ := exterior_uniform_position_derivative f hO hO'
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hnr : (0:ℝ)<p.natDegree := by exact_mod_cast hn
  refine ⟨2*(p.natDegree:ℝ)*C,R,by positivity,hR,?_⟩
  intro a θ T hRT hs hdir
  let v := Complex.exp ((a:ℂ)*Complex.I)
  let q := rotatedMonic p a
  let g := rotatedExteriorInverse f v
  have hv : ‖v‖=1 := Complex.norm_exp_ofReal_mul_I a
  have hv0 : v≠0 := Complex.exp_ne_zero _
  have hqdeg : q.natDegree=p.natDegree := rotatedMonic_natDegree p a
  have hqn : 0 < q.natDegree := by rwa [hqdeg]
  have hqm : q.Monic := rotatedMonic_monic p hp a
  have hqc : IsCentered q := rotatedMonic_centered p hc a
  have hT : 0 < T := hR.trans_le hRT
  have h0T : R₀ ≤ T := (le_max_left _ _).trans hRT
  have h1T : R₁ ≤ T := (le_max_right _ _).trans hRT
  have hfinj : InjOn f {w | T ≤ ‖w‖} := hinj.mono (fun w hw => h0T.trans hw)
  have hginj : InjOn g {w | T ≤ ‖w‖} := rotatedExteriorInverse_injective f v hv T hfinj
  have hgan (w : ℂ) (hw : T ≤ ‖w‖) : AnalyticAt ℂ g w := by
    apply rotatedExteriorInverse_analytic
    apply (hall _ ?_).1
    rw [norm_mul,hv,one_mul]
    exact h0T.trans hw
  have hgp (w : ℂ) (hw : T ≤ ‖w‖) : q.eval (g w)=w^q.natDegree := by
    rw [hqdeg]
    apply rotatedExteriorInverse_power p f v w hv0
    apply (hall _ ?_).2
    rw [norm_mul,hv,one_mul]
    exact h0T.trans hw
  have hgb (w : ℂ) (hw : T ≤ ‖w‖) : ‖deriv g w-1‖≤C/‖w‖^2 := by
    apply rotatedExteriorInverse_derivative_bound f C T
      (fun w hw => (hall w (h0T.trans hw)).1)
      (fun w hw => (hb w (h1T.trans hw)).2) v hv w hw
  obtain ⟨D,hD⟩ := exists_centered_projection_deficit_limits q hqm hqn hqc
  have hcount : ∀ h : ℝ, curveIntersectionCount {z : ℂ | (q.eval z).im=0} (θ-a) h≤q.natDegree :=
    fun h => polynomial_intersection_bound_of_sin q hqm (θ-a) (by simpa [hqdeg] using hs) h
  have hspec := centered_projection_deficit_spec_of_direction q hqm hqn hqc (θ-a)
    hcount (by simpa only [hqdeg] using hdir) (D (θ-a)) (hD (θ-a))
  have he : (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h).toReal=D (θ-a) := by
    have hh := hspec.2
    dsimp only [q] at hh
    simp only [rotatedMonic_natDegree,rotatedMonic_intersection_count] at hh
    rw [← hh,ENNReal.toReal_ofReal hspec.1]
  have hr := projection_renormalized_limit_rate q hqn g C T (θ-a) (D (θ-a))
    hC.le hT hginj hgan hgp hgb (hD (θ-a))
  dsimp only [q] at hr
  refine ⟨?_,?_⟩
  · have hh := hspec.2
    dsimp only [q] at hh
    simp only [rotatedMonic_natDegree,rotatedMonic_intersection_count] at hh
    rw [← hh]
    exact ENNReal.ofReal_lt_top
  · simpa only [he,rotatedMonic_natDegree,rotatedMonic_truncated_projection] using! hr

end EHP

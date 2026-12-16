module

public import EHP.UniformExteriorRays
public import EHP.ProjectionDomination

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem projection_renormalized_limit_rate (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (C T θ D : ℝ) (hC : 0 ≤ C) (hT : 0 < T)
    (hinj : InjOn f {w | T ≤ ‖w‖})
    (han : ∀ w : ℂ, T ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w : ℂ, T ≤ ‖w‖ → p.eval (f w)=w^p.natDegree)
    (hb : ∀ w : ℂ, T ≤ ‖w‖ → ‖deriv f w-1‖ ≤ C/‖w‖^2)
    (hD : Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ*R-
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 D)) :
    |modelProjectionSlope p.natDegree θ*T-projectionLength (inverseLineTruncation p T) θ-D| ≤
      2*(p.natDegree:ℝ)*C/T := by
  classical
  let U := nthRootsFinset (2*p.natDegree) (1:ℂ)
  have hn2 : 0 < 2*p.natDegree := by omega
  have hcard : U.card=2*p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2*p.natDegree) hn2.ne').card_nthRootsFinset
  have hu (u : ℂ) (hum : u ∈ U) : ‖u‖=1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hum) hn2.ne'
  have htail (u : ℂ) (hum : u ∈ U) :=
    uniform_ray_derivative_tail f C T hC hb u (hu u hum) T hT le_rfl
  have hgi (u : ℂ) (hum : u ∈ U) :
      IntegrableOn (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) (Ici T) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (htail u hum).1
  have hei (u : ℂ) (hum : u ∈ U) : IntegrableOn
      (fun r : ℝ => |normalProjection θ (u*deriv f (u*(r:ℂ)))|-|normalProjection θ u|)
      (Ici T) := by
    have hm : Measurable (fun r : ℝ =>
        |normalProjection θ (u*deriv f (u*(r:ℂ)))|-|normalProjection θ u|) := by
      unfold normalProjection
      fun_prop
    apply (hgi u hum).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun r => by
      simpa only [Real.norm_eq_abs] using
        (projected_speed_error_bound θ u (deriv f (u*(r:ℂ))) (hu u hum)))
  have hbound (b : ℝ) (hTb : T ≤ b) :
      |(modelProjectionSlope p.natDegree θ*T-projectionLength (inverseLineTruncation p T) θ)-
        (modelProjectionSlope p.natDegree θ*b-projectionLength (inverseLineTruncation p b) θ)| ≤
        2*(p.natDegree:ℝ)*C/T := by
    have he := inverse_line_projection_renormalized_identity p hn f T b θ hT hTb hinj han hpower
    rw [he,sub_sub_cancel]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _u ∈ U, C/T := by
        apply Finset.sum_le_sum
        intro u hum
        have h := interval_integral_bound_by_tail T b hTb (hei u hum) (hgi u hum)
          (fun r _ => projected_speed_error_bound θ u (deriv f (u*(r:ℂ))) (hu u hum))
        rw [integral_Ici_eq_integral_Ioi] at h
        exact h.trans (htail u hum).2
      _ = _ := by simp only [Finset.sum_const,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]; ring
  apply le_of_tendsto ((tendsto_const_nhds.sub hD).abs)
  filter_upwards [eventually_ge_atTop T] with b hbT
  exact hbound b hbT

end EHP

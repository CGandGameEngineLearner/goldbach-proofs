-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Maass.Further.Relation
open Filter Topology Complex

variable {ι : Type*} {T : Finset ι} {f g : ℂ → ℂ} {s : ℂ} {m n : ℤ}

structure HasOrder (f : ℂ → ℂ) (s : ℂ) (n : ℤ) : Prop where
  meromorphic : MeromorphicAt f s
  eq : meromorphicOrderAt f s = n

namespace HasOrder

theorem zero (h : AnalyticAt ℂ f s) (z : f s ≠ 0) : HasOrder f s 0 :=
  ⟨h.meromorphicAt, by rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_zero.2 z]; rfl⟩

theorem one (h : AnalyticAt ℂ f s) (z : f s = 0) (d : deriv f s ≠ 0) : HasOrder f s 1 :=
  ⟨h.meromorphicAt, by rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero z d]; rfl⟩

theorem mul (h : HasOrder f s m) (k : HasOrder g s n) : HasOrder (fun z => f z * g z) s (m + n) :=
  ⟨h.1.mul k.1, (meromorphicOrderAt_mul h.1 k.1).trans (by rw [h.eq, k.eq]; rfl)⟩

theorem inv (h : HasOrder f s m) : HasOrder (fun z => (f z)⁻¹) s (-m) :=
  ⟨h.1.inv, (meromorphicOrderAt_inv (f := f)).trans (by rw [h.eq]; rfl)⟩

theorem prod {F : ι → ℂ → ℂ} {n : ι → ℤ} (h : ∀ i ∈ T, HasOrder (F i) s (n i)) :
    HasOrder (fun z => ∏ i ∈ T, F i z) s (∑ i ∈ T, n i) := by
  refine ⟨.fun_prod fun i m => (h i m).1, ?_⟩
  rw [meromorphicOrderAt_fun_prod fun i m => (h i m).1, WithTop.coe_sum]
  exact Finset.sum_congr rfl fun i m => (h i m).eq

theorem residue (h : HasOrder f s n) : Tendsto (fun z => (z - s) * logDeriv f z) (𝓝[≠] s) (𝓝 n) := by
  obtain ⟨g, a, z, e⟩ := (meromorphicOrderAt_eq_int_iff h.1).1 h.eq
  have c : ContinuousAt (fun w => n + (w - s) * logDeriv g w) s :=
    continuousAt_const.add (.mul (by fun_prop) (a.deriv.continuousAt.div a.continuousAt z))
  have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
  simp only [sub_self, zero_mul, add_zero] at t
  refine t.congr' ?_
  filter_upwards [logDeriv_congr_nhdsNE e, self_mem_nhdsWithin, nhdsWithin_le_nhds a.eventually_analyticAt,
    nhdsWithin_le_nhds (a.continuousAt.eventually_ne z)] with w e (ne : w ≠ s) (b : AnalyticAt ℂ g w) (y : g w ≠ 0)
  have ne := sub_ne_zero.2 ne
  have d : DifferentiableAt ℂ (fun z => z - s) w := by fun_prop
  simp only [smul_eq_mul] at e
  rw [e, logDeriv_fun_mul (f := fun z => (z - s) ^ n) w (zpow_ne_zero _ ne) y (d.zpow (.inl ne)) b.differentiableAt,
    logDeriv_fun_zpow d, logDeriv_apply (fun z => z - s), deriv_sub_const, deriv_id'']
  field_simp

end HasOrder

theorem order_eq_top (h : Meromorphic f) {x : ℂ} (e : meromorphicOrderAt f x = ⊤) (s : ℂ) : meromorphicOrderAt f s = ⊤ :=
  MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (U := .univ) (fun z _ => h z) isPreconnected_univ trivial trivial e

end Maass.Further.Relation

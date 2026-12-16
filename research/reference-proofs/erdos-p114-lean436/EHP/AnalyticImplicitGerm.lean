module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

open Complex Filter Metric Set
open scoped Topology ContDiff

namespace EHP

theorem analytic_scalar_implicit_function
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : E × ℂ → ℂ) (u : E × ℂ) (d : ℂ)
    (hf : AnalyticAt ℂ f u)
    (hd : HasDerivAt (fun y => f (u.1, y)) d u.2) (hd0 : d ≠ 0) :
    ∃ ψ : E → ℂ, AnalyticAt ℂ ψ u.1 ∧ ψ u.1 = u.2 ∧
      (∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u) ∧
      (∀ᶠ v in 𝓝 u, f v = f u ↔ ψ v.1 = v.2) := by
  have hpair : HasFDerivAt (fun y : ℂ => (u.1, y))
      (ContinuousLinearMap.inr ℂ E ℂ) u.2 := by
    convert! (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2) using 1
  have he : fderiv ℂ f u ∘L ContinuousLinearMap.inr ℂ E ℂ =
      d • (ContinuousLinearMap.id ℂ ℂ) := by
    have hc := hf.differentiableAt.hasFDerivAt.comp u.2 hpair
    convert! hc.unique hd.hasFDerivAt using 1
    ext
    simp [mul_comm]
  have hi : (fderiv ℂ f u ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [he]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • (ContinuousLinearMap.id ℂ ℂ)) <;>
      ext <;> simp [smul_smul, hd0]
  have hc : ContDiffAt ℂ ω f u := hf.contDiffAt
  let ψ := hc.implicitFunction (by simp) hi
  exact ⟨ψ, (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    hc.implicitFunction_apply_self (by simp) hi,
    hc.eventually_apply_implicitFunction (by simp) hi,
    hc.eventually_apply_eq_iff_implicitFunction (by simp) hi⟩

/-- A pointwise normalized family of implicit germs agrees with a
jointly analytic germ. No continuity in the parameter is assumed. -/
theorem normalized_implicit_family_germ
    (f : (ℂ × ℂ) × ℂ → ℂ) (b c v d : ℂ) (g : ℂ → ℂ → ℂ)
    (hf : AnalyticAt ℂ f ((b, 0), c))
    (hf0 : f ((b, 0), c) = v)
    (hd : HasDerivAt (fun y => f ((b, 0), y)) d c) (hd0 : d ≠ 0)
    (hg : ∀ᶠ β in 𝓝 b, ContinuousAt (g β) 0 ∧ g β 0 = c ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f ((β, t), g β t) = v) :
    ∃ ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] g β := by
  obtain ⟨ψ, hψ, hψ0, _, huniq⟩ :=
    analytic_scalar_implicit_function f ((b, 0), c) d hf hd hd0
  obtain ⟨V, hVU, hVo, huV⟩ := _root_.mem_nhds_iff.mp huniq
  have hbV : ∀ᶠ β in 𝓝 b, ((β, (0 : ℂ)), c) ∈ V :=
    (show ContinuousAt (fun β : ℂ => ((β, (0 : ℂ)), c)) b by fun_prop)
      (hVo.mem_nhds huV)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hg, hbV] with β hβ hβV
  have htV : ∀ᶠ t in 𝓝 (0 : ℂ), ((β, t), g β t) ∈ V := by
    have hc : ContinuousAt (fun t : ℂ => ((β, t), g β t)) 0 :=
      (continuousAt_const.prodMk continuousAt_id).prodMk hβ.1
    apply hc
    simpa only [hβ.2.1] using hVo.mem_nhds hβV
  filter_upwards [htV, hβ.2.2] with t ht he
  exact (hVU ht).mp (he.trans hf0.symm)

end EHP

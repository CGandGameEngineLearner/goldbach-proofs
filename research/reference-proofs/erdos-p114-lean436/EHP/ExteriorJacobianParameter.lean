module

public import EHP.ExteriorParameterGerm

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators ContDiff

namespace EHP

def jointExteriorJacobian (ψ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ψ z - z.2 * fiberDerivative ψ z

theorem jointExteriorJacobian_analyticAt (ψ : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hψ : AnalyticAt ℂ ψ z) : AnalyticAt ℂ (jointExteriorJacobian ψ) z := by
  exact hψ.sub (((contDiffAt_snd : ContDiffAt ℂ ω Prod.snd z).analyticAt).mul
    (fiberDerivative_analyticAt ψ z hψ))

theorem jointExteriorJacobian_germ
    (ψ : ℂ × ℂ → ℂ) (g : ℂ → ℂ) (b : ℂ)
    (hψ : AnalyticAt ℂ ψ (b, 0))
    (he : (fun t => ψ (b, t)) =ᶠ[𝓝 (0 : ℂ)] g) :
    (fun t => jointExteriorJacobian ψ (b, t)) =ᶠ[𝓝 (0 : ℂ)] exteriorJacobian g := by
  have ha : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ ψ (b, t) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto hψ.eventually_analyticAt
  filter_upwards [he, he.deriv, ha] with t ht hd hta
  simp only [jointExteriorJacobian, exteriorJacobian, ht,
    fiberDerivative_eq_deriv ψ b t hta, hd]

/-- The branch normalized to one of the square root of the exterior
Jacobian also varies analytically as a germ in both variables. -/
theorem exterior_jacobian_square_root_parameter_germ
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hg : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ᶠ β in 𝓝 b, H β 0 = 1 ∧ ContinuousAt (H β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), H β t ^ 2 = exteriorJacobian (g β) t) :
    ∃ Ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ Ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => Ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] H β := by
  obtain ⟨ψ, hψ, he⟩ := exterior_multiplier_parameter_germ n hn F g b hF hg
  let f : (ℂ × ℂ) × ℂ → ℂ := fun u => u.2 ^ 2 - jointExteriorJacobian ψ u.1
  have hψ0 : ψ (b, 0) = 1 :=
    (he.self_of_nhds.self_of_nhds).trans hg.self_of_nhds.2.2.1
  have hJ0 : jointExteriorJacobian ψ (b, 0) = 1 := by
    simp only [jointExteriorJacobian, zero_mul, sub_zero, hψ0]
  have hf : AnalyticAt ℂ f ((b, 0), 1) := by
    have hs := (contDiffAt_snd : ContDiffAt ℂ ω Prod.snd (((b,0),1) : (ℂ × ℂ) × ℂ)).analyticAt
    have ht := (contDiffAt_fst : ContDiffAt ℂ ω Prod.fst (((b,0),1) : (ℂ × ℂ) × ℂ)).analyticAt
    exact (hs.pow 2).sub ((jointExteriorJacobian_analyticAt ψ _ hψ).comp
      (f := fun u : (ℂ × ℂ) × ℂ => u.1) (x := ((b,0),1)) ht)
  have hd : HasDerivAt (fun y => f ((b,0),y)) 2 1 := by
    convert! ((hasDerivAt_id (1 : ℂ)).pow 2).sub_const
      (jointExteriorJacobian ψ (b,0)) using 1; norm_num
  apply normalized_implicit_family_germ f b 1 0 2 H hf
    (by simp only [f, hJ0, one_pow, sub_self]) hd (by norm_num)
  have ha : ∀ᶠ β in 𝓝 b, AnalyticAt ℂ ψ (β,0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto hψ.eventually_analyticAt
  filter_upwards [he, ha, hH] with β hβ hβa hβH
  refine ⟨hβH.2.1, hβH.1, ?_⟩
  filter_upwards [hβH.2.2, jointExteriorJacobian_germ ψ (g β) β hβa hβ] with t ht hJ
  change H β t ^ 2 - jointExteriorJacobian ψ (β,t) = 0
  rw [ht, hJ, sub_self]

theorem exterior_jacobian_coefficient_analyticAt
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hg : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ᶠ β in 𝓝 b, H β 0 = 1 ∧ ContinuousAt (H β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), H β t ^ 2 = exteriorJacobian (g β) t) (j : ℕ) :
    AnalyticAt ℂ (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) b := by
  obtain ⟨Ψ, hΨ, he⟩ := exterior_jacobian_square_root_parameter_germ n hn F g H b hF hg hH
  have hcoef : AnalyticAt ℂ (fun β =>
      iteratedDeriv j (fun t => Ψ (β,t)) 0 / (j.factorial : ℂ)) b :=
    (analyticAt_fiber_iteratedDeriv Ψ b 0 hΨ j).div_const
  apply hcoef.congr
  filter_upwards [he] with β hβ
  rw [hβ.iteratedDeriv_eq j]

end EHP

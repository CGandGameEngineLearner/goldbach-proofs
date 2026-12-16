module

public import EHP.AnalyticImplicitGerm
public import EHP.AnalyticFiberCoefficients
public import EHP.ExteriorJacobian

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators ContDiff

namespace EHP

def homogenizedFamily (n : ℕ) (F : ℂ → ℂ[X]) (u : (ℂ × ℂ) × ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (F u.1.1).coeff j * u.1.2 ^ (n - j) * u.2 ^ j

theorem homogenizedFamily_eq (n : ℕ) (F : ℂ → ℂ[X]) (β t y : ℂ)
    (hn : (F β).natDegree = n) :
    homogenizedFamily n F ((β, t), y) =
      bivariateEval (homogenizedPolynomial (F β)) t y := by
  rw [homogenizedPolynomial_eval, eval_eq_sum_range]
  simp only [natDegree_scaleRoots, coeff_scaleRoots, hn, homogenizedFamily]

theorem homogenizedFamily_analyticAt (n : ℕ) (F : ℂ → ℂ[X]) (β t y : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun b => (F b).coeff j) β) :
    AnalyticAt ℂ (homogenizedFamily n F) ((β, t), y) := by
  unfold homogenizedFamily
  apply Finset.analyticAt_fun_sum
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hβ : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.1.1) ((β, t), y) := by
    exact (show ContDiffAt ℂ ω (fun u : (ℂ × ℂ) × ℂ => u.1.1) ((β,t),y)
      from contDiffAt_fst.fst).analyticAt
  have ht : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.1.2) ((β, t), y) := by
    exact (show ContDiffAt ℂ ω (fun u : (ℂ × ℂ) × ℂ => u.1.2) ((β,t),y)
      from contDiffAt_fst.snd).analyticAt
  have hy : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.2) ((β, t), y) := by
    exact (contDiffAt_snd : ContDiffAt ℂ ω Prod.snd ((β,t),y)).analyticAt
  exact ((hF j hjn).comp (f := fun u : (ℂ × ℂ) × ℂ => u.1.1) hβ).mul
    (ht.pow (n-j)) |>.mul (hy.pow j)

/-- Normalization at infinity removes the ambiguity in choosing local
inverse branches, even when critical points or values collide. -/
theorem exterior_multiplier_parameter_germ
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hdata : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1) :
    ∃ ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] g β := by
  have hb := hdata.self_of_nhds
  have he (y : ℂ) : homogenizedFamily n F ((b, 0), y) = y ^ n := by
    rw [homogenizedFamily_eq n F b 0 y hb.2.1,
      homogenizedPolynomial_eval_zero _ hb.1, hb.2.1]
  apply normalized_implicit_family_germ (homogenizedFamily n F) b 1 1 (n : ℂ) g
  · exact homogenizedFamily_analyticAt n F b 0 1 hF
  · rw [he, one_pow]
  · convert! (hasDerivAt_id (1 : ℂ)).pow n using 1 <;>
      simp only [he, id_eq, mul_one, one_pow]; rfl
  · exact Nat.cast_ne_zero.mpr hn.ne'
  · filter_upwards [hdata] with β hβ
    refine ⟨hβ.2.2.2.1.continuousAt, hβ.2.2.1, ?_⟩
    filter_upwards [hβ.2.2.2.2] with t ht
    rwa [homogenizedFamily_eq n F β t (g β t) hβ.2.1]

theorem exterior_multiplier_coefficient_analyticAt
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hdata : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1) (j : ℕ) :
    AnalyticAt ℂ (fun β => iteratedDeriv j (g β) 0 / (j.factorial : ℂ)) b := by
  obtain ⟨ψ, hψ, he⟩ := exterior_multiplier_parameter_germ n hn F g b hF hdata
  have hcoef : AnalyticAt ℂ (fun β =>
      iteratedDeriv j (fun t => ψ (β,t)) 0 / (j.factorial : ℂ)) b :=
    (analyticAt_fiber_iteratedDeriv ψ b 0 hψ j).div_const
  apply hcoef.congr
  filter_upwards [he] with β hβ
  rw [hβ.iteratedDeriv_eq j]

end EHP

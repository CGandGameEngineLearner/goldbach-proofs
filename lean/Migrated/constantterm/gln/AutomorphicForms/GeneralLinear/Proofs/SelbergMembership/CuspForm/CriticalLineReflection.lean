-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.SelbergClass.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.SelbergMembership (ig)

theorem entire_mul_right_cancel {f g D : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hD : Differentiable ℂ D) (h0 : D ≠ 0) (h : ∀ s, f s * D s = g s * D s) (s : ℂ) : f s = g s := by
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (f := fun s => f s - g s) (g := D) (fun z _ => (hf.sub hg).analyticAt z) (fun z _ => hD.analyticAt z)
    (fun z _ => by linear_combination h z) isPreconnected_univ with h1 | h1
  · exact sub_eq_zero.1 (h1 s trivial)
  · exact absurd (funext fun z => h1 z trivial) h0

def st (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (1 - conj s))

theorem st_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (st f) := fun z => by
  have h1 : Differentiable ℂ fun s => f (1 - s) := hf.comp (by fun_prop)
  have h2 := DifferentiableAt.conj_conj (h1 (conj z))
  rw [Complex.conj_conj] at h2
  exact h2

theorem invGammaProd_differentiable (μ : Multiset ℂ) : Differentiable ℂ (ig μ) := by
  unfold ig
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons x μ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (Complex.differentiable_Gammaℝ_inv.comp (by fun_prop : Differentiable ℂ fun s => s + x)).mul ih

theorem invGammaProd_ne_zero_of_re_pos (μ : Multiset ℂ) (h : ∀ x ∈ μ, 0 ≤ x.re) (s : ℂ) (hs : 0 < s.re) : ig μ s ≠ 0 := by
  refine Multiset.prod_ne_zero fun hm => ?_
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hm
  exact inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by have := h x hx; simp; linarith)) e

theorem st_ne {f : ℂ → ℂ} (h : ∀ s : ℂ, 0 < s.re → f s ≠ 0) (s : ℂ) (hs : s.re < 1) : st f s ≠ 0 := by
  simpa [st] using h (1 - conj s) (by simpa using hs)

end GeneralLinearForms.Proofs₂.SelbergMembership_one

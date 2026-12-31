import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Induction
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
-- SPDX-License-Identifier: Apache-2.0

/-! Remove the archimedean, pole and exceptional factors from a completed
L-function. On the half-plane of convergence, nonvanishing of the completed
function implies nonvanishing of the whole divisor and the Euler product.
-/
noncomputable section
namespace HWContinuation
open Filter GaussianFoundations GaussianFoundations.Zeros
open LanglandsGroupTheory FiniteCoverTheory
open Complex (Gammaℝ I)

theorem meromorphic_multiset {ι : Type} (t : Multiset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, Meromorphic (f i)) :
    Meromorphic (fun s => (t.map (fun i => f i s)).prod) := by
  induction t using Multiset.induction_on with
  | empty => exact fun _ => analyticAt_const.meromorphicAt
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact fun s => (h x s).fun_mul (ih s)

theorem prime_term (p : Nat.Primes) (z : ℂ) :
    Differentiable ℂ (fun s : ℂ => 1 - z * (p : ℂ) ^ (-s)) :=
  (differentiable_const _).sub ((differentiable_id.neg.const_cpow
    (.inl (Nat.cast_ne_zero.2 p.2.ne_zero))).const_mul _)

theorem gamma_term (m : ℂ) : Meromorphic (fun s => Gammaℝ (s + m)) := by
  have a : Differentiable ℂ (fun s => (Gammaℝ (s + m))⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const m))
  exact fun s => by simpa only [inv_inv] using (a.analyticAt s).meromorphicAt.fun_inv

variable {α : Nat.Primes → Multiset ℂ} {μ : Multiset ℂ}

/-- The product multiplying the ordinary Euler product in the completion. -/
def denominator (c : Completion α μ) (s : ℂ) : ℂ :=
  (c.poles.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod *
    (c.Q : ℂ) ^ s * (μ.map fun m => Gammaℝ (s + m)).prod *
    (c.extra.map fun e => (1 - e.2.1 * (e.1 : ℂ) ^ (-s)) ^ e.2.2).prod

theorem denominator_meromorphic (c : Completion α μ) : Meromorphic (denominator c) := by
  have hp := meromorphic_multiset c.poles
    (fun τ s => (s - τ * I) * (s - τ * I - 1)) (fun _ _ => by fun_prop)
  have hq : Differentiable ℂ (fun s : ℂ => (c.Q : ℂ) ^ s) :=
    differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 c.Q_pos.ne'))
  have hm := meromorphic_multiset μ (fun m s => Gammaℝ (s + m)) gamma_term
  have he := meromorphic_multiset c.extra
    (fun e s => (1 - e.2.1 * (e.1 : ℂ) ^ (-s)) ^ e.2.2) fun e s =>
      ((prime_term e.1 e.2.1).analyticAt s).meromorphicAt.fun_zpow _
  exact fun s => (((hp s).fun_mul (hq.analyticAt s).meromorphicAt).fun_mul (hm s)).fun_mul (he s)

theorem completed (c : Completion α μ) :
    Continues (fun p => Completion.factor (α p) p) := by
  have m : Meromorphic c.Ξ := fun s => (c.entire.analyticAt s).meromorphicAt
  have ne (s : ℂ) (h : 1 < s.re) : c.Ξ s ≠ 0 := fun e => by linarith [c.riemann s e]
  refine ⟨_, c.Ξ / denominator c, ?_, ?_, m.div (denominator_meromorphic c),
    ?_, .of_forall fun _ => rfl⟩
  · intro p
    exact meromorphic_multiset (α p) (fun z s => (1 - z * (p : ℂ) ^ (-s))⁻¹)
      fun z s => ((prime_term p z).analyticAt s).meromorphicAt.fun_inv
  · intro p s hs hz
    obtain ⟨P, hp, e⟩ := c.hasProd s hs
    have hP : P = 0 := hp.unique (hasProd_zero_of_exists_eq_zero ⟨p, hz⟩)
    exact ne s hs (by rw [e, hP, mul_zero])
  intro s hs
  obtain ⟨P, hp, e⟩ := c.hasProd s hs
  change c.Ξ s = denominator c s * P at e
  have d := left_ne_zero_of_mul (e ▸ ne s hs : denominator c s * P ≠ 0)
  rw [Pi.div_apply, e, mul_div_cancel_left₀ _ d]
  exact hp

variable {Z : Flow} {ι : QuaternionForms.WeilReal →ₜ* Z} {θ : Nat.Primes → Z}

theorem of_completes (h : Completes ι θ) : OverRationals θ := by
  intro σ
  obtain ⟨_, π, e⟩ := Completion.exists_unitary σ
  obtain ⟨μ, -, ⟨c⟩⟩ := h.out π
  have roots (z) : (π z).1.charpoly.roots = (σ.hom z).charpoly.roots := by
    let ρ := (Submonoid.subtype _).comp π.toMonoidHom
    refine Motives.Arithmetic.eq_of_power_sums fun j => ?_
    exact (Forms.trace_pow ρ z j).symm.trans ((e (z ^ j)).symm.trans (Forms.trace_pow σ.hom z j))
  refine (completed c).congr (.of_forall fun p => funext fun s => ?_)
  rw [Completion.factor, roots, Multiset.prod_map_inv]
  rfl

end HWContinuation


import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots


/-! Analytic orders of polynomial fractions, including cancellation and the zero numerator. -/

noncomputable section
namespace LFInfra.CurveHN

open Polynomial Filter Topology

theorem analytic_eval (p : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (fun z => p.eval z) x := by
  simpa only [coe_aeval_eq_eval, id_eq] using
    (analyticAt_id (𝕜 := ℂ) (z := x)).aeval_polynomial p

/-- Unlike root multiplicity, the order of the zero polynomial is infinite. -/
def ord (p : ℂ[X]) (x : ℂ) : WithTop ℤ := meromorphicOrderAt (fun z => p.eval z) x

theorem ord_eq {p : ℂ[X]} (hp : p ≠ 0) (x : ℂ) :
    ord p x = ↑(p.rootMultiplicity x : ℤ) := by
  obtain ⟨s, hs, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  refine (meromorphicOrderAt_eq_int_iff (analytic_eval p x).meromorphicAt).mpr
    ⟨fun z => s.eval z, analytic_eval s x, mt dvd_iff_isRoot.mpr hn, ?_⟩
  filter_upwards with z
  conv_lhs => rw [hs]
  simp [smul_eq_mul]

theorem ord_zero (x : ℂ) : ord 0 x = ⊤ := by
  apply meromorphicOrderAt_eq_top_iff.mpr
  simp

theorem eval_eventually_ne {p : ℂ[X]} (hp : p ≠ 0) (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, p.eval z ≠ 0 := by
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (analytic_eval p x).meromorphicAt).mp
  rw [← ord, ord_eq hp]
  exact WithTop.coe_ne_top

theorem ord_unit {p : ℂ[X]} {x : ℂ} (hx : p.eval x ≠ 0) : ord p x = 0 :=
  (analytic_eval p x).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hx

theorem ord_mul (p q : ℂ[X]) (x : ℂ) : ord (p * q) x = ord p x + ord q x := by
  simp only [ord, eval_mul]
  exact meromorphicOrderAt_mul (analytic_eval p x).meromorphicAt (analytic_eval q x).meromorphicAt

theorem ord_linear (x : ℂ) : ord (X - C x) x = 1 := by
  simp [ord]

theorem ord_pow (p : ℂ[X]) (n : ℕ) (x : ℂ) : ord (p ^ n) x = n * ord p x := by
  simp only [ord, eval_pow]
  exact meromorphicOrderAt_pow (analytic_eval p x).meromorphicAt

/-- A presentation before cancellation. Denominator validity is explicit in the laws. -/
structure Fraction where
  num : ℂ[X]
  den : ℂ[X]

namespace Fraction

variable (R : Fraction)

def value : ℂ → ℂ := fun z => R.num.eval z / R.den.eval z

theorem meromorphic (x : ℂ) : MeromorphicAt R.value x :=
  (analytic_eval R.num x).meromorphicAt.div (analytic_eval R.den x).meromorphicAt

theorem value_order (x : ℂ) :
    meromorphicOrderAt R.value x = ord R.num x - ord R.den x :=
  meromorphicOrderAt_div (analytic_eval R.num x).meromorphicAt (analytic_eval R.den x).meromorphicAt

theorem order_formula (hn : R.num ≠ 0) (hd : R.den ≠ 0) (x : ℂ) :
    meromorphicOrderAt R.value x =
      ↑((R.num.rootMultiplicity x : ℤ) - R.den.rootMultiplicity x) := by
  rw [R.value_order, ord_eq hn, ord_eq hd]
  rfl

/-- Poles are defined by escape to infinity, independently of the chosen presentation. -/
def poles : Set ℂ := {x | Tendsto R.value (𝓝[≠] x) (Bornology.cobounded ℂ)}

theorem pole_iff (hd : R.den ≠ 0) (x : ℂ) :
    x ∈ R.poles ↔ ord R.num x < ord R.den x := by
  rw [poles, Set.mem_ofPred_eq, tendsto_cobounded_iff_meromorphicOrderAt_neg (R.meromorphic x),
    R.value_order, ord_eq hd]
  cases ord R.num x with
  | top => simp
  | coe n =>
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero,
      WithTop.coe_lt_coe, WithTop.coe_lt_coe, sub_lt_zero]

theorem poles_finite (hd : R.den ≠ 0) : R.poles.Finite := by
  apply (finite_setOfPred_isRoot hd).subset
  intro x hx
  by_contra hn
  have h := (R.pole_iff hd x).mp hx
  rw [ord_unit (show R.den.eval x ≠ 0 from hn)] at h
  exact h.not_ge (analytic_eval R.num x).meromorphicOrderAt_nonneg

/-- Fill removable singularities via the Mathlib meromorphic normal form. -/
def regularized (x : ℂ) : ℂ := toMeromorphicNFAt R.value x x

theorem invertible_iff (hd : R.den ≠ 0) (x : ℂ) :
    R.regularized x ≠ 0 ↔ ord R.num x = ord R.den x := by
  rw [regularized, ← (R.meromorphic x).meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero,
    R.value_order, ord_eq hd]
  cases ord R.num x with
  | top => simp
  | coe n =>
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_eq_zero,
      WithTop.coe_inj, sub_eq_zero]

theorem generic_nonzero (hn : R.num ≠ 0) (hd : R.den ≠ 0) (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, R.value z ≠ 0 := by
  filter_upwards [eval_eventually_ne hn x, eval_eventually_ne hd x] with z h₁ h₂
  exact div_ne_zero h₁ h₂

end Fraction
end LFInfra.CurveHN

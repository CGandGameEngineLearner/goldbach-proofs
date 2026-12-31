import ResearchSupport.DeltaGln.DeltaCoefficients
import ResearchSupport.DeltaGln.DeltaRankOne

/-! Euler products with the symmetric-power local roots, including imprimitive twists. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachGL.DeltaEuler

open Finset Filter
open scoped Topology ArithmeticFunction.vonMangoldt

variable (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h)

def factor (s : ℂ) (p : Nat.Primes) : ℂ :=
  ∏ j ∈ range (m+1), (1 - χ p * phase m j (θ p) * (p : ℂ)^(-s))⁻¹

def EulerOn (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → HasProd (factor θ m χ s) (F s)

/-- Only its restriction to Re(s)>1 is used. -/
def eulerSeries (s : ℂ) : ℂ := ∏ j ∈ range (m+1), LSeries (rankOne θ m χ j) s

theorem eulerSeries_product : EulerOn θ m χ (eulerSeries θ m χ) := by
  intro s hs
  unfold factor eulerSeries
  refine hasProd_prod (f := fun j (p : Nat.Primes) =>
    (1 - χ p * phase m j (θ p) * (p : ℂ)^(-s))⁻¹) (fun j _ => ?_)
  refine (one_hasProd _ (rankOne_norm θ m χ j) hs).congr_fun fun p => ?_
  rw [rankOne_prime θ m χ j p.property]

variable {F : ℂ → ℂ} {s : ℂ}

theorem eq_eulerSeries (hF : EulerOn θ m χ F) (hs : 1 < s.re) :
    F s = eulerSeries θ m χ s :=
  (hF s hs).unique (eulerSeries_product θ m χ s hs)

theorem euler_ne_zero (hF : EulerOn θ m χ F) (hs : 1 < s.re) : F s ≠ 0 := by
  rw [eq_eulerSeries θ m χ hF hs, eulerSeries]
  exact prod_ne_zero_iff.mpr fun j _ => one_ne_zero _ (rankOne_norm θ m χ j) hs

theorem nhds_eulerSeries (hF : EulerOn θ m χ F) (hs : 1 < s.re) :
    F =ᶠ[𝓝 s] eulerSeries θ m χ := by
  have hh : ∀ᶠ z : ℂ in 𝓝 s, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  exact hh.mono fun _ hz => eq_eulerSeries θ m χ hF hz

theorem euler_differentiableAt (hF : EulerOn θ m χ F) (hs : 1 < s.re) :
    DifferentiableAt ℂ F s := by
  apply DifferentiableAt.congr_of_eventuallyEq _ (nhds_eulerSeries θ m χ hF hs)
  unfold eulerSeries
  exact DifferentiableAt.fun_finsetProd fun j _ =>
    (LSeries_hasDerivAt (one_abscissa _ (rankOne_norm θ m χ j) hs)).differentiableAt

theorem LSeries_hasSum (hF : EulerOn θ m χ F) (hs : 1 < s.re) :
    LSeriesHasSum (coeff θ m χ) s (-logDeriv F s) := by
  rw [(logDeriv_congr_nhds (nhds_eulerSeries θ m χ hF hs)).eq_of_nhds]
  unfold eulerSeries
  rw [logDeriv_fun_prod (f := fun j => LSeries (rankOne θ m χ j))
    (fun j _ => one_ne_zero _ (rankOne_norm θ m χ j) hs)
    (fun j _ => (LSeries_hasDerivAt (one_abscissa _ (rankOne_norm θ m χ j) hs)).differentiableAt),
    ← sum_neg_distrib]
  have hsum : coeff θ m χ =
      ∑ j ∈ range (m+1), (fun n => rankOne θ m χ j n * (Λ n : ℂ)) := by
    funext n
    exact (Finset.sum_apply n (range (m+1))
      (fun j (k : ℕ) => rankOne θ m χ j k * (Λ k : ℂ))).symm
  rw [hsum]
  exact LSeriesHasSum.sum (fun j _ => one_hasSum _ (rankOne_norm θ m χ j) hs)

theorem LSeries_eq (hF : EulerOn θ m χ F) (hs : 1 < s.re) :
    LSeries (coeff θ m χ) s = -logDeriv F s :=
  (LSeries_hasSum θ m χ hF hs).LSeries_eq

theorem LSeries_eq_two (hF : EulerOn θ m χ F) (hs : s.re = 2) :
    LSeries (coeff θ m χ) s = -logDeriv F s :=
  LSeries_eq θ m χ hF (by rw [hs]; norm_num)

theorem coeff_summable (hs : 1 < s.re) : LSeriesSummable (coeff θ m χ) s :=
  (LSeries_hasSum θ m χ (eulerSeries_product θ m χ) hs).LSeriesSummable

end GoldbachGL.DeltaEuler

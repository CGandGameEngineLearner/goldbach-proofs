module

public import EHP.Deformation.Evaluation
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

open Polynomial Set Filter
open scoped Topology

namespace EHP

/-- Differentiate the coefficients of a polynomial family of bounded degree. -/
def polynomialFamilyDeriv (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial j (deriv (fun u => (P u).coeff j) t)

theorem polynomialFamilyDeriv_coeff (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) (j : ℕ) :
    (polynomialFamilyDeriv N P t).coeff j =
      if j ≤ N then deriv (fun u => (P u).coeff j) t else 0 := by
  classical
  simp [polynomialFamilyDeriv, coeff_monomial, Finsupp.single_apply]

theorem polynomialFamilyDeriv_natDegree (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) :
    (polynomialFamilyDeriv N P t).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa only [Finset.mem_range,
    Nat.lt_succ_iff] using hj)

theorem polynomialFamilyDeriv_analytic (N : ℕ) (P : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (polynomialFamilyDeriv N P t).coeff j) U := by
  simp only [polynomialFamilyDeriv_coeff]
  split_ifs
  · exact (hP j).deriv
  · exact analyticOnNhd_const

theorem polynomialFamilyDeriv_hasDerivAt (N : ℕ) (P : ℂ → ℂ[X])
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ t ∈ U, (P t).natDegree ≤ N)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (t : ℂ) (ht : t ∈ U) (j : ℕ) :
    HasDerivAt (fun u => (P u).coeff j) (polynomialFamilyDeriv N P t |>.coeff j) t := by
  rw [polynomialFamilyDeriv_coeff]
  split_ifs with hj
  · exact (hP j t ht).differentiableAt.hasDerivAt
  · apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with u hu
    exact coeff_eq_zero_of_natDegree_lt ((hdeg u hu).trans_lt (by omega))

theorem polynomialFamilyDeriv_eval_hasDerivAt (N : ℕ) (P : ℂ → ℂ[X])
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ t ∈ U, (P t).natDegree ≤ N)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (φ : ℂ → ℂ) (φ' t : ℂ) (ht : t ∈ U) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun u => (P u).eval (φ u))
      ((polynomialFamilyDeriv N P t).eval (φ t) +
        (P t).derivative.eval (φ t) * φ') t := by
  apply polynomial_family_eval_hasDerivAt P (polynomialFamilyDeriv N P t)
    φ φ' t (N + 1)
  · filter_upwards [hU.mem_nhds ht] with u hu
    exact Nat.lt_succ_of_le (hdeg u hu)
  · exact Nat.lt_succ_of_le (polynomialFamilyDeriv_natDegree N P t)
  · intro j _
    exact polynomialFamilyDeriv_hasDerivAt N P U hU hdeg hP t ht j
  · exact hφ

end EHP

module

public import EHP.Deformation.SourceFlow
public import EHP.Deformation.Evaluation
public import EHP.Deformation.LinearODE

@[expose] public section

noncomputable section

open Polynomial Filter
open scoped Topology

namespace EHP

theorem target_division_derivative (G p : ℂ[X]) :
    (targetRemainder G p).derivative + p.derivative.derivative * (G.comp p / p.derivative) =
      (G.derivative.comp p - (G.comp p / p.derivative).derivative) * p.derivative := by
  have H := congrArg Polynomial.derivative (EuclideanDomain.div_add_mod (G.comp p) p.derivative)
  simp only [derivative_add, derivative_mul, derivative_comp] at H
  dsimp only [targetRemainder]
  linear_combination H

theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H

theorem polynomial_derivative_source_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X]) (β : ℂ)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).derivative.eval (φ t))
      ((G.derivative.eval ((F β).eval (φ β)) -
        (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) *
        (F β).derivative.eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).derivative.natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    have H' := natDegree_derivative_le (targetRemainder G (F β))
    omega
  have hFd (j : ℕ) : HasDerivAt (fun t => (F t).derivative.coeff j)
      ((targetRemainder G (F β)).derivative.coeff j) β := by
    simpa only [coeff_derivative, Nat.cast_add, Nat.cast_one] using!
      (hF (j + 1)).mul_const ((j + 1 : ℕ) : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => (F t).derivative)
    (targetRemainder G (F β)).derivative φ _ β (n + 1)
    (hdegree.mono (fun t ht => by rw [natDegree_derivative, ht]; omega))
    hR (fun j _ => hFd j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β)) (target_division_derivative G (F β))
  simpa only [eval_add, eval_mul, eval_sub, eval_comp] using he.symm

theorem critical_point_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β)
    (hcrit : IsCriticalPoint (F 0) (φ 0)) :
    ∀ β ∈ U, IsCriticalPoint (F β) (φ β) := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) G).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (G.comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    rw [haeq β hβ]
  have hA : AnalyticAt ℂ
      (fun β => G.derivative.eval ((F β).eval (φ β)) -
        (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) 0 :=
    (((AnalyticOnNhd.eval_polynomial G.derivative).comp heval
      (Set.mapsTo_univ _ _)).sub hQ) 0 h0
  change ∀ β ∈ U, (F β).derivative.eval (φ β) = 0
  apply holomorphic_linear_ode_zero _ (fun β => (F β).derivative.eval (φ β))
    U hU hUc h0 hA _ hcrit
  intro β hβ
  exact polynomial_derivative_source_flow n hn F φ G β
    (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
    (fun j => hder j β hβ) (hφ β hβ)

end EHP

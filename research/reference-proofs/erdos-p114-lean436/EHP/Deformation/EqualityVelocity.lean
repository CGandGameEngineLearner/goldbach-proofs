module

public import EHP.Deformation.EqualityRationalField
public import EHP.RationalVelocityEnergy

@[expose] public section

noncomputable section

open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

theorem coprime_quotient_velocity_numerator (N D Q : ℂ[X]) (h : IsCoprime N D) :
    IsCoprime (Q * D - N) D := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨-a, a * Q + b, ?_⟩
  calc
    -a * (Q * D - N) + (a * Q + b) * D = a * N + b * D := by ring
    _ = 1 := hab

theorem equality_denominator_at_off_circle_critical (p : ℂ[X]) (S : Finset ℂ)
    (hS : ∀ v ∈ S, ‖v‖ = 1) (N D d : ℂ[X])
    (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (ζ : ℂ) (hζ : IsCriticalPoint p ζ)
    (hoff : ‖p.eval ζ‖ ≠ 1) : D.eval ζ = 0 := by
  have hG : (equalityTarget S).eval (p.eval ζ) ≠ 0 := by
    rw [ne_eq, equalityTarget_eval_zero_iff]
    exact fun h => hoff (hS _ h)
  have hNe := congrArg (fun F : ℂ[X] => F.eval ζ) hN
  simp only [eval_mul, eval_comp] at hNe
  have hd : d.eval ζ ≠ 0 := (mul_ne_zero_iff.mp (hNe ▸ hG)).2
  have hDe := congrArg (fun F : ℂ[X] => F.eval ζ) hD
  change p.derivative.eval ζ = 0 at hζ
  rw [eval_mul, hζ] at hDe
  exact (mul_eq_zero.mp hDe).resolve_right hd

theorem equality_velocity_energy_pos (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Finset ℂ) (hS : ∀ v ∈ S, ‖v‖ = 1) (N D d Q : ℂ[X])
    (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (hc : IsCoprime N D)
    (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun w => (Q * D - N).eval w / D.eval w) z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  have hD0 : D ≠ 0 := left_ne_zero_of_mul
    (hD ▸ (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0))
  apply rational_derivative_energy_pos p (Q * D - N) D hn hD0
  exact wronskian_ne_zero_of_coprime_denominator_root _ D
    (coprime_quotient_velocity_numerator N D Q hc) hD0 ζ
    (equality_denominator_at_off_circle_critical p S hS N D d hN hD ζ hζ hoff)

theorem equality_velocity_numerator_identity (p : ℂ[X]) (S : Finset ℂ)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) :
    (((equalityTarget S).comp p / p.derivative) * D - N) * d =
      -targetRemainder (equalityTarget S) p := by
  have H := EuclideanDomain.div_add_mod ((equalityTarget S).comp p) p.derivative
  dsimp only [targetRemainder]
  rw [sub_mul, mul_assoc, hD, hN]
  linear_combination H

end EHP

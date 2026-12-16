module

public import EHP.QuarticInverseCoefficients

@[expose] public section

noncomputable section

open Polynomial Complex

namespace EHP

theorem centered_quartic_critical_parameters (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    ∃ s t : ℂ, p.derivative.roots = {s, t, -s - t} ∧
      p.coeff 2 = -2 * (s ^ 2 + s * t + t ^ 2) ∧
      p.coeff 1 = 4 * s * t * (s + t) := by
  classical
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have hder : p.derivative = C 4 * X ^ 3 + C (2 * p.coeff 2) * X + C (p.coeff 1) := by
    conv_lhs => rw [hpoly]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X_pow,
      derivative_X, mul_one, add_zero, C_mul]
    norm_num
    ring
  have hdeg : p.derivative.natDegree = 3 := by rw [natDegree_derivative, hd]
  have hcard : p.derivative.roots.card = 3 := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, hdeg]
  obtain ⟨s, t, u, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hlc : p.derivative.leadingCoeff = 4 := by
    rw [← coeff_natDegree, hdeg, hder]
    simp
  have hprod := (IsAlgClosed.splits p.derivative).eq_prod_roots
  rw [hroots, hlc] at hprod
  simp at hprod
  have hexp : p.derivative = C 4 * X ^ 3 - C (4 * (s + t + u)) * X ^ 2 +
      C (4 * (s * t + s * u + t * u)) * X - C (4 * s * t * u) := by
    rw [hprod]
    simp only [map_add, map_mul]
    ring
  have he2 := congrArg (fun q : ℂ[X] => q.coeff 2) (hder.symm.trans hexp)
  have he1 := congrArg (fun q : ℂ[X] => q.coeff 1) (hder.symm.trans hexp)
  have he0 := congrArg (fun q : ℂ[X] => q.coeff 0) (hder.symm.trans hexp)
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at he2 he1 he0
  norm_num at he2 he1 he0
  have hu : u = -s - t := by linear_combination he2
  have hA : p.coeff 2 = -2 * (s ^ 2 + s * t + t ^ 2) := by
    rw [hu] at he1
    linear_combination he1 / 2
  have hB : p.coeff 1 = 4 * s * t * (s + t) := by
    rw [hu] at he0
    linear_combination he0
  exact ⟨s, t, by simpa only [hu] using hroots, hA, hB⟩

end EHP

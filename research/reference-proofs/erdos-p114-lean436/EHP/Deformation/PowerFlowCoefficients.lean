module

public import EHP.Deformation.SqrtJetEvaluation
public import EHP.Deformation.Algebra

@[expose] public section

noncomputable section

open Polynomial Set

namespace EHP

theorem power_deformation_division (n : ℕ) (hn : 0 < n) :
    (X ^ n : ℂ[X]).derivative * (C ((n : ℂ)⁻¹) * X ^ (n + 1)) = (X ^ n) ^ 2 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [derivative_X_pow, mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hnC, C_1, one_mul,
    ← pow_add, ← pow_mul]
  congr 1
  omega

theorem power_deformation_quotient (n : ℕ) (hn : 0 < n) :
    deformationQuotient (X ^ n) = C ((n : ℂ)⁻¹) * X ^ (n + 1) := by
  have hd : (X ^ n : ℂ[X]).derivative ≠ 0 :=
    derivative_ne_zero.mpr (by simpa only [natDegree_X_pow] using hn.ne')
  rw [deformationQuotient, ← power_deformation_division n hn, mul_div_cancel_left₀ _ hd]

theorem power_deformation_remainder (n : ℕ) (hn : 0 < n) :
    deformationRemainder (X ^ n : ℂ[X]) = 0 := by
  rw [deformationRemainder, ← power_deformation_division n hn]
  simp

theorem sourceSqrtTransport_monomial (n m : ℕ) (d c : ℂ) :
    sourceSqrtTransport (C d * X ^ (n + 1)) (C c * X ^ m) =
      C (d * c * ((m : ℂ) + ((n : ℂ) + 1) / 2)) * X ^ (n + m) := by
  rw [sourceSqrtTransport, derivative_C_mul_X_pow, derivative_C_mul_X_pow]
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero, mul_zero, C_0, zero_mul, mul_zero, zero_add,
      pow_zero, mul_one, Nat.add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, map_mul, map_add, map_natCast, map_one]
    ring
  · have hidx : n + 1 + (m - 1) = n + m := by omega
    have h₁ : C d * X ^ (n + 1) * (C (c * m) * X ^ (m - 1)) =
        C (d * (c * m)) * X ^ (n + m) := by
      rw [mul_mul_mul_comm, ← C_mul, ← pow_add, hidx]
    have h₂ : C (1 / 2 : ℂ) * (C (d * (n + 1)) * X ^ n) * (C c * X ^ m) =
        C ((1 / 2 : ℂ) * (d * (n + 1)) * c) * X ^ (n + m) := by
      calc
        _ = (C (1 / 2 : ℂ) * C (d * (n + 1)) * C c) * (X ^ n * X ^ m) := by ring
        _ = _ := by rw [← C_mul, ← C_mul, ← pow_add]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [h₁, h₂, ← add_mul, ← C_add]
    congr 2
    ring

theorem sourceSqrtJet_power_monomial (n k : ℕ) :
    ∃ c : ℂ, ∀ t : ℂ,
      sourceSqrtJet n (fun _ => C ((n : ℂ)⁻¹) * X ^ (n + 1)) k t = C c * X ^ (n * k) := by
  induction k with
  | zero => exact ⟨1, by intro t; simp [sourceSqrtJet]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(n : ℂ)⁻¹ * c * ((n * k : ℕ) + ((n : ℂ) + 1) / 2), ?_⟩
    intro t
    rw [sourceSqrtJet]
    have hf : sourceSqrtJet n (fun _ => C ((n : ℂ)⁻¹) * X ^ (n + 1)) k =
        fun _ => C c * X ^ (n * k) := funext hc
    rw [hf]
    simp only [polynomialFamilyDeriv, deriv_const, map_zero, Finset.sum_const_zero, zero_add]
    rw [sourceSqrtTransport_monomial, Nat.mul_succ, Nat.add_comm (n * k) n]

theorem sourceSqrtCoefficient_power (n k : ℕ) (hn : 0 < n) :
    sourceSqrtCoefficient n (fun _ => deformationQuotient (X ^ n)) k =
      C (modelSourceCoefficient n k : ℂ) * X ^ (n * k) := by
  simp_rw [power_deformation_quotient n hn]
  obtain ⟨c, hc⟩ := sourceSqrtJet_power_monomial n k
  have he : sourceSqrtCoefficient n (fun _ => C ((n : ℂ)⁻¹) * X ^ (n + 1)) k =
      C ((k.factorial : ℂ)⁻¹ * c) * X ^ (n * k) := by
    rw [sourceSqrtCoefficient, hc 0, ← mul_assoc, ← C_mul]
  have hcoef := sourceSqrtCoefficient_top_coeff n hn
    (fun _ => C ((n : ℂ)⁻¹) * X ^ (n + 1)) Set.univ (mem_univ 0)
    (fun _ _ => natDegree_C_mul_X_pow_le _ _) (fun _ _ => by simp) k
  rw [he, coeff_C_mul_X_pow] at hcoef
  simp only [ite_true] at hcoef
  rw [he, hcoef]

end EHP

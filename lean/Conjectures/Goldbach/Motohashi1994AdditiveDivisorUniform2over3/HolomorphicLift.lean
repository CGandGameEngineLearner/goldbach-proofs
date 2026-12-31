import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.FourierHecke
import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.SatakeRoots
-- SPDX-License-Identifier: Apache-2.0

/-! Put a simultaneous eigenvector in the holomorphic dictionary and
remove the arithmetic weight from its two local parameters. -/
noncomputable section
namespace UniformDivisor.Spectral
open Erdos287.HolomorphicSieve UpperHalfPlane CongruenceSubgroup
open FiniteCoverTheory.Statement
open scoped MatrixGroups Real ModularForm

variable {k : ℕ} (F : Forms 1 k)

def arithmeticTrace (n : ℕ) := normalizedQ k F n * scaleK k n

theorem hol_eigenform (hk : 2 ≤ k) (h : HeckeData (normalizedQ k F)) :
    IsHolomorphicEigenform (1 : DirichletCharacter ℂ 1)
      (asLevelOne F) (arithmeticTrace F) where
  modular := by
    intro g hg z
    have e := SlashInvariantForm.slash_action_eqn' (Γ := Gamma0 1) (k := (k:ℤ)) F
      (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g,hg,rfl⟩ z
    change F (g • z) = (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) ^ (k : ℤ) * F z at e
    rw [trivial_char,one_mul]
    rw [Complex.ofReal_intCast,Complex.ofReal_intCast] at e
    exact e
  ne_zero := by
    intro e
    apply h.ne
    funext n
    have t : (qExpansion 1 (asLevelOne F)).coeff n = 0 := by
      rw [e]
      change (qExpansion 1 (0 : ℍ → ℂ)).coeff n = 0
      simp [qExpansion_zero]
    change qCoefficient F n = 0 at t
    rw [normalizedQ_apply,t,zero_div]
    rfl
  hecke := by
    intro p hp _ z
    rw [trivial_char,one_mul]
    exact hol_hecke_function F hp hk h z

lemma scale_sqrt (k n : ℕ) : scaleK k n = (√(n:ℝ) : ℂ) ^ (k-1) := by
  rw [scaleK,← Complex.ofReal_pow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg n),show (1/2:ℝ) * (↑(k-1:ℕ)) =
      (↑(k-1:ℕ):ℝ)/2 by ring]

lemma holomorphic_roots (r : RankTwoForms.Statement.Claims) (hk : 2 ≤ k)
    (h : HeckeData (normalizedQ k F)) {p : ℕ} (hp : p.Prime) :
    RootBound (normalizedQ k F p) 1 := by
  have A : HasAdelicForm (1 : DirichletCharacter ℂ 1) (arithmeticTrace F)
      (k-1) ((↑(k-1:ℕ):ℂ)/2) := by
    have e : ∃ f : CuspForm (Gamma1 1) ((↑(k-1:ℕ):ℤ)+1),
        IsHolomorphicEigenform (1 : DirichletCharacter ℂ 1) f (arithmeticTrace F) := by
      rw [show (↑(k-1:ℕ):ℤ)+1 = k by omega]
      exact ⟨_,hol_eigenform F hk h⟩
    obtain ⟨f,hf⟩ := e
    exact FiniteCoverTheory.Rational.dictionary.holomorphic 1 one_pos 1 (k-1) f _ hf
  have t := unit_roots r A p hp
  rwa [arithmeticTrace,← scale_sqrt,mul_div_cancel_right₀ _ (scaleK_ne k hp.pos)] at t

/-- No exceptional range of primes is needed for the Petersson trace. -/
theorem hol_unit (r : RankTwoForms.Statement.Claims) : HolHecke 0 := by
  intro w p hw hp u μ hu hn he
  obtain ⟨v,hv,h,rfl⟩ := hol_packet hw hp hu hn he
  obtain ⟨F,rfl⟩ := envelope_in_range hw hv
  rw [Real.rpow_zero]
  exact holomorphic_roots F r (by omega) h hp

end UniformDivisor.Spectral
end

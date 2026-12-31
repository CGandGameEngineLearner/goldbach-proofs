import ResearchSupport.DeltaGln.RatParameters
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.LocalTwists

/-! Local part of gln ClassicalConverseTheorem/ParametersToNewforms.lean 29–65.
At level one the input is unramified at every prime. Keep the whole Artin
exponent of the character, including its wild contribution at prime powers. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Rational
open Complex
open Automorphic (IsChar)
open QuaternionForms (WeilGroup)
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.ClassicalNewforms GeneralLinearForms.ClassicalNewforms.X
open scoped Classical

def twistedRoots (m : ℕ) {d : ℕ} (ψ : DirichletCharacter ℂ d) (p : ℕ) : Multiset ℂ :=
  if p ∣ d then 0 else (localRoots m p).map (ψ p * ·)

theorem localChar {B : DeltaBase} {φ : B.Z → ℂ} {n : ℕ} (h : IsChar n φ) (p : Nat.Primes) :
    IsChar n (φ ∘ B.j p) := h.comp (B.j p).toMonoidHom (B.j p).continuous

private theorem exponent {p : Nat.Primes} {d : ℕ} {F : LG p → ℂ}
    (h : IsChar d F) (β : Multiset ℂ) :
    artin (WeilGroup.inertia p) F β =
      (d : ℝ) - β.card + swanIntegral (WeilGroup.inertia p) F := by
  rw [artin, h.map_one, natCast_re]

theorem twistAtPrime {m d : ℕ} (ψ : DirichletCharacter ℂ d) (p : Nat.Primes)
    {F G : LG p → ℂ} {β : Multiset ℂ} (hF : IsChar (m+1) F) (hG : IsChar 1 G)
    (h : Means F (localRoots m p)) (a : (0 : ℝ) = artin (WeilGroup.inertia p) F (localRoots m p))
    (g : Means G (if (p : ℕ) ∣ d then 0 else {ψ (p : ℕ)}))
    (c : (d.factorization p : ℝ) = artin (WeilGroup.inertia p) G
      (if (p : ℕ) ∣ d then 0 else {ψ (p : ℕ)}))
    (t : Means (G * F) β) :
    β = twistedRoots m ψ p ∧
    artin (WeilGroup.inertia p) (G * F) β = ((d^(m+1)).factorization p : ℝ) := by
  have k : IsChar (m+1) (G * F) := by simpa using hG.mul hF
  unfold twistedRoots
  by_cases hpd : (p : ℕ) ∣ d
  · rw [if_pos hpd] at g c ⊢
    obtain ⟨hg,hs⟩ := Conv.bad hF (Conv.unram hF h (localRoots_card m p)).1 g
    have eq := means_unique k hg t
    refine ⟨eq, ?_⟩
    rw [exponent hG] at c
    rw [eq, exponent k, hs, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.cast_mul, c]
    simp only [Multiset.card_zero, Nat.cast_zero, Nat.cast_one]
    ring
  · rw [if_neg hpd] at g ⊢
    obtain ⟨hg,hs⟩ := Conv.good hG g h
    have eq := means_unique k hg t
    refine ⟨eq, ?_⟩
    rw [eq, exponent k, Multiset.card_map, hs, ← exponent hF, ← a]
    rw [Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd, smul_zero, Nat.cast_zero]

end GoldbachGL.Rational

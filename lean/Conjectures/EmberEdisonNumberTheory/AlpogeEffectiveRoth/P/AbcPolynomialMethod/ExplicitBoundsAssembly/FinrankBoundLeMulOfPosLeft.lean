import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic

private theorem addIdentity_536 (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 → ℝ) (x : ProjectiveVarietiesCondition (depInProof 2 n)) :
    asIdealEqP p ω x = ω 0 * asIdealEqP p (valuationLtOne_2 {0}) x + ω 1 * asIdealEqP p (valuationLtOne_2 {1}) x := by
  simp [depIdentity, Fin.sum_univ_two, valuationLtOne_2]

private theorem addBound_381 {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (hLe_111 : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (hLe_132 : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 hLe_132) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 hLe_111) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hLe_111) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 hLe_132)
      (sub_nonneg.2 h₁)]

private theorem powLeAdd {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' heImpl zero_le_one (by linarith)]

theorem finrankBoundLeMulOfPosLeft : ArithmeticConditionCondition_3 := by
  intro presheafInProof_2 hdInProof p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [submoduleInProof_171, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, hPv⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have integerInProof_15 : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have realInProof_53 : mvPolynomialInProof_118 p K r m P ∈ submoduleDep p _ K 1 k :=
    depIffSupport.2 fun a ha => (depIffSupport.1 ((presheafInProof_2 p K r m).1 1 N P hPN) a ha).trans integerInProof_15
  have hScEqBy_3 : mvPolynomialInProof_118 p K r m P ∈ submoduleDep p _ K τ (stageDegreeBound D N κ τ 0) := by
    refine (presheafInProof_2 p K r m).1 τ _ P (depIffSupport.2 fun a ha => ?_)
    have h1 := depIffSupport.1 hPN a ha
    have h0 := depIffSupport.1 (hPi 0) a ha
    have h1Impl := depIffSupport.1 (hPi 1) a ha
    rw [addIdentity_536] at h1 ⊢
    rw [stageDegreeBound]
    exact addBound_381 (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using h1Impl)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨realInProof_53, hScEqBy_3⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0 : stageMultiplicity r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (mvPolynomialInProof_118 p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) realInProof_53
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [stageMultiplicity] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have hvImpl := hPv v ((e : ℕ) + 1) (by omega) (by omega)
  have hdivImpl := hdInProof p K r m N (stageMultiplicity r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN hvImpl
    (by simpa [stageMultiplicity] using powLeAdd hm he hG)
  simpa [stageFactor] using hdivImpl

end ExplicitBounds.EffectiveInequalities.RationalAbc

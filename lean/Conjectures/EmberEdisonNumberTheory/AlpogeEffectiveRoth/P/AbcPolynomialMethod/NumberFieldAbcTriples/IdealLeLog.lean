import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.FactorizationRadicalPos
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open NumberField UniqueFactorizationMonoid
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (idealInclusion ex pNeNatDegree)

private theorem idealInclusionLeV_2 {r v : ℕ} (hvImpl : 0 < v) : ex r (idealInclusion r v) * pNeNatDegree r v ≤ v := by
  unfold ex idealInclusion pNeNatDegree
  split_ifs with h₁ h₂ <;> simp_all [Fin.ext_iff, Nat.mul_div_le]

private theorem mulLeIdealInclusion_2 {r v : ℕ} (hr : 1 ≤ r) (hvImpl : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idealInclusion r v) : ℝ) - 1) * pNeNatDegree r v := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold ex idealInclusion pNeNatDegree
  split_ifs with h₁ h₂
  · simp_all [Fin.ext_iff]
  · simp only [Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · have h₃ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₄ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast (not_le.1 h₁).le
    have h₅ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith [(Nat.cast_div_le : ((v / r : ℕ) : ℝ) ≤ v / r)]
  · simp_all

private theorem logIdentity_215 {F : Type} [Field F] [NumberField F]
    (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ) (ht : ∀ P ∈ t, P ≠ ⊥) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod fun P hP ↦ pow_ne_zero _ (by simpa [Ideal.absNorm_eq_zero_iff] using ht P hP)]
  simp [Real.log_pow]

theorem idealLeLog {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
      (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - uniqueFactorizationMonoidInProof_3 I ≤
        ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) := by
  classical
  set s := (normalizedFactors I).toFinset with hs
  set v : Ideal (𝓞 F) → ℕ := fun P ↦ (normalizedFactors I).count P
  have hvImpl : ∀ P ∈ s, 0 < v P := fun P hP ↦ Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
  have hs0 : ∀ P ∈ s, P ≠ ⊥ := fun P hP ↦
    (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  have hsIImpl : ∏ P ∈ s, P ^ v P = I := by
    rw [← Finset.prod_multiset_count]
    exact associated_iff_eq.1 (prod_normalizedFactors hI)
  refine ⟨fun j ↦ ∏ P ∈ s with idealInclusion r (v P) = j, P ^ pNeNatDegree r (v P), ?_, ?_⟩
  · calc ∏ j, (∏ P ∈ s with idealInclusion r (v P) = j, P ^ pNeNatDegree r (v P)) ^ ex r j
        = ∏ P ∈ s, P ^ (ex r (idealInclusion r (v P)) * pNeNatDegree r (v P)) := by
          rw [← Finset.prod_fiberwise s (fun P ↦ idealInclusion r (v P))]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun P hP ↦ ?_
          rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]
      _ ∣ ∏ P ∈ s, P ^ v P :=
          Finset.prod_dvd_prod_of_dvd _ _ fun P hP ↦ pow_dvd_pow _ (idealInclusionLeV_2 (hvImpl P hP))
      _ = I := hsIImpl
  · have hLogEqArithmetic : Real.log (Ideal.absNorm I : ℝ) =
        ∑ P ∈ s, (v P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      rw [← logIdentity_215 s v hs0, hsIImpl]
    have hLogEqFilter : ∑ j, ((ex r j : ℝ) - 1) *
        Real.log (Ideal.absNorm (∏ P ∈ s with idealInclusion r (v P) = j, P ^ pNeNatDegree r (v P)) : ℝ) =
        ∑ P ∈ s, ((ex r (idealInclusion r (v P)) : ℝ) - 1) *
          ((pNeNatDegree r (v P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      rw [← Finset.sum_fiberwise s (fun P ↦ idealInclusion r (v P))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [logIdentity_215 _ _ fun P hP ↦ hs0 P (Finset.mem_filter.1 hP).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hLogEqFilter, hLogEqArithmetic, uniqueFactorizationMonoidInProof_3, ← hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have h₁ := mulLeIdealInclusion_2 (by omega : 1 ≤ r) (hvImpl P hP)
    have h₂ : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    linarith [mul_le_mul_of_nonneg_right h₁ h₂]

end ExplicitBounds.AbsNormFinrankPosTheory

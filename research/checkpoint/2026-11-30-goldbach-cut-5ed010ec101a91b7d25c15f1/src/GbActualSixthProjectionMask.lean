import GbProjectedCommonDivisor
import GbActualFarGramShift

namespace GoldbachActualSixthProjectionMask

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.CanonicalQuadraticSieve (Supported supported_primaryGenerator_ne_zero ideals_coprime_of_relprime)
open OAI.ConcretePrimeRowBridge (mem_outsideIdealsUpTo)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachActualFarGramShift GoldbachProjectedCommonDivisor GoldbachProjectedLargeDualBand
open GoldbachSexticDirectDetector GoldbachActualDualGaussRaySaving GoldbachModFourSixthRaySelector
open UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

theorem coprime_ideal_iff_avoids_mask {A M : Id} (hM : M ≠ 0) :
    IsCoprime M A ↔ ∀ P ∈ primeSupport M, ¬ P ∣ A := by
  have hp (P : Id) : P ∈ primeSupport M ↔ Prime P ∧ P ∣ M :=
    Multiset.mem_toFinset.trans (mem_normalizedFactors_iff hM)
  constructor
  · intro hc P hP hPA
    obtain ⟨hPr, hPM⟩ := (hp P).mp hP
    exact hPr.not_isUnit (hc.isRelPrime hPM hPA)
  · intro hAvoid
    exact ideals_coprime_of_relprime M A ((isRelPrime_iff_no_prime_factors hM).mpr
      (fun P hPM hPA hP => hAvoid P ((hp P).mpr ⟨hP, hPM⟩) hPA))

noncomputable def actualProjectionMask (G : Id) (s u : O) : Id := G * J[s] * J[u]

theorem actualProjectionMask_ne_zero {G : Id} {s u : O} (hG : G ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    actualProjectionMask G s u ≠ 0 :=
  mul_ne_zero (mul_ne_zero hG (Ideal.span_singleton_eq_bot.not.mpr hs)) (Ideal.span_singleton_eq_bot.not.mpr hu)

theorem norm_actualProjectionMask (G : Id) (s u : O) :
    N[actualProjectionMask G s u] = N[G] * N[J[s]] * N[J[u]] := by
  simp only [actualProjectionMask, map_mul, Nat.cast_mul]

set_option maxHeartbeats 1000000 in
/-- Restricting by the source and sixth root ideal is exactly one larger
prime mask in the ordinary outside column set. -/
theorem mem_actual_sixth_projection_iff (S : Finset Id) (cap : ℕ) (b Y : ℝ)
    (G : Id) (hG : G ≠ 0) (s u : O) (hs : s ≠ 0) (hu : u ≠ 0) (A : Id) :
    A ∈ outsideColumns (primeSupport (actualProjectionMask G s u) ∪ S) cap b Y ↔
      A ∈ outsideColumns (primeSupport G ∪ S) cap b Y ∧ IsCoprime J[s] A ∧ IsCoprime J[u] A := by
  have hS0 : J[s] ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hs
  have hU0 : J[u] ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hu
  have hPS : primeSupport (actualProjectionMask G s u) ∪ S =
      ((primeSupport G ∪ S) ∪ primeSupport J[s]) ∪ primeSupport J[u] := by
    simp only [actualProjectionMask, primeSupport, normalizedFactors_mul hG hS0,
      normalizedFactors_mul (mul_ne_zero hG hS0) hU0, Multiset.toFinset_add,
      Finset.union_comm, Finset.union_assoc, Finset.union_left_comm]
  rw [hPS, coprime_ideal_iff_avoids_mask hS0, coprime_ideal_iff_avoids_mask hU0]
  simp only [outsideColumns, Finset.mem_filter, outsideSquarefreeIdeals, mem_outsideIdealsUpTo]
  constructor
  · rintro ⟨⟨⟨hlo, hhi, hOut⟩, hSq⟩, hBound⟩
    exact ⟨⟨⟨⟨hlo, hhi, fun P hP => hOut P (Finset.mem_union_left _ (Finset.mem_union_left _ hP))⟩, hSq⟩,
      hBound⟩, fun P hP => hOut P (Finset.mem_union_left _ (Finset.mem_union_right _ hP)),
      fun P hP => hOut P (Finset.mem_union_right _ hP)⟩
  · rintro ⟨⟨⟨⟨hlo, hhi, hOut⟩, hSq⟩, hBound⟩, hA, hB⟩
    refine ⟨⟨⟨hlo, hhi, ?_⟩, hSq⟩, hBound⟩
    intro P hP
    rcases Finset.mem_union.mp hP with hP' | hP'
    · exact (Finset.mem_union.mp hP').elim (hOut P) (hA P)
    · exact hB P hP'

set_option maxHeartbeats 1000000 in
/-- The exact reduced Poisson coefficient vanishes at the primes of either
the source mask or the sixth root. On the remaining columns it is the
conjugated profile used in the finite projection receiver. -/
theorem reduced_dual_coefficient_eq_masked_project_term {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset Id) (Ψ : O →* ℂ) (m t d u : O) (W : ℝ → ℂ) (Y : ℝ) (P : ProjectedProfile)
    (hShift : P.shift = t)
    (hΨ : ∀ a : O, Ψ a = star (χ (Ideal.absNorm J[a])) * P.phase (residue a))
    (A : Id) (hA : Supported A) :
    reducedDualCoefficient S Ψ m t (d * u ^ 6) W Y P.right A =
      if IsCoprime J[m * excludedGenerator S] A ∧ IsCoprime J[u] A
      then projectTerm χ W 0 Y P d A else 0 := by
  let a := primaryGenerator A
  have hSpan : J[a] = A := (primaryGenerator_spec A (supported_primaryGenerator_ne_zero A hA)).1
  have hPar := actual_norm_label a (primaryGenerator_spec A (supported_primaryGenerator_ne_zero A hA)).2
    (hSpan.symm ▸ hA)
  rw [hSpan] at hPar
  have hc : IsCoprime (m * excludedGenerator S) a ↔ IsCoprime J[m * excludedGenerator S] A := by
    rw [← hSpan]
    exact (Ideal.isCoprime_span_singleton_iff _ _).symm
  have hΨ' : Ψ a = star (χ A.absNorm) * P.phase (residue a) := by rw [hΨ, hSpan]
  have hTwist : normTwistedSource W 0 (N[A] / Y) = W (N[A] / Y) := by
    simp [normTwistedSource, OAI.FourierBridge.logPhase]
  have hρ : idealRowHom (t * (d * u ^ 6)) A = idealRowHom (t * d) A *
      (if IsCoprime J[u] A then 1 else 0) := by
    rw [← mul_assoc, idealRowHom_argument_mul, idealRowHom_sixth_mask _ _ hA]
    exact congrArg (fun z : ℂ => idealRowHom (t * d) A * z) (if_congr (Iff.intro IsCoprime.symm IsCoprime.symm) rfl rfl)
  unfold reducedDualCoefficient projectTerm
  change _ * _ * _ * Ψ a * coprimalityMask (m * excludedGenerator S) a * _ * _ = _
  rw [hΨ', hPar, hρ, hShift, hTwist]
  change _ * _ * _ * _ * (if IsCoprime (m * excludedGenerator S) a then 1 else 0) * _ * _ = _
  rw [if_congr hc rfl rfl]
  by_cases hm : IsCoprime J[m * excludedGenerator S] A <;> by_cases hu : IsCoprime J[u] A <;>
    simp only [hm, hu, ite_true, ite_false, true_and, false_and, mul_one, mul_zero, zero_mul, star_zero]
  unfold sourceDualRayWeight
  ring

#print axioms mem_actual_sixth_projection_iff
#print axioms reduced_dual_coefficient_eq_masked_project_term

end GoldbachActualSixthProjectionMask

import GbActualFarGramShift

namespace GoldbachActualFarGramShift

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes ideals_coprime_of_relprime)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo mem_outsideIdealsUpTo)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors primeSupport)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open GoldbachSexticGcdEnergy GoldbachSexticDirectDetector
open UniqueFactorizationMonoid (normalizedFactors mem_normalizedFactors_iff)
open scoped Classical BigOperators

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- The entire residual column set is precisely the original squarefree
column support at scale X/N(G), with the primes of G added to its mask. -/
theorem mem_residual_outside_columns_iff (S : Finset Id) (D : ℕ)
    (hSp : ∀ P ∈ S, Prime P) (b X : ℝ) (hBX : 1 ≤ b * X) (hD : b * X ≤ D)
    (G : Id) (hG : G ∈ outsideSquarefreeIdeals S D) (A : Id) :
    A ∈ residualCols (outsideColumns S D b X) G ↔
      A ∈ outsideSquarefreeIdeals (S ∪ primeSupport G) D ∧ N[A] ≤ b * (X / N[G]) := by
  obtain ⟨hGo, hGsq⟩ := Finset.mem_filter.mp hG
  obtain ⟨hGn, _, hGp⟩ := mem_outsideIdealsUpTo.mp hGo
  have hG0 : G ≠ 0 := hGsq.ne_zero
  have hGpos : 0 < N[G] := by exact_mod_cast (show 0 < G.absNorm by omega)
  have hmul : N[G * A] = N[G] * N[A] := by rw [map_mul, Nat.cast_mul]
  have hscale : N[A] ≤ b * (X / N[G]) ↔ N[G * A] ≤ b * X := by
    rw [← mul_div_assoc, le_div_iff₀ hGpos, hmul, mul_comm (N[A]) (N[G])]
  have hPow : ∀ P, P ∈ primeSupport G ↔ Prime P ∧ P ∣ G := by
    intro P
    exact Multiset.mem_toFinset.trans (mem_normalizedFactors_iff hG0)
  rw [mem_residualCols _ _ _ hG0]
  change G * A ∈ outsideColumns S D b X ↔ _
  simp only [outsideColumns, outsideColumnCap, max_eq_right hBX, Finset.mem_filter,
    outsideSquarefreeIdeals, mem_outsideIdealsUpTo, hscale]
  constructor
  · rintro ⟨⟨⟨hprod1, hproD, hproS⟩, hprosq⟩, hproX⟩
    have hAsq := hprosq.of_mul_right
    have hAn : 1 ≤ A.absNorm := by
      have := Nat.pos_of_ne_zero (fun h => hAsq.ne_zero (Ideal.absNorm_eq_zero_iff.mp h))
      omega
    have hAD : A.absNorm ≤ D := by
      rw [map_mul] at hproD
      exact (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hGn)).trans hproD
    refine ⟨⟨⟨hAn, hAD, ?_⟩, hAsq⟩, hproX⟩
    intro P hP hPA
    rcases Finset.mem_union.mp hP with hPS | hPG
    · exact hproS P hPS (hPA.trans (dvd_mul_left A G))
    · obtain ⟨hPrime, hdiv⟩ := (hPow P).mp hPG
      exact hPrime.not_isUnit ((squarefree_mul_iff.mp hprosq).1 hdiv hPA)
  · rintro ⟨⟨⟨hAn, _, hAS⟩, hAsq⟩, hNX⟩
    have hrel : IsRelPrime G A := (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hG0).mpr
      (fun P hPG hPA hP => hAS P (Finset.mem_union_right _ ((hPow P).mpr ⟨hP, hPG⟩)) hPA)
    refine ⟨⟨⟨?_, ?_, ?_⟩, squarefree_mul_iff.mpr ⟨hrel, hGsq, hAsq⟩⟩, hNX⟩
    · rw [map_mul]
      exact Nat.mul_pos (Nat.zero_lt_of_lt hGn) (Nat.zero_lt_of_lt hAn)
    · exact_mod_cast hNX.trans hD
    · intro P hPS hp
      exact ((hSp P hPS).dvd_mul.mp hp).elim (hGp P hPS)
        (hAS P (Finset.mem_union_left _ hPS))

theorem coprime_equal_ideals_eq_one {A B : Id} (hcop : IsCoprime A B) (heq : A = B) :
    A = 1 ∧ B = 1 := by
  subst B
  have h := hcop.sup_eq
  rw [sup_idem, ← Ideal.one_eq_top] at h
  exact ⟨h, h⟩

/-- If the parent ideal itself lies below the source support, the unique
equal coprime residual pair contributes zero. -/
theorem coefficient_at_small_common_zero (S : Finset Id) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (a X : ℝ) (hs : Function.support W ⊆ Set.Ici a)
    (G : Id) (hG : N[G] / X < a) :
    outsideCoefficient S Ψ m f W X G = 0 := by
  have hz : W (N[G] / X) = 0 := by by_contra h; exact (not_le_of_gt hG) (hs h)
  rw [outsideCoefficient, hz, mul_zero]

end

end GoldbachActualFarGramShift

#print axioms GoldbachActualFarGramShift.mem_residual_outside_columns_iff

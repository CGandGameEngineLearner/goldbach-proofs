import FourResidueSieve
import PopularSums
import SingularFactorMean

open Finset Conjectures.Cuts.ChenFourResidues Conjectures.Cuts.ChenSingularFactor

namespace GoldbachResearch.ChenDensity

/-- Both a summand and its translate by two avoid the sieve primes. -/
def roughBlock (U : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ p ∈ sievePrimes (Nat.nthRoot 4000 U), ¬ p ∣ x ∧ ¬ p ∣ x + 2

private theorem count_le_sifted (U n : ℕ) (A B : Finset ℕ)
    (hA : A ⊆ Icc 1 U) (ha : roughBlock U A) (hb : roughBlock U B) :
    representations A B n ≤ ((Icc 1 U).filter (fun x =>
      ∀ p ∈ sievePrimes (Nat.nthRoot 4000 U), (x : ZMod p) ∉ forbidden p n)).card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hpair, he⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hpair
    change x + y = n at he
    refine mem_filter.mpr ⟨hA hx, fun p hp => ?_⟩
    apply (natCast_notMem_iff p n x (by omega)).mpr
    obtain ⟨hx₁, hx₂⟩ := ha x hx p hp
    obtain ⟨hy₁, hy₂⟩ := hb y hy p hp
    simpa [show n - x = y by omega] using And.intro hx₁ (And.intro hx₂ (And.intro hy₁ hy₂))
  · rintro ⟨x, y⟩ hxy ⟨v, w⟩ hvw he
    have e₁ := (mem_filter.mp hxy).2
    have e₂ := (mem_filter.mp hvw).2
    change x + y = n at e₁
    change v + w = n at e₂
    change x = v at he
    exact Prod.ext he (by dsimp; omega)

/-- A bound for the singular-factor moment on the target set and the product
of the two block sizes suffice for positive-proportion coverage at scale N. -/
theorem popular_of_factor_moment (A B D : Finset ℕ) (U N : ℕ) (a C : ℝ)
    (hU : 3^4000 ≤ U) (hN : 0 < N) (ha : 0 < a) (hC : 0 < C)
    (hshort : A ⊆ Icc 1 U) (hra : roughBlock U A) (hrb : roughBlock U B)
    (hcard : D.card ≤ N) (h6 : ∀ n ∈ D, n % 6 = 4)
    (hadd : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ D)
    (hmass : a * N * ((U : ℝ) / (Real.log U)^4) ≤ (A.card : ℝ) * B.card)
    (hmoment : ∑ n ∈ D, (fullFactor n * fullFactor (n+2) * fullFactor (n+4))^2 ≤ C * N) :
    a^2 / (4*((163*8000^4)^2*C)) * N ≤
      ((D.filter (fun n => a * ((U : ℝ) / (Real.log U)^4) / 2 <
        (representations A B n : ℝ))).card : ℝ) := by
  classical
  let K : ℝ := 163 * 8000^4
  have hK : 0 < K := by norm_num [K]
  have htwo : 1 < U := (show 1 < 3^4000 by exact one_lt_pow₀ (by decide) (by decide)).trans_le hU
  have hlog : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast htwo)
  let L : ℝ := U / (Real.log U)^4
  have hL : 0 < L := div_pos (by exact_mod_cast (show 0 < U by omega)) (pow_pos hlog _)
  let F (n : ℕ) := fullFactor n * fullFactor (n+2) * fullFactor (n+4)
  have hub (n : ℕ) (hn : n ∈ D) : (representations A B n : ℝ) ≤ (K*L) * F n := by
    calc
      _ ≤ _ := Nat.cast_le.mpr (count_le_sifted U n A B hshort hra hrb)
      _ ≤ _ := four_form_power_cutoff (h6 n hn) hU
      _ = _ := by dsimp only [K, L, F, chenFactor, fullFactor]; ring
  apply popularAtScale D (fun n => (representations A B n : ℝ)) (by exact_mod_cast hN)
    hL ha (show 0 < K^2*C by positivity)
  · exact_mod_cast hcard
  · simpa only [← Nat.cast_sum, firstMoment A B D hadd, Nat.cast_mul] using hmass
  · calc
      ∑ n ∈ D, (representations A B n : ℝ)^2 ≤ ∑ n ∈ D, ((K*L) * F n)^2 :=
        sum_le_sum fun n hn => pow_le_pow_left₀ (Nat.cast_nonneg _) (hub n hn) 2
      _ = (K*L)^2 * ∑ n ∈ D, F n^2 := by simp only [mul_pow, mul_sum]
      _ ≤ (K*L)^2 * (C * N) := mul_le_mul_of_nonneg_left hmoment (sq_nonneg _)
      _ = _ := by ring

/-- Once the two block counts are known, every remaining sieve and moment
estimate needed for a positive proportion of popular sums is unconditional. -/
theorem popular_of_block_mass :
    ∃ b : ℝ, 0 < b ∧ ∀ (A B D : Finset ℕ) (U N : ℕ) (a : ℝ),
      3^4000 ≤ U → 0 < N → 0 < a →
      A ⊆ Icc 1 U → roughBlock U A → roughBlock U B →
      D ⊆ Ioc 0 N → (∀ n ∈ D, n % 6 = 4) →
      (∀ x ∈ A, ∀ y ∈ B, x + y ∈ D) →
      a * N * ((U : ℝ) / (Real.log U)^4) ≤ (A.card : ℝ) * B.card →
      a^2 / (4*b) * N ≤
        ((D.filter (fun n => a * ((U : ℝ) / (Real.log U)^4) / 2 <
          (representations A B n : ℝ))).card : ℝ) := by
  obtain ⟨C, hC, hm⟩ := shifted_product_second_moment
  refine ⟨(163*8000^4)^2 * C, by positivity, ?_⟩
  intro A B D U N a hU hN ha hshort hra hrb hD h6 hadd hmass
  apply popular_of_factor_moment A B D U N a C hU hN ha hC hshort hra hrb
    ((card_le_card hD).trans_eq (by simp)) h6 hadd hmass
  exact (sum_le_sum_of_subset_of_nonneg hD fun n _ _ => sq_nonneg _).trans (hm N)

end GoldbachResearch.ChenDensity

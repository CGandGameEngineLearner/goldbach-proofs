import Conjectures.TriangleLogSaving.Dy18.SelbergCoefficients

/-!
The rough sieve is the complementary part of a primorial sieve.
We use the Selberg estimates in Goldbach.BinaryShiftShortMixedEnergy,
adapted from SaladDay, CofactorTwoLinearSieve, revision 0cca1fc0 and
OpenAI, openai/math, revision 3344da59 (Apache-2.0).
-/

namespace TriangleDensity.Thin

open Finset Filter KcSieveInterior
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open OAI.Problem337
open SelbergOptimal
open scoped Classical
noncomputable section

namespace SelbergParts

/-- At target zero the two local roots coincide at every prime.
Consequently each squarefree modulus has density equal to its reciprocal. -/
private def unitSieve (P : ℕ) (hP : Squarefree P) : BoundingSieve :=
  GoldbachSelberg.sieve 0 P (dvd_zero 2) hP

private theorem unit_density {P : ℕ} (hP : Squarefree P) (d : ℕ)
    (hd : d ∈ (unitSieve P hP).prodPrimes.divisors) :
    (unitSieve P hP).nu d = 1 / (d : ℝ) := by
  have hsq := (unitSieve P hP).squarefree_of_mem_divisors_prodPrimes hd
  change goldbachSieveDensity 0 d = _
  rw [goldbachSieveDensity_apply, goldbachSieveRootCount_eq_two_pow 0 d hsq]
  simp

private def productBelow (x : ℕ) : ℝ := ∏ p ∈ x.primesLE, (1 - 1 / (p : ℝ))

private theorem local_pos {p : ℕ} (hp : p.Prime) : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
  rw [one_div]
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

private theorem product_pos (x : ℕ) : 0 < productBelow x :=
  prod_pos fun _ hp => local_pos (Nat.prime_of_mem_primesLE hp)

/-- All primes up to the roughness threshold occur in the multiplier density.
Additional factors can only decrease it. -/
private theorem density_le {N : ℕ} (hN : Dyadic N) :
    V2 zeta N 1 ≤ productBelow ⌊zz zeta N⌋₊ := by
  let S := (⌊zz zeta N⌋₊).primesLE
  let T := PA zeta N 1 ∪ N.primeFactors
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    by_cases hd : p ∣ N
    · have hN0 : N ≠ 0 := (Nat.cast_pos.mp hN.pos).ne'
      exact mem_union.mpr (.inr (Nat.mem_primeFactors.mpr ⟨hprime, hd, hN0⟩))
    · have h1 : ¬ p ∣ 1 := fun h => hprime.ne_one (Nat.dvd_one.mp h)
      exact mem_union.mpr (.inl (sieveP_mem_PA.mpr ⟨hle, hprime, h1, hd⟩))
  have hprod : (∏ q ∈ T, (1 - 1 / (q : ℝ))) = V2 zeta N 1 :=
    prod_union (disjoint_left.mpr fun q hq hqN =>
      (sieveM_mem_PA hq).2.2.1 (Nat.dvd_of_mem_primeFactors hqN))
  have hrest : (∏ q ∈ T \ S, (1 - 1 / (q : ℝ))) ≤ 1 := by
    refine prod_le_one₀ ?_ (fun q _ => sub_le_self _ (by positivity))
    intro q hq
    have hp : q.Prime := (mem_union.mp (mem_sdiff.mp hq).1).elim
      (fun h => (sieveM_mem_PA h).1) Nat.prime_of_mem_primeFactors
    exact (local_pos hp).le
  rw [← hprod, ← prod_sdiff hsub]
  exact mul_le_of_le_one_left (product_pos _).le hrest

/-- The unrestricted Selberg sum over the small part is the inverse
of precisely its finite Euler product. -/
private theorem small_sum {P x : ℕ} (hP : Squarefree P) (hd : primorial x ∣ P) :
    (∑ e ∈ (primorial x).divisors, (unitSieve P hP).selbergTerms e) =
      (productBelow x)⁻¹ := by
  let s := unitSieve P hP
  have hdiv : primorial x ∣ s.prodPrimes := hd
  change (∑ e ∈ (primorial x).divisors, s.selbergTerms e) = _
  rw [sum_selbergTerms_divisors s hdiv, BoundingSieve.selbergTerms_apply,
    mul_div_cancel_left₀ _ (s.nu_ne_zero hdiv), primeFactors_primorial, prod_inv_distrib]
  unfold productBelow
  refine congrArg (fun r : ℝ => r⁻¹) (prod_congr rfl ?_)
  intro p hp
  change 1 - goldbachSieveDensity 0 p = _
  rw [goldbachSieveDensity_prime 0 p (Nat.prime_of_mem_primesLE hp), ite_eq_left (dvd_zero p)]

/-- Decompose each divisor into small and rough parts, then drop the cutoff
on the small part while retaining the original cutoff on the rough part. -/
private theorem split_normalizer {P x : ℕ} (hP : Squarefree P) (hd : primorial x ∣ P) (z : ℕ) :
    normalizer (unitSieve P hP) z ≤ (productBelow x)⁻¹ *
      normalizer (unitSieve (P / primorial x)
        (hP.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))) z := by
  let s := unitSieve P hP
  let t := unitSieve (P / primorial x) (hP.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  have hdiv : primorial x ∣ s.prodPrimes := hd
  have hnorm : normalizer t z = ∑ d ∈ (s.prodPrimes / primorial x).divisors,
      if d ≤ z then s.selbergTerms d else 0 := by
    unfold normalizer
    refine sum_congr rfl fun d _ => ?_
    have hnu : t.nu = s.nu := rfl
    rw [BoundingSieve.selbergTerms_apply, BoundingSieve.selbergTerms_apply, hnu]
  change normalizer s z ≤ (productBelow x)⁻¹ * normalizer t z
  rw [normalizer_decompose s z hdiv, ← small_sum hP hd, hnorm, sum_mul]
  refine sum_le_sum fun e he => ?_
  rw [mul_sum]
  refine sum_le_sum fun d hd' => ?_
  by_cases hed : e * d ≤ z
  · have hdz : d ≤ z := (Nat.le_mul_of_pos_left d (Nat.pos_of_mem_divisors he)).trans hed
    rw [ite_eq_left hed, ite_eq_left hdz]
  · rw [ite_eq_right hed]
    have heP := (Nat.dvd_of_mem_divisors he).trans hdiv
    have hdP := (Nat.dvd_of_mem_divisors hd').trans (Nat.div_dvd_of_dvd hdiv)
    refine mul_nonneg (s.selbergTerms_pos heP).le ?_
    split
    · exact (s.selbergTerms_pos hdP).le
    · exact le_rfl

/-- The full primorial sieve retains at least half the Euler product
at level y to the eighth power. -/
private theorem full_lower {y : ℕ} (hy : 2 ≤ y) :
    Real.log ((y : ℝ) + 1) ≤ 2 * normalizer (unitSieve (primorial y) (squarefree_primorial y))
      (y ^ 8) := by
  have heuler : (∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) = CentralSelberg.mass 0 y := by
    unfold CentralSelberg.mass
    refine prod_congr rfl fun p hp => ?_
    have hprime := Nat.prime_of_mem_primesLE hp
    have hpos := local_pos hprime
    rw [one_div] at hpos
    rw [CentralSelberg.wgt, CentralSelberg.rho, goldbachSieveDensity_prime 0 p hprime,
      ite_eq_left (dvd_zero p), one_div]
    calc
      _ = ((1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [sub_add_cancel, one_mul]
      _ = _ := by rw [add_mul, mul_inv_cancel₀ hpos.ne']
  unfold unitSieve
  rw [GoldbachSelberg.normalizer_eq_denominator]
  exact ((CentralSelberg.harmonic_product y).trans_eq heuler).trans
    (CentralSelberg.retained 0 y (dvd_zero 2) hy)

/-- Cancel the entire small Euler product against the multiplier density. -/
private theorem rough_lower {N y : ℕ} (hN : Dyadic N) (hy : 2 ≤ y)
    (hlog : lg N ≤ 1000 * Real.log ((y : ℝ) + 1))
    (hd : primorial ⌊zz zeta N⌋₊ ∣ primorial y) :
    lg N * V2 zeta N 1 ≤ 2000 *
      normalizer (unitSieve (primorial y / primorial ⌊zz zeta N⌋₊)
        ((squarefree_primorial y).squarefree_of_dvd (Nat.div_dvd_of_dvd hd))) (y ^ 8) := by
  let x := ⌊zz zeta N⌋₊
  let s := unitSieve (primorial y) (squarefree_primorial y)
  let t := unitSieve (primorial y / primorial x)
    ((squarefree_primorial y).squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  have hfull : lg N ≤ 2000 * normalizer s (y ^ 8) := by
    have h := full_lower hy
    change Real.log ((y : ℝ) + 1) ≤ 2 * normalizer s (y ^ 8) at h
    linarith only [hlog, h]
  have hsplit : normalizer s (y ^ 8) ≤ (productBelow x)⁻¹ * normalizer t (y ^ 8) :=
    split_normalizer (squarefree_primorial y) hd _
  have hpos := product_pos x
  calc
    _ ≤ lg N * productBelow x := mul_le_mul_of_nonneg_left (density_le hN) hN.log_pos.le
    _ ≤ 2000 * ((productBelow x)⁻¹ * normalizer t (y ^ 8)) * productBelow x :=
      mul_le_mul_of_nonneg_right (hfull.trans (mul_le_mul_of_nonneg_left hsplit (by norm_num))) hpos.le
    _ = 2000 * normalizer t (y ^ 8) := by
      rw [mul_assoc, mul_comm (productBelow x)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

private theorem rough_factors {N y : ℕ} (hd : primorial ⌊zz zeta N⌋₊ ∣ primorial y)
    (p : ℕ) (hp : p ∈ (primorial y / primorial ⌊zz zeta N⌋₊).primeFactors) :
    zz zeta N < (p : ℝ) := by
  let x := ⌊zz zeta N⌋₊
  have hcop : (primorial x).Coprime (primorial y / primorial x) :=
    coprime_complement (unitSieve (primorial y) (squarefree_primorial y)) hd
  by_contra! hsmall
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hlo : p ∈ (primorial x).primeFactors := by
    rw [primeFactors_primorial]
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hsmall, hprime⟩
  exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt (Nat.dvd_of_mem_primeFactors hlo)
    (Nat.dvd_of_mem_primeFactors hp) hcop

private theorem level_size {N y : ℕ} (hN : Dyadic N)
    (hy : (y : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ)) :
    (((y ^ 8) ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
  rw [← pow_mul, Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg y) hy (8 * 2)).trans ?_
  rw [← Real.rpow_mul_natCast hN.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le hN.one_le (by norm_num)

end SelbergParts

open SelbergParts

theorem selberg_input : SelbergInput := by
  have hylarge : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  refine ⟨2000, by norm_num, ?_⟩
  filter_upwards [hylarge, rough_small (by norm_num : (0 : ℝ) < 1 / 1000), root_lt_window]
    with N hylarge' hcut hwin
  intro hN
  let y := ⌊(N : ℝ) ^ (1 / 1000 : ℝ)⌋₊
  let x := ⌊zz zeta N⌋₊
  have hy : 2 ≤ y := Nat.le_floor (by simpa using hylarge')
  have hxy : x ≤ y := Nat.floor_mono hcut
  have hd : primorial x ∣ primorial y := primorial_dvd_primorial hxy
  have hsq := (squarefree_primorial y).squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
  have hz : 1 ≤ y ^ 8 := one_le_pow₀ (by omega)
  have hsize : (y : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hlog : lg N ≤ 1000 * Real.log ((y : ℝ) + 1) := by
    have hfloor : (N : ℝ) ^ (1 / 1000 : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN.pos _) hfloor.le
    rw [Real.log_rpow hN.pos] at h
    unfold lg
    linarith only [h]
  exact finite_bound (unitSieve (primorial y / primorial x) hsq) hN hz (level_size hN hsize)
    hwin (rough_factors (N := N) hd) (unit_density hsq) (rough_lower hN hy hlog hd)

end
end TriangleDensity.Thin

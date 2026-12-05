import Mathlib

import Conjectures.Goldbach.FiniteWeightedSieveRemoveUnit
import Conjectures.Goldbach.FiniteWeightedSieveFactorCap

open scoped BigOperators

set_option autoImplicit false

/-!
The implication from the counting margin to the weighted sum is one direction of
`finite_weighted_sieve_two_factor_iff_count_margin`. The bound on the actual
divisibility counts over the range in FR-9018 is a separate mathematical input.
-/

def W (z y s : ℕ) : ℤ :=
  let P := (Finset.Ico z y).filter Nat.Prime
  (2 : ℤ) - ((P.filter (fun q => q ∣ s)).card : ℤ)
    - ((P.filter (fun q => q ^ 2 ∣ s)).card : ℤ)

def A (n z : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p =>
    p.Prime ∧ ¬ (p ∣ n) ∧
    ((Finset.Ico 2 z).filter (fun q => Nat.Prime q ∧ q ∣ n - p)) = ∅)

/-- The primes in the sieve after excluding remainders below two. -/
def dstarSifted (n z : ℕ) : Finset ℕ :=
  (A n z).filter (fun p => 2 ≤ n - p)

private lemma dstar_sifted_eq_filter_minFac (n z : ℕ) :
    dstarSifted n z =
      ((n - 2).primesLE.filter (fun p => ¬p ∣ n)).filter
        (fun p => z ≤ (n - p).minFac) := by
  ext p
  simp only [dstarSifted, A, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpn, hp, hcop, hsmall⟩, hr⟩
    refine ⟨⟨⟨by omega, hp⟩, hcop⟩, ?_⟩
    by_contra! hbad
    have hprime : Nat.Prime (n - p).minFac := Nat.minFac_prime (by omega)
    have hmem : (n - p).minFac ∈ (Finset.Ico 2 z).filter
        (fun q => Nat.Prime q ∧ q ∣ n - p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hprime.two_le, hbad⟩,
        hprime, Nat.minFac_dvd _⟩
    rw [hsmall] at hmem
    simp at hmem
  · rintro ⟨⟨⟨hpn', hp⟩, hcop⟩, hmin⟩
    have hp2 := hp.two_le
    refine ⟨⟨by omega, hp, hcop, ?_⟩, by omega⟩
    ext q
    constructor
    · intro hq
      obtain ⟨hqIco, hqprime, hqdvd⟩ := Finset.mem_filter.mp hq
      have hlt := (Finset.mem_Ico.mp hqIco).2
      have hle : (n - p).minFac ≤ q := Nat.minFac_le_of_dvd hqprime.two_le hqdvd
      exact ((not_lt_of_ge (hmin.trans hle)) hlt).elim
    · simp

/-- Buchstab's identity for the cardinalities of the shifted-prime sieve. -/
lemma dstar_buchstab_card (n w z₀ : ℕ) (hw : w ≤ z₀) :
    (dstarSifted n w).card = (dstarSifted n z₀).card +
      ∑ q ∈ (Finset.Ico w z₀).filter Nat.Prime,
        ((dstarSifted n q).filter (fun p => q ∣ n - p)).card := by
  let S := dstarSifted n w
  let R := S.filter (fun p => (n - p).minFac < z₀)
  let Q := (Finset.Ico w z₀).filter Nat.Prime
  have hmap : Set.MapsTo (fun p => (n - p).minFac) (↑R : Set ℕ) (↑Q : Set ℕ) := by
    intro p hp
    obtain ⟨hpS, hpR⟩ := Finset.mem_filter.mp (show p ∈ R from hp)
    have hp2 := (Finset.mem_filter.mp hpS).2
    rw [show S = dstarSifted n w from rfl, dstar_sifted_eq_filter_minFac] at hpS
    have hmin := (Finset.mem_filter.mp hpS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmin, hpR⟩,
      Nat.minFac_prime (by omega)⟩
  have hremain : S.filter (fun p => ¬ (n - p).minFac < z₀) = dstarSifted n z₀ := by
    unfold S
    rw [dstar_sifted_eq_filter_minFac n w, dstar_sifted_eq_filter_minFac n z₀]
    ext p
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hw.trans h.2⟩, h.2⟩⟩
  have hsplit : R.card + (dstarSifted n z₀).card = S.card := by
    rw [← hremain]
    exact Finset.card_filter_add_card_filter_not (s := S) (fun p => (n - p).minFac < z₀)
  have hfiber (q : ℕ) (hq : q ∈ Q) :
      R.filter (fun p => (n - p).minFac = q) =
        (dstarSifted n q).filter (fun p => q ∣ n - p) := by
    obtain ⟨hqIco, hqprime⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ico.mp hqIco
    ext p
    simp only [R, S, dstar_sifted_eq_filter_minFac, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hp, _⟩, _⟩, hqeq⟩
      refine ⟨⟨hp, hqeq.ge⟩, ?_⟩
      rw [← hqeq]
      exact Nat.minFac_dvd _
    · rintro ⟨⟨hp, hmin⟩, hdiv⟩
      have hEq : (n - p).minFac = q :=
        (Nat.minFac_le_of_dvd hqprime.two_le hdiv).antisymm hmin
      exact ⟨⟨⟨hp, hqlo.trans hmin⟩, hEq.trans_lt hqhi⟩, hEq⟩
  calc
    (dstarSifted n w).card = (dstarSifted n z₀).card + R.card := by
      rw [add_comm]
      exact hsplit.symm
    _ = _ := by
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      congr 1
      exact Finset.sum_congr rfl (fun q hq => congrArg Finset.card (hfiber q hq))

-- BEGIN Dstar lower sieve
/-- An intermediate cutoff with fourth power at most the effective lower-sieve level. -/
def dstarIntermediateCutoff (D : ℕ) : ℕ :=
  min 2999999 (Nat.sqrt (Nat.sqrt D))

lemma dstar_intermediate_cutoff_spec (D : ℕ) (hD : 16 ≤ D) :
    2 ≤ dstarIntermediateCutoff D ∧
      dstarIntermediateCutoff D < 3000000 ∧
      (dstarIntermediateCutoff D) ^ 4 ≤ D := by
  have hroot : 2 ≤ Nat.sqrt (Nat.sqrt D) := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    exact hD
  have hw : dstarIntermediateCutoff D ≤ Nat.sqrt (Nat.sqrt D) := min_le_right _ _
  refine ⟨le_min (by decide) hroot, (min_le_left _ _).trans_lt (by decide), ?_⟩
  calc
    (dstarIntermediateCutoff D) ^ 4 = ((dstarIntermediateCutoff D) ^ 2) ^ 2 := by
      rw [← pow_mul]
    _ ≤ (Nat.sqrt D) ^ 2 := by
      apply Nat.pow_le_pow_left _ 2
      exact (Nat.pow_le_pow_left hw 2).trans
        (by simpa only [pow_two] using Nat.sqrt_le (Nat.sqrt D))
    _ ≤ D := by simpa only [pow_two] using Nat.sqrt_le D

/-- Prime candidates before sifting, with the unit remainder already excluded. -/
def dstarSieveBase (n : ℕ) : Finset ℕ :=
  (n - 2).primesLE.filter (fun p => ¬p ∣ n)

private def dstarSievePrimes (n w : ℕ) : Finset ℕ :=
  ((Finset.Ico 2 w).filter Nat.Prime).filter (fun q => ¬q ∣ n)

private lemma dstar_mem_sievePrimes {n w q : ℕ} :
    q ∈ dstarSievePrimes n w ↔ q.Prime ∧ q < w ∧ ¬q ∣ n := by
  simp only [dstarSievePrimes, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun ⟨⟨⟨_, hlt⟩, hp⟩, hnd⟩ => ⟨hp, hlt, hnd⟩,
    fun ⟨hp, hlt, hnd⟩ => ⟨⟨⟨hp.two_le, hlt⟩, hp⟩, hnd⟩⟩

private def dstarSieveProduct (n w : ℕ) : ℕ :=
  ∏ q ∈ dstarSievePrimes n w, q

private noncomputable def dstarInverseTotient : ArithmeticFunction ℝ where
  toFun d := (d.totient : ℝ)⁻¹
  map_zero' := by simp

/-- The shifted-prime sequence with the reciprocal totient as local density. -/
noncomputable def dstarBoundingSieve (n w : ℕ) (h30 : 30 ∣ n) : BoundingSieve where
  support := (dstarSieveBase n).image (fun p => n - p)
  prodPrimes := dstarSieveProduct n w
  prodPrimes_squarefree := by
    unfold dstarSieveProduct
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (dstar_mem_sievePrimes.mp ha).1
          (dstar_mem_sievePrimes.mp hb).1).mpr hab)
    · intro q hq
      exact ((dstar_mem_sievePrimes.mp hq).1).prime.squarefree
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (dstarSieveBase n).card
  nu := dstarInverseTotient
  nu_mult := by
    refine ⟨by norm_num [dstarInverseTotient], ?_⟩
    intro a b hab
    change (((a * b).totient : ℕ) : ℝ)⁻¹ =
      (a.totient : ℝ)⁻¹ * (b.totient : ℝ)⁻¹
    rw [Nat.totient_mul hab, Nat.cast_mul, mul_inv]
  nu_pos_of_prime := by
    intro q hq _
    change 0 < (q.totient : ℝ)⁻¹
    apply inv_pos.mpr
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  nu_lt_one_of_prime := by
    intro q hq hprod
    have hmem : q ∈ dstarSievePrimes n w := by
      by_contra hm
      have hcop : q.Coprime (dstarSieveProduct n w) := by
        unfold dstarSieveProduct
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        apply (Nat.coprime_primes hq (dstar_mem_sievePrimes.mp hr).1).mpr
        intro heq
        exact hm (heq.symm ▸ hr)
      exact (hq.coprime_iff_not_dvd.mp hcop) hprod
    have hnq : ¬q ∣ n := (dstar_mem_sievePrimes.mp hmem).2.2
    have h2 : 2 ∣ n := (by decide : 2 ∣ (30 : ℕ)).trans h30
    have hne : q ≠ 2 := fun h => hnq (h.symm ▸ h2)
    have hq3 : 2 < q := lt_of_le_of_ne hq.two_le hne.symm
    have hφ : 1 < q.totient := by rw [Nat.totient_prime hq]; omega
    change (q.totient : ℝ)⁻¹ < 1
    have hφR : (1 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hφ
    exact (inv_lt_one₀ (zero_lt_one.trans hφR)).mpr hφR

private lemma dstar_sifted_eq_filter_coprime (n w : ℕ) :
    dstarSifted n w = (dstarSieveBase n).filter
      (fun p => (dstarSieveProduct n w).Coprime (n - p)) := by
  ext p
  simp only [dstarSifted, A, dstarSieveBase, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, hp, hnd, hsmall⟩, hr⟩
    refine ⟨⟨⟨by omega, hp⟩, hnd⟩, ?_⟩
    unfold dstarSieveProduct
    refine Nat.coprime_prod_left_iff.mpr ?_
    intro q hq
    obtain ⟨hqPrime, hqw, _⟩ := dstar_mem_sievePrimes.mp hq
    refine hqPrime.coprime_iff_not_dvd.mpr ?_
    intro hdiv
    exact Finset.filter_eq_empty_iff.mp hsmall
      (Finset.mem_Ico.mpr ⟨hqPrime.two_le, hqw⟩) ⟨hqPrime, hdiv⟩
  · rintro ⟨⟨⟨hpn2, hp⟩, hnd⟩, hcop⟩
    have hp2 := hp.two_le
    have hpn : p ≤ n := by omega
    refine ⟨⟨hpn, hp, hnd, ?_⟩, by omega⟩
    apply Finset.filter_eq_empty_iff.mpr
    intro q hq ⟨hqPrime, hdiv⟩
    have hqn : ¬q ∣ n := by
      intro hqn
      have hqp : q ∣ p := by
        simpa only [Nat.sub_sub_self hpn] using Nat.dvd_sub hqn hdiv
      rcases (Nat.dvd_prime hp).mp hqp with heq | heq
      · exact hqPrime.ne_one heq
      · exact hnd (heq ▸ hqn)
    have hmem : q ∈ dstarSievePrimes n w :=
      dstar_mem_sievePrimes.mpr ⟨hqPrime, (Finset.mem_Ico.mp hq).2, hqn⟩
    exact (hqPrime.coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp hcop q hmem)) hdiv

/-- At cutoff seven the sieve removes no additional prime candidates when thirty divides n. -/
lemma dstar_sifted_seven_eq_base (n : ℕ) (h30 : 30 ∣ n) :
    dstarSifted n 7 = dstarSieveBase n := by
  have hsmall : ∀ q ∈ (Finset.Ico 2 7).filter Nat.Prime, q ∣ (30 : ℕ) := by decide
  have hP : dstarSievePrimes n 7 = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro q hq hnd
    exact hnd ((hsmall q hq).trans h30)
  rw [dstar_sifted_eq_filter_coprime]
  simp [dstarSieveProduct, hP]

private lemma dstar_sieve_base_le {n p : ℕ} (hp : p ∈ dstarSieveBase n) : p ≤ n :=
  ((Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1).trans (Nat.sub_le _ _)

private lemma dstar_sub_injOn (n : ℕ) :
    Set.InjOn (fun p => n - p) (↑(dstarSieveBase n) : Set ℕ) := by
  intro p hp q hq heq
  have hpn := dstar_sieve_base_le (show p ∈ dstarSieveBase n from hp)
  have hqn := dstar_sieve_base_le (show q ∈ dstarSieveBase n from hq)
  change n - p = n - q at heq
  omega

lemma dstar_boundingSieve_siftedSum (n w : ℕ) (h30 : 30 ∣ n) :
    (dstarBoundingSieve n w h30).siftedSum = ((dstarSifted n w).card : ℝ) := by
  rw [dstar_sifted_eq_filter_coprime]
  change (∑ m ∈ (dstarSieveBase n).image (fun p => n - p),
    if (dstarSieveProduct n w).Coprime m then (1 : ℝ) else 0) = _
  rw [Finset.sum_image (dstar_sub_injOn n), Finset.sum_boole]

lemma dstar_boundingSieve_multSum (n w d : ℕ) (h30 : 30 ∣ n) :
    (dstarBoundingSieve n w h30).multSum d =
      (((dstarSieveBase n).filter (fun p => p ≡ n [MOD d])).card : ℝ) := by
  change (∑ m ∈ (dstarSieveBase n).image (fun p => n - p),
    if d ∣ m then (1 : ℝ) else 0) = _
  rw [Finset.sum_image (dstar_sub_injOn n), Finset.sum_boole]
  have hfilter :
      (dstarSieveBase n).filter (fun p => d ∣ n - p) =
        (dstarSieveBase n).filter (fun p => p ≡ n [MOD d]) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (fun hp => (Nat.modEq_iff_dvd' (dstar_sieve_base_le hp)).symm)
  rw [hfilter]

lemma dstar_boundingSieve_rem (n w d : ℕ) (h30 : 30 ∣ n) :
    (dstarBoundingSieve n w h30).rem d =
      (((dstarSieveBase n).filter (fun p => p ≡ n [MOD d])).card : ℝ) -
        ((dstarSieveBase n).card : ℝ) / (d.totient : ℝ) := by
  unfold BoundingSieve.rem
  rw [dstar_boundingSieve_multSum]
  change _ - (d.totient : ℝ)⁻¹ * ((dstarSieveBase n).card : ℝ) =
    _ - ((dstarSieveBase n).card : ℝ) / (d.totient : ℝ)
  rw [div_eq_mul_inv, mul_comm (d.totient : ℝ)⁻¹]

private lemma dstar_mainSum_sub_errSum_le_siftedSum
    (s : BoundingSieve) (weight : ℕ → ℝ)
    (hlower : ∀ m : ℕ, m ∣ s.prodPrimes → (∑ d ∈ m.divisors, weight d) ≤ if m = 1 then 1 else 0) :
    s.totalMass * s.mainSum weight - s.errSum weight ≤ s.siftedSum := by
  have herr : -s.errSum weight ≤
      ∑ d ∈ s.prodPrimes.divisors, weight d * s.rem d := by
    rw [BoundingSieve.errSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun d _ => by rw [← abs_mul]; exact neg_abs_le _)
  calc
    s.totalMass * s.mainSum weight - s.errSum weight
      ≤ s.totalMass * s.mainSum weight +
          ∑ d ∈ s.prodPrimes.divisors, weight d * s.rem d := by
        rw [sub_eq_add_neg]
        exact add_le_add_right herr _
    _ = ∑ d ∈ s.prodPrimes.divisors, weight d * s.multSum d := by
      symm
      rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [BoundingSieve.multSum_eq_main_err]
      ring
    _ = ∑ m ∈ s.support, s.weights m *
          ∑ d ∈ (s.prodPrimes.gcd m).divisors, weight d := by
      symm
      calc
        _ = ∑ m ∈ s.support, ∑ d ∈ s.prodPrimes.divisors,
            if d ∣ m then s.weights m * weight d else 0 := by
          simp_rw [Finset.mul_sum, ← Finset.sum_filter]
          congr with m
          congr
          rw [← Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero
            (Nat.gcd_dvd_left _ _)]
          ext d
          simp +contextual [Nat.dvd_gcd_iff]
        _ = _ := by
          rw [Finset.sum_comm]
          simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]
    _ ≤ s.siftedSum := by
      rw [BoundingSieve.siftedSum_eq_sum_support_mul_ite]
      exact Finset.sum_le_sum (fun m _ =>
        mul_le_mul_of_nonneg_left (hlower _ (Nat.gcd_dvd_left _ _)) (s.weights_nonneg m))

/-- A lower bound for the actual candidate set from valid lower-sieve weights.
`hlower` certifies the pointwise minorant. `hmain` and `herr` bound its main term and error. -/
lemma dstar_sifted_card_ge_of_lower_weights (n w : ℕ) (h30 : 30 ∣ n)
    (weight : ℕ → ℝ) {M E : ℝ}
    (hlower : ∀ m : ℕ, m ∣ (dstarBoundingSieve n w h30).prodPrimes →
      (∑ d ∈ m.divisors, weight d) ≤ if m = 1 then 1 else 0)
    (hmain : M ≤ (dstarBoundingSieve n w h30).mainSum weight)
    (herr : (dstarBoundingSieve n w h30).errSum weight ≤ E) :
    ((dstarSieveBase n).card : ℝ) * M - E ≤ ((dstarSifted n w).card : ℝ) := by
  let s := dstarBoundingSieve n w h30
  have hmass : (0 : ℝ) ≤ s.totalMass := by
    change 0 ≤ ((dstarSieveBase n).card : ℝ)
    positivity
  rw [← dstar_boundingSieve_siftedSum n w h30]
  change s.totalMass * M - E ≤ s.siftedSum
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hmain hmass) herr).trans
    (dstar_mainSum_sub_errSum_le_siftedSum s weight hlower)
-- END Dstar lower sieve

-- BEGIN Dstar explicit lower bound
/-- Odd zero-based indices are even positions in a decreasing list of primes. -/
def dstarRosserEvenPrefixes (D : ℕ) (ps : List ℕ) : Prop :=
  ∀ i : Fin ps.length, i.val % 2 = 1 →
    (ps.take i.val).prod * (ps.get i)^3 < D

instance (D : ℕ) (ps : List ℕ) : Decidable (dstarRosserEvenPrefixes D ps) := by
  unfold dstarRosserEvenPrefixes
  infer_instance

/-- Rosser lower weights with beta equal to two. -/
noncomputable def dstarRosserLowerWeight (D d : ℕ) : ℝ :=
  if d < D ∧ dstarRosserEvenPrefixes D (d.primeFactors.sort (· ≥ ·)) then
    (ArithmeticFunction.moebius d : ℝ)
  else 0

private def dstarPrimes16 : Finset ℕ := {7, 11, 13}

private def dstarModuli16 : Finset ℕ := {1, 7, 11, 13, 77, 91, 143, 1001}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma dstar_divisors_1001 : (1001 : ℕ).divisors = dstarModuli16 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma dstar_primeFactors_1001 : (1001 : ℕ).primeFactors = dstarPrimes16 := by
  rw [Nat.primeFactors_eq_to_filter_divisors_prime, dstar_divisors_1001]
  decide

private lemma dstar_prodPrimes16_dvd (n : ℕ) (h30 : 30 ∣ n) :
    (dstarBoundingSieve n 16 h30).prodPrimes ∣ 1001 := by
  have hsmall : ((Finset.Ico 2 16).filter Nat.Prime).filter
      (fun q => ¬q ∣ (30 : ℕ)) = dstarPrimes16 := by decide
  have hsub : dstarSievePrimes n 16 ⊆ dstarPrimes16 := by
    intro q hq
    obtain ⟨hp, hq16, hnd⟩ := dstar_mem_sievePrimes.mp hq
    rw [← hsmall]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hp.two_le, hq16⟩, hp⟩, fun hq30 => hnd (hq30.trans h30)⟩
  change (∏ q ∈ dstarSievePrimes n 16, q) ∣ 1001
  have hprod : (∏ q ∈ dstarPrimes16, q) = 1001 := by decide
  rw [← hprod]
  exact Finset.prod_dvd_prod_of_subset _ _ id hsub

/-- At this cutoff every divisor of the sieve product passes the prefix tests. -/
lemma dstar_rosser16_eq_moebius {d : ℕ} (hd : d ∣ 1001) :
    dstarRosserLowerWeight (16^4) d = (ArithmeticFunction.moebius d : ℝ) := by
  let ps := d.primeFactors.sort (· ≥ ·)
  have hsub : d.primeFactors ⊆ dstarPrimes16 := by
    rw [← dstar_primeFactors_1001]
    exact Nat.primeFactors_mono hd (by decide)
  have hlen : ps.length ≤ 3 := by
    dsimp only [ps]
    rw [Finset.length_sort]
    exact (Finset.card_le_card hsub).trans (by decide)
  have hbound : ∀ q ∈ ps, q ≤ 13 := by
    intro q hq
    have hmem : q ∈ d.primeFactors := by simpa [ps] using hq
    have hsmall : ∀ p ∈ dstarPrimes16, p ≤ 13 := by decide
    exact hsmall q (hsub hmem)
  have htest : dstarRosserEvenPrefixes (16^4) ps := by
    intro i hi
    have hi_lt := i.isLt
    have hi1 : i.val = 1 := by omega
    have hpre : (ps.take i.val).prod ≤ 13 := by
      rw [hi1]
      have hprefix (qs : List ℕ) (hq : ∀ p ∈ qs, p ≤ 13) :
          (qs.take 1).prod ≤ 13 := by
        cases qs with
        | nil => decide
        | cons p qs => simpa using hq p (by simp)
      exact hprefix ps hbound
    have hp : ps.get i ≤ 13 := hbound _ (List.get_mem _ _)
    exact (Nat.mul_le_mul hpre (Nat.pow_le_pow_left hp 3)).trans_lt (by decide)
  have hdsmall : d < 16^4 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  have hg : d < 16^4 ∧ dstarRosserEvenPrefixes (16^4) (d.primeFactors.sort (· ≥ ·)) :=
    ⟨hdsmall, htest⟩
  rw [dstarRosserLowerWeight, ite_eq_left hg]



lemma dstar_rosser16_pointwise (n : ℕ) (h30 : 30 ∣ n) :
    ∀ m : ℕ, m ∣ (dstarBoundingSieve n 16 h30).prodPrimes →
      (∑ d ∈ m.divisors, dstarRosserLowerWeight (16^4) d) ≤ if m = 1 then 1 else 0 := by
  intro m hm
  calc
    _ = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      exact Finset.sum_congr rfl (fun d hd => dstar_rosser16_eq_moebius
        ((Nat.dvd_of_mem_divisors hd).trans (hm.trans (dstar_prodPrimes16_dvd n h30))))
    _ = if m = 1 then 1 else 0 := by
      have hz : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) =
          if m = 1 then (1 : ℤ) else 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply]
      by_cases hm1 : m = 1
      · simp [hm1]
      · rw [ite_eq_right hm1]
        exact_mod_cast (by simpa [hm1] using hz)
    _ ≤ _ := le_rfl

lemma dstar_main16_ge (n : ℕ) (h30 : 30 ∣ n) :
    (11/16 : ℝ) ≤ (dstarBoundingSieve n 16 h30).mainSum
      (dstarRosserLowerWeight (16^4)) := by
  let s := dstarBoundingSieve n 16 h30
  have hsub : s.prodPrimes.primeFactors ⊆ dstarPrimes16 := by
    rw [← dstar_primeFactors_1001]
    exact Nat.primeFactors_mono (dstar_prodPrimes16_dvd n h30) (by decide)
  have hφ7 : (7 : ℕ).totient = 6 := by decide
  have hφ11 : (11 : ℕ).totient = 10 := by decide
  have hφ13 : (13 : ℕ).totient = 12 := by decide
  change (11/16 : ℝ) ≤ s.mainSum (dstarRosserLowerWeight (16^4))
  calc
    (11/16 : ℝ) = ∏ q ∈ dstarPrimes16, (1 - s.nu q) := by
      change _ = ∏ q ∈ dstarPrimes16, (1 - (q.totient : ℝ)⁻¹)
      norm_num [dstarPrimes16, Finset.prod_insert, hφ7, hφ11, hφ13]
    _ ≤ ∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q) := by
      refine Finset.prod_le_prod_of_subset_of_le_one₀ hsub ?_ ?_
      · intro q hq
        change 0 ≤ 1 - (q.totient : ℝ)⁻¹
        have hnat : 1 ≤ q.totient := by
          have : ∀ p ∈ dstarPrimes16, 1 ≤ p.totient := by decide
          exact this q hq
        have hreal : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hnat
        have hinv : (q.totient : ℝ)⁻¹ ≤ (1 : ℝ)⁻¹ :=
          (inv_le_inv₀ (zero_lt_one.trans_le hreal) zero_lt_one).mpr hreal
        simpa only [sub_nonneg, inv_one] using hinv
      · intro q _ _
        change 1 - (q.totient : ℝ)⁻¹ ≤ 1
        exact sub_le_self _ (by positivity)
    _ = s.mainSum (dstarRosserLowerWeight (16^4)) := by
      rw [s.nu_mult.prodPrimeFactors_one_sub s.nu s.prodPrimes_ne_zero, BoundingSieve.mainSum]
      exact Finset.sum_congr rfl (fun d hd =>
        congrArg (fun r : ℝ => r * s.nu d)
          (dstar_rosser16_eq_moebius ((Nat.dvd_of_mem_divisors hd).trans
            (dstar_prodPrimes16_dvd n h30))).symm)

private lemma dstar_coprime_sieve_product (n w : ℕ) :
    (dstarSieveProduct n w).Coprime n := by
  unfold dstarSieveProduct
  refine Nat.coprime_prod_left_iff.mpr (fun q hq => ?_)
  have hp := dstar_mem_sievePrimes.mp hq
  exact hp.1.coprime_iff_not_dvd.mpr hp.2.2

/-- The scale in the explicit prime-counting estimates. -/
noncomputable def dstarLogScale (x : ℕ) : ℝ :=
  (x : ℝ) / (Real.log (x : ℝ))^2

/-- The two explicit Bennett–Martin–O'Bryant–Rechnitzer bounds used at cutoff sixteen.
The common center is the logarithmic integral in their Theorem 1.3 and (1.15). -/
def dstarBMORInput16 (x : ℕ) : Prop :=
  ∃ center : ℝ,
    |(x.primesLE.card : ℝ) - center| ≤ (67/80000 : ℝ) * dstarLogScale x ∧
    ∀ d a : ℕ, d ∣ 1001 → d ≠ 1 → d.Coprime a →
      |((x.primesLE.filter (fun p => p ≡ a [MOD d])).card : ℝ) -
        center / (d.totient : ℝ)| ≤ dstarLogScale x / 840

/-- An explicit upper bound for the total weighted remainder at cutoff sixteen. -/
noncomputable def dstarError16 (n : ℕ) : ℝ :=
  dstarLogScale (n - 2) / 100 + 448

private lemma dstar_card_excluded_primes_le (n : ℕ) (hn : 0 < n)
    (hhi : n < 2^65) :
    ((n - 2).primesLE.filter (fun p => p ∣ n)).card ≤ 64 := by
  have hprod : 2 ^ n.primeFactors.card ≤ n := calc
    _ = ∏ p ∈ n.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := by
      exact Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hcard : n.primeFactors.card ≤ 64 := by
    by_contra! hc
    have hp : (2 : ℕ)^65 ≤ 2^n.primeFactors.card :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_le_of_gt hhi) (hp.trans hprod)
  refine (Finset.card_le_card (show (n - 2).primesLE.filter (fun p => p ∣ n) ⊆
    n.primeFactors from ?_)).trans hcard
  intro p hp
  obtain ⟨hprime, hdiv⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hprime).2, hdiv, hn.ne'⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma dstar_totient16_ge {d : ℕ} (hd : d ∣ 1001) (hd1 : d ≠ 1) :
    6 ≤ d.totient := by
  have hmem : d ∈ dstarModuli16 := by
    rw [← dstar_divisors_1001]
    exact Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have htable : ∀ e ∈ dstarModuli16, e ≠ 1 → 6 ≤ e.totient := by decide
  exact htable d hmem hd1

private lemma dstar_prime_count_gap_le_of_center
    (A X phi center a b : ℝ) (hphi : 0 < phi)
    (hA : |A - center / phi| ≤ a) (hX : |X - center| ≤ b) :
    |A - X / phi| ≤ a + b / phi := by
  have hsplit : A - X / phi = (A - center / phi) + (center - X) / phi := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add hA ?_)
  rw [abs_div, abs_of_pos hphi, abs_sub_comm center]
  exact div_le_div_of_nonneg_right hX hphi.le

private lemma dstar_rem_abs_le_add_excluded (n w d : ℕ) (hn : 0 < n)
    (hhi : n < 2^65) (h30 : 30 ∣ n) (hphi : (1 : ℝ) ≤ (d.totient : ℝ))
    {E : ℝ}
    (hgap : |(((n - 2).primesLE.filter (fun p => p ≡ n [MOD d])).card : ℝ) -
      ((n - 2).primesLE.card : ℝ) / (d.totient : ℝ)| ≤ E) :
    |(dstarBoundingSieve n w h30).rem d| ≤ E + 64 := by
  let T := (n - 2).primesLE
  let B := dstarSieveBase n
  let C := T.filter (fun p => p ∣ n)
  let Td := T.filter (fun p => p ≡ n [MOD d])
  let Bd := B.filter (fun p => p ≡ n [MOD d])
  let Cd := Td.filter (fun p => p ∣ n)
  let phi : ℝ := d.totient
  have hphiPos : 0 < phi := zero_lt_one.trans_le hphi
  have hpartition : (B.card : ℝ) + (C.card : ℝ) = (T.card : ℝ) := by
    have h : B.card + C.card = T.card := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not (s := T) (fun p => p ∣ n)
    exact_mod_cast h
  have hfilter : Td.filter (fun p => ¬p ∣ n) = Bd :=
    Finset.filter_comm (fun p => p ≡ n [MOD d]) (fun p => ¬p ∣ n) T
  have hpartClass : (Bd.card : ℝ) + (Cd.card : ℝ) = (Td.card : ℝ) := by
    have h : Bd.card + Cd.card = Td.card := by
      rw [← hfilter, add_comm]
      exact Finset.card_filter_add_card_filter_not (s := Td) (fun p => p ∣ n)
    exact_mod_cast h
  have hcorrection : |(C.card : ℝ) / phi - (Cd.card : ℝ)| ≤ C.card := by
    have hC : (0 : ℝ) ≤ C.card := by positivity
    have hCd : (Cd.card : ℝ) ≤ C.card := by
      have hsub : Cd ⊆ C := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpTd, hdiv⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpTd).1, hdiv⟩
      exact_mod_cast Finset.card_le_card hsub
    have hCd0 : (0 : ℝ) ≤ Cd.card := by positivity
    have hRatio0 : 0 ≤ (C.card : ℝ) / phi := div_nonneg hC hphiPos.le
    have hRatio : (C.card : ℝ) / phi ≤ C.card := div_le_self hC (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC64 : (C.card : ℝ) ≤ 64 := by
    exact_mod_cast (dstar_card_excluded_primes_le n hn hhi)
  have hrem : (dstarBoundingSieve n w h30).rem d =
      ((Td.card : ℝ) - (T.card : ℝ) / phi) +
      ((C.card : ℝ) / phi - (Cd.card : ℝ)) := by
    rw [dstar_boundingSieve_rem]
    change (Bd.card : ℝ) - (B.card : ℝ) / phi = _
    rw [← hpartition, ← hpartClass]
    ring
  rw [hrem]
  exact (abs_add_le _ _).trans (add_le_add hgap (hcorrection.trans hC64))

private lemma dstar_rem16_abs_le (n d : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInput16 (n - 2))
    (hd : d ∣ (dstarBoundingSieve n 16 h30).prodPrimes) (hd1 : d ≠ 1) :
    |(dstarBoundingSieve n 16 h30).rem d| ≤ dstarLogScale (n - 2) / 700 + 64 := by
  let H := dstarLogScale (n - 2)
  have hH : 0 ≤ H := by unfold H dstarLogScale; positivity
  have hd1001 := hd.trans (dstar_prodPrimes16_dvd n h30)
  have hphi : (6 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast dstar_totient16_ge hd1001 hd1
  have hphiPos : (0 : ℝ) < (d.totient : ℝ) := by linarith
  have hcop := Nat.Coprime.coprime_dvd_left hd (dstar_coprime_sieve_product n 16)
  obtain ⟨li, hTotal, hClass⟩ := hAP
  refine dstar_rem_abs_le_add_excluded n 16 d hn hhi h30 (by linarith)
    (E := H / 700) ?_
  have hgap := dstar_prime_count_gap_le_of_center _ _ _ _ _ _ hphiPos
    (hClass d n hd1001 hd1 hcop) hTotal
  have hdiv : ((67/80000 : ℝ) * H) / (d.totient : ℝ) ≤ ((67/80000 : ℝ) * H) / 6 :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hH) (by norm_num) hphi
  exact hgap.trans (by linarith [hdiv, hH] : H / 840 + _ ≤ H / 700)

lemma dstar_err16_le (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInput16 (n - 2)) :
    (dstarBoundingSieve n 16 h30).errSum (dstarRosserLowerWeight (16^4)) ≤
      dstarError16 n := by
  let s := dstarBoundingSieve n 16 h30
  let remTerm : ℕ → ℝ := fun d => |dstarRosserLowerWeight (16^4) d| * |s.rem d|
  let H := dstarLogScale (n - 2)
  have hH : 0 ≤ H := by unfold H dstarLogScale; positivity
  have hone : 1 ∈ s.prodPrimes.divisors := Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero
  have hrem1 : s.rem 1 = 0 := by
    change (dstarBoundingSieve n 16 h30).rem 1 = 0
    rw [dstar_boundingSieve_rem]
    simp [Nat.modEq_one]
  have hterm1 : remTerm 1 = 0 := by
    change |dstarRosserLowerWeight (16^4) 1| * |s.rem 1| = 0
    rw [hrem1, abs_zero, mul_zero]
  have hcard : (s.prodPrimes.divisors.erase 1).card ≤ 7 := by
    have hsub : s.prodPrimes.divisors ⊆ dstarModuli16 := by
      rw [← dstar_divisors_1001]
      exact Nat.divisors_subset_of_dvd (by decide) (dstar_prodPrimes16_dvd n h30)
    have he : s.prodPrimes.divisors.erase 1 ⊆ dstarModuli16.erase 1 := by
      intro d hd
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
      exact Finset.mem_erase.mpr ⟨hne, hsub hm⟩
    exact (Finset.card_le_card he).trans (by decide)
  have hpos : 0 ≤ H / 700 + 64 := by positivity
  change (∑ d ∈ s.prodPrimes.divisors, remTerm d) ≤ H / 100 + 448
  rw [← Finset.sum_erase_add _ remTerm hone, hterm1, add_zero]
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors.erase 1, (H / 700 + 64) := by
      apply Finset.sum_le_sum
      intro d hmem
      obtain ⟨hd1, hdmem⟩ := Finset.mem_erase.mp hmem
      have hd := Nat.dvd_of_mem_divisors hdmem
      have hw : |dstarRosserLowerWeight (16^4) d| ≤ 1 := by
        rw [dstar_rosser16_eq_moebius (hd.trans (dstar_prodPrimes16_dvd n h30))]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      calc
        remTerm d ≤ 1 * |s.rem d| :=
          mul_le_mul_of_nonneg_right hw (abs_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact dstar_rem16_abs_le n d hn hhi h30 hAP hd hd1
    _ = ((s.prodPrimes.divisors.erase 1).card : ℝ) * (H / 700 + 64) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (7 : ℝ) * (H / 700 + 64) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hpos
    _ = H / 100 + 448 := by ring

/-- The explicit lower bound at cutoff sixteen, conditional on the two published
prime-counting estimates in dstarBMORInput16. -/
lemma dstar_sifted16_card_ge (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInput16 (n - 2)) :
    ((dstarSieveBase n).card : ℝ) * (11/16) - dstarError16 n ≤
      ((dstarSifted n 16).card : ℝ) := by
  exact dstar_sifted_card_ge_of_lower_weights n 16 h30 (dstarRosserLowerWeight (16^4))
    (dstar_rosser16_pointwise n h30) (dstar_main16_ge n h30)
    (dstar_err16_le n hn hhi h30 hAP)
-- END Dstar explicit lower bound

-- BEGIN Dstar small Buchstab loss
/-- Split Buchstab's losses at forty. -/
def dstarSmallLossCutoff : ℕ := 40

def dstarBuchstabCount (n q : ℕ) : ℕ :=
  ((dstarSifted n q).filter (fun p => q ∣ n - p)).card

def dstarSmallLossPrimes : Finset ℕ :=
  (Finset.Ico 16 dstarSmallLossCutoff).filter Nat.Prime

def dstarLossSmall (n : ℕ) : ℕ :=
  ∑ q ∈ dstarSmallLossPrimes, dstarBuchstabCount n q

def dstarLossLarge (n : ℕ) : ℕ :=
  ∑ q ∈ (Finset.Ico dstarSmallLossCutoff 3000000).filter Nat.Prime, dstarBuchstabCount n q

lemma dstar_buchstab_card_split_small (n : ℕ) :
    (dstarSifted n 16).card =
      (dstarSifted n 3000000).card + dstarLossSmall n + dstarLossLarge n := by
  have hsmall := dstar_buchstab_card n 16 dstarSmallLossCutoff (by decide)
  have hlarge := dstar_buchstab_card n dstarSmallLossCutoff 3000000 (by decide)
  change (dstarSifted n 16).card = (dstarSifted n dstarSmallLossCutoff).card +
    dstarLossSmall n at hsmall
  change (dstarSifted n dstarSmallLossCutoff).card = (dstarSifted n 3000000).card +
    dstarLossLarge n at hlarge
  omega

private lemma dstar_small_primes_eq :
    dstarSmallLossPrimes = {17, 19, 23, 29, 31, 37} := by decide

private lemma dstar_small_prime_facts {q : ℕ} (hq : q ∈ dstarSmallLossPrimes) :
    q.Prime ∧ 17 ≤ q ∧ q ≤ 37 ∧ ¬q ∣ 1001 := by
  have ht : ∀ p ∈ ({17, 19, 23, 29, 31, 37} : Finset ℕ),
      p.Prime ∧ 17 ≤ p ∧ p ≤ 37 ∧ ¬p ∣ 1001 := by decide
  exact ht q (dstar_small_primes_eq ▸ hq)

/-- The BMOR coefficient for the moduli used by the small loss. -/
noncomputable def dstarBMORSmallCoeff (d : ℕ) : ℝ :=
  if d ≤ 10000 then 1/840 else 1/160

/-- The explicit BMOR bounds with a common center on all the moduli needed here. -/
def dstarBMORInputSmall (x : ℕ) : Prop :=
  ∃ center : ℝ,
    |(x.primesLE.card : ℝ) - center| ≤ (67/80000 : ℝ) * dstarLogScale x ∧
    ∀ d a : ℕ, 3 ≤ d → d ≤ 37037 → d.Coprime a →
      |((x.primesLE.filter (fun p => p ≡ a [MOD d])).card : ℝ) -
        center / (d.totient : ℝ)| ≤ dstarBMORSmallCoeff d * dstarLogScale x

lemma dstar_bmor16_of_small {x : ℕ} (hAP : dstarBMORInputSmall x) :
    dstarBMORInput16 x := by
  obtain ⟨center, hTotal, hClass⟩ := hAP
  refine ⟨center, hTotal, ?_⟩
  intro d a hd hd1 hcop
  have hmem : d ∈ dstarModuli16 := by
    rw [← dstar_divisors_1001]
    exact Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have htable : ∀ m ∈ dstarModuli16, m ≠ 1 → 3 ≤ m := by decide
  have hhi : d ≤ 1001 := Nat.le_of_dvd (by decide) hd
  have h := hClass d a (htable d hmem hd1) (hhi.trans (by decide)) hcop
  refine h.trans_eq ?_
  rw [dstarBMORSmallCoeff, ite_eq_left (hhi.trans (by decide))]
  ring

/-- Exact Möbius weight for the primes of the cutoff-sixteen sieve. -/
noncomputable def dstarSmallUpperWeight (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ)

private lemma dstar_small_upper_weight :
    BoundingSieve.IsUpperMoebius dstarSmallUpperWeight := by
  intro m
  have hz : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) =
      if m = 1 then (1 : ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  unfold dstarSmallUpperWeight
  by_cases hm : m = 1
  · simp [hm]
  · rw [ite_eq_right hm]
    have he : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
      exact_mod_cast (by simpa [hm] using hz)
    rw [he]

/-- The product of local sieve factors at cutoff sixteen. -/
noncomputable def dstarSieveDensity16 (n : ℕ) (h30 : 30 ∣ n) : ℝ :=
  (dstarBoundingSieve n 16 h30).mainSum dstarSmallUpperWeight

lemma dstar_sieveDensity16_eq_product (n : ℕ) (h30 : 30 ∣ n) :
    dstarSieveDensity16 n h30 =
      ∏ p ∈ (dstarSieveProduct n 16).primeFactors, (1 - (p.totient : ℝ)⁻¹) := by
  let s := dstarBoundingSieve n 16 h30
  change (∑ d ∈ s.prodPrimes.divisors, (ArithmeticFunction.moebius d : ℝ) * s.nu d) =
    ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)
  exact (s.nu_mult.prodPrimeFactors_one_sub s.nu s.prodPrimes_ne_zero).symm

private lemma dstar_sieveDensity16_nonneg (n : ℕ) (h30 : 30 ∣ n) :
    0 ≤ dstarSieveDensity16 n h30 := by
  let s := dstarBoundingSieve n 16 h30
  have he : s.mainSum (dstarRosserLowerWeight (16^4)) = dstarSieveDensity16 n h30 := by
    change (∑ d ∈ s.prodPrimes.divisors, dstarRosserLowerWeight (16^4) d * s.nu d) =
      (∑ d ∈ s.prodPrimes.divisors, (ArithmeticFunction.moebius d : ℝ) * s.nu d)
    exact Finset.sum_congr rfl (fun d hd => congrArg (fun a : ℝ => a * s.nu d)
      (dstar_rosser16_eq_moebius ((Nat.dvd_of_mem_divisors hd).trans (dstar_prodPrimes16_dvd n h30))))
  rw [← he]
  exact (by norm_num : (0 : ℝ) ≤ 11/16).trans (dstar_main16_ge n h30)

/-- Restrict the shifted sequence to multiples of q and retain the sieve with cutoff w. -/
private noncomputable def dstarProgressionBucketSieve (n w q : ℕ) (h30 : 30 ∣ n) : BoundingSieve :=
  let s := dstarBoundingSieve n w h30
  { s with
    support := s.support.filter (fun m => q ∣ m)
    totalMass := s.totalMass / (q.totient : ℝ) }

private lemma dstar_progression_bucket_siftedSum (n w q : ℕ) (h30 : 30 ∣ n) :
    (dstarProgressionBucketSieve n w q h30).siftedSum =
      (((dstarSifted n w).filter (fun p => q ∣ n - p)).card : ℝ) := by
  rw [dstar_sifted_eq_filter_coprime]
  change (∑ m ∈ ((dstarSieveBase n).image (fun p => n - p)).filter (fun m => q ∣ m),
    if (dstarSieveProduct n w).Coprime m then (1 : ℝ) else 0) = _
  rw [Finset.sum_filter]
  simp_rw [← ite_and]
  rw [Finset.sum_image (dstar_sub_injOn n), Finset.sum_boole]
  simp only [Finset.filter_filter, and_comm]

private lemma dstar_progression_bucket_multSum (n w q d : ℕ) (h30 : 30 ∣ n)
    (hcop : q.Coprime d) :
    (dstarProgressionBucketSieve n w q h30).multSum d =
      (dstarBoundingSieve n w h30).multSum (q*d) := by
  let s := dstarBoundingSieve n w h30
  change (∑ m ∈ s.support.filter (fun m => q ∣ m), if d ∣ m then s.weights m else 0) =
    ∑ m ∈ s.support, if q*d ∣ m then s.weights m else 0
  rw [Finset.sum_filter]
  simp_rw [← ite_and]
  apply Finset.sum_congr rfl
  intro m _
  have he : (q ∣ m ∧ d ∣ m) ↔ q*d ∣ m :=
    ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨(dvd_mul_right q d).trans h, (dvd_mul_left d q).trans h⟩⟩
  simp only [he]

private lemma dstar_progression_bucket_rem (n w q d : ℕ) (h30 : 30 ∣ n)
    (hcop : q.Coprime d) :
    (dstarProgressionBucketSieve n w q h30).rem d =
      (dstarBoundingSieve n w h30).rem (q*d) := by
  let s := dstarBoundingSieve n w h30
  unfold BoundingSieve.rem
  rw [dstar_progression_bucket_multSum n w q d h30 hcop]
  change _ - (d.totient : ℝ)⁻¹ * (s.totalMass / (q.totient : ℝ)) =
    _ - ((q*d).totient : ℝ)⁻¹ * s.totalMass
  rw [Nat.totient_mul hcop, Nat.cast_mul, mul_inv, div_eq_mul_inv]
  ring

private noncomputable def dstarSmallModulusBudget (n d : ℕ) : ℝ :=
  (if d = 1001 then dstarLogScale (n - 2) / 150
   else dstarLogScale (n - 2) / 800) + 64

private lemma dstar_small_coprime_divisor {q d : ℕ}
    (hq : q ∈ dstarSmallLossPrimes) (hd : d ∣ 1001) : q.Coprime d :=
  (dstar_small_prime_facts hq).1.coprime_iff_not_dvd.mpr
    (fun h => (dstar_small_prime_facts hq).2.2.2 (h.trans hd))

private lemma dstar_small_modulus_error (n q d : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (hq : q ∈ dstarSmallLossPrimes) (hqn : ¬q ∣ n)
    (hd : d ∣ (dstarBoundingSieve n 16 h30).prodPrimes) :
    |(dstarBoundingSieve n 16 h30).rem (q*d)| ≤ dstarSmallModulusBudget n d := by
  let H := dstarLogScale (n - 2)
  have hH : 0 ≤ H := by unfold H dstarLogScale; positivity
  obtain ⟨hqPrime, hqlo, hqhi, _⟩ := dstar_small_prime_facts hq
  have hd1001 := hd.trans (dstar_prodPrimes16_dvd n h30)
  have hdmem : d ∈ (1001 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd1001, by decide⟩
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hdmem
  have hlo : 3 ≤ q*d := by
    simpa using Nat.mul_le_mul (show 3 ≤ q by omega) (show 1 ≤ d by omega)
  have hhigh : q*d ≤ 37037 :=
    (Nat.mul_le_mul hqhi (Nat.le_of_dvd (by decide) hd1001)).trans (by decide)
  have hcopqd := dstar_small_coprime_divisor hq hd1001
  have hcopn : (q*d).Coprime n :=
    Nat.coprime_mul_iff_left.mpr ⟨hqPrime.coprime_iff_not_dvd.mpr hqn,
      Nat.Coprime.coprime_dvd_left hd (dstar_coprime_sieve_product n 16)⟩
  have hphiN : 16 ≤ (q*d).totient := by
    rw [Nat.totient_mul hcopqd, Nat.totient_prime hqPrime]
    have hp := Nat.totient_pos.mpr hdpos
    simpa using Nat.mul_le_mul (show 16 ≤ q-1 by omega) (show 1 ≤ d.totient by omega)
  have hphi : (16 : ℝ) ≤ ((q*d).totient : ℝ) := by exact_mod_cast hphiN
  have hphiPos : (0 : ℝ) < ((q*d).totient : ℝ) := by linarith
  obtain ⟨center, hTotal, hClass⟩ := hAP
  have hgap := dstar_prime_count_gap_le_of_center _ _ _ _ _ _ hphiPos
    (hClass (q*d) n hlo hhigh hcopn) hTotal
  have hcenter : ((67/80000 : ℝ) * H) / ((q*d).totient : ℝ) ≤ ((67/80000 : ℝ) * H) / 16 :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hH) (by norm_num) hphi
  change |(dstarBoundingSieve n 16 h30).rem (q*d)| ≤ (if d = 1001 then H / 150 else H / 800) + 64
  refine dstar_rem_abs_le_add_excluded n 16 (q*d) hn hhi h30 (by linarith) (hgap.trans ?_)
  change dstarBMORSmallCoeff (q*d) * H + ((67/80000 : ℝ) * H) / ((q*d).totient : ℝ) ≤
    if d = 1001 then H / 150 else H / 800
  by_cases he : d = 1001
  · rw [ite_eq_left he]
    have hcoeff : dstarBMORSmallCoeff (q*d) ≤ (1/160 : ℝ) := by
      unfold dstarBMORSmallCoeff
      split <;> norm_num
    have hm := mul_le_mul_of_nonneg_right hcoeff hH
    linarith [hm, hcenter, hH]
  · rw [ite_eq_right he]
    have hmod : d ∈ dstarModuli16 := by
      rw [← dstar_divisors_1001]
      exact Nat.mem_divisors.mpr ⟨hd1001, by decide⟩
    have htable : ∀ e ∈ dstarModuli16, e ≠ 1001 → e ≤ 143 := by decide
    have hsmall : q*d ≤ 10000 :=
      (Nat.mul_le_mul hqhi (htable d hmod he)).trans (by decide)
    rw [dstarBMORSmallCoeff, ite_eq_left hsmall]
    linarith [hcenter, hH]

private lemma dstar_small_bucket_errSum (n q : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (hq : q ∈ dstarSmallLossPrimes) (hqn : ¬q ∣ n) :
    (dstarProgressionBucketSieve n 16 q h30).errSum dstarSmallUpperWeight ≤
      (37/2400 : ℝ) * dstarLogScale (n - 2) + 512 := by
  let s := dstarProgressionBucketSieve n 16 q h30
  let P := (dstarBoundingSieve n 16 h30).prodPrimes
  have hsub : P.divisors ⊆ dstarModuli16 := by
    rw [← dstar_divisors_1001]
    exact Nat.divisors_subset_of_dvd (by decide) (dstar_prodPrimes16_dvd n h30)
  calc
    s.errSum dstarSmallUpperWeight ≤ ∑ d ∈ P.divisors, dstarSmallModulusBudget n d := by
      change (∑ d ∈ P.divisors, |dstarSmallUpperWeight d| * |s.rem d|) ≤ _
      apply Finset.sum_le_sum
      intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hcop := dstar_small_coprime_divisor hq (hdvd.trans (dstar_prodPrimes16_dvd n h30))
      have hw : |dstarSmallUpperWeight d| ≤ 1 := by
        change |(ArithmeticFunction.moebius d : ℝ)| ≤ 1
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      calc
        _ ≤ 1 * |s.rem d| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
        _ = |(dstarBoundingSieve n 16 h30).rem (q*d)| := by
          rw [one_mul]
          change |(dstarProgressionBucketSieve n 16 q h30).rem d| = _
          rw [dstar_progression_bucket_rem n 16 q d h30 hcop]
        _ ≤ _ := dstar_small_modulus_error n q d hn hhi h30 hAP hq hqn hdvd
    _ ≤ ∑ d ∈ dstarModuli16, dstarSmallModulusBudget n d := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => ?_)
      unfold dstarSmallModulusBudget dstarLogScale
      split <;> positivity
    _ = _ := by
      norm_num [dstarModuli16, dstarSmallModulusBudget, Finset.sum_insert]
      ring

private lemma dstar_buchstabCount_eq_zero_of_dvd (n q : ℕ)
    (hq : q.Prime) (hd : q ∣ n) : dstarBuchstabCount n q = 0 := by
  unfold dstarBuchstabCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro p hp hqp
  rw [dstar_sifted_eq_filter_coprime] at hp
  have hbase := (Finset.mem_filter.mp hp).1
  obtain ⟨hprimes, hndvd⟩ := Finset.mem_filter.mp hbase
  have hprime := (Nat.mem_primesLE.mp hprimes).2
  have hdiv : q ∣ p := by
    simpa only [Nat.sub_sub_self (dstar_sieve_base_le hbase)] using Nat.dvd_sub hd hqp
  rcases (Nat.dvd_prime hprime).mp hdiv with he | he
  · exact hq.ne_one he
  · exact hndvd (he ▸ hd)

/-- Upper bound each Buchstab group by the exact cutoff-sixteen upper sieve. -/
lemma dstar_buchstabCount_small_le (n q : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (hq : q ∈ dstarSmallLossPrimes) :
    (dstarBuchstabCount n q : ℝ) ≤
      ((dstarSieveBase n).card : ℝ) / (q.totient : ℝ) * dstarSieveDensity16 n h30 +
        (37/2400 : ℝ) * dstarLogScale (n - 2) + 512 := by
  by_cases hqn : q ∣ n
  · rw [dstar_buchstabCount_eq_zero_of_dvd n q (dstar_small_prime_facts hq).1 hqn, Nat.cast_zero]
    have hmain : (0 : ℝ) ≤ ((dstarSieveBase n).card : ℝ) / (q.totient : ℝ) *
        dstarSieveDensity16 n h30 :=
      mul_nonneg (div_nonneg (by positivity) (by positivity)) (dstar_sieveDensity16_nonneg n h30)
    have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
    linarith
  · let s := dstarProgressionBucketSieve n 16 q h30
    have hcard : (dstarBuchstabCount n q : ℝ) ≤ s.siftedSum := by
      change (dstarBuchstabCount n q : ℝ) ≤ (dstarProgressionBucketSieve n 16 q h30).siftedSum
      rw [dstar_progression_bucket_siftedSum]
      unfold dstarBuchstabCount
      have hsub : dstarSifted n q ⊆ dstarSifted n 16 := by
        intro p hp
        rw [dstar_sifted_eq_filter_minFac] at hp ⊢
        obtain ⟨hbase, hmin⟩ := Finset.mem_filter.mp hp
        have h16 : 16 ≤ q := (by decide : 16 ≤ 17).trans (dstar_small_prime_facts hq).2.1
        exact Finset.mem_filter.mpr ⟨hbase, h16.trans hmin⟩
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have hu := s.siftedSum_le_mainSum_errSum_of_upperMoebius
      dstarSmallUpperWeight dstar_small_upper_weight
    have herr := dstar_small_bucket_errSum n q hn hhi h30 hAP hq hqn
    refine hcard.trans (hu.trans ?_)
    change ((dstarSieveBase n).card : ℝ) / (q.totient : ℝ) * dstarSieveDensity16 n h30 +
      (dstarProgressionBucketSieve n 16 q h30).errSum dstarSmallUpperWeight ≤ _
    linarith

/-- The summed bound for the six primes between sixteen and forty. -/
noncomputable def dstarSmallLossBound (n : ℕ) (h30 : 30 ∣ n) : ℝ :=
  (4811/18480 : ℝ) * ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 +
    (37/400 : ℝ) * dstarLogScale (n - 2) + 3072

lemma dstar_loss_small_le (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2)) :
    (dstarLossSmall n : ℝ) ≤ dstarSmallLossBound n h30 := by
  calc
    (dstarLossSmall n : ℝ) =
        ∑ q ∈ dstarSmallLossPrimes, (dstarBuchstabCount n q : ℝ) := by
      simp only [dstarLossSmall, Nat.cast_sum]
    _ ≤ ∑ q ∈ dstarSmallLossPrimes, (((dstarSieveBase n).card : ℝ) /
          (q.totient : ℝ) * dstarSieveDensity16 n h30 +
          (37/2400 : ℝ) * dstarLogScale (n - 2) + 512) :=
      Finset.sum_le_sum (fun q hq => dstar_buchstabCount_small_le n q hn hhi h30 hAP hq)
    _ = dstarSmallLossBound n h30 := by
      have h17 : (17 : ℕ).totient = 16 := by decide
      have h19 : (19 : ℕ).totient = 18 := by decide
      have h23 : (23 : ℕ).totient = 22 := by decide
      have h29 : (29 : ℕ).totient = 28 := by decide
      have h31 : (31 : ℕ).totient = 30 := by decide
      have h37 : (37 : ℕ).totient = 36 := by decide
      rw [dstar_small_primes_eq]
      norm_num [Finset.sum_insert, h17, h19, h23, h29, h31, h37, dstarSmallLossBound]
      ring

/-- Close the target once the large loss and a strict margin have been bounded. -/
lemma dstar_target_nonempty_of_large_loss_le
    (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2)) (U : ℝ)
    (hlarge : (dstarLossLarge n : ℝ) ≤ U)
    (hmargin : dstarSmallLossBound n h30 + U <
      ((dstarSieveBase n).card : ℝ) * (11/16) - dstarError16 n) :
    ((A n 3000000).filter (fun p => 2 ≤ n - p)).Nonempty := by
  have hL := dstar_sifted16_card_ge n hn hhi h30 (dstar_bmor16_of_small hAP)
  have hs := dstar_loss_small_le n hn hhi h30 hAP
  have hsplit : ((dstarSifted n 16).card : ℝ) =
      ((dstarSifted n 3000000).card : ℝ) + (dstarLossSmall n : ℝ) + (dstarLossLarge n : ℝ) := by
    exact_mod_cast dstar_buchstab_card_split_small n
  have hpos : (0 : ℝ) < ((dstarSifted n 3000000).card : ℝ) := by linarith
  apply Finset.card_pos.mp
  change 0 < (dstarSifted n 3000000).card
  exact_mod_cast hpos
-- END Dstar small Buchstab loss

-- BEGIN Dstar large Buchstab loss
/-- Reordered groups for a finite set of possible least prime factors. -/
private def dstarSwitchedBucketOn (Q : Finset ℕ) (n m : ℕ) : Finset ℕ :=
  Q.filter (fun q => q*m ≤ n - 2 ∧ (n - q*m).Prime ∧ ¬(n - q*m) ∣ n ∧
    (m = 1 ∨ q ≤ m.minFac))

/-- The possible prime values of q after fixing the cofactor m in n - p = q*m. -/
def dstarSwitchedBucket (n m : ℕ) : Finset ℕ :=
  dstarSwitchedBucketOn ((Finset.Ico dstarSmallLossCutoff 3000000).filter Nat.Prime) n m

private lemma dstar_large_prime_ge {q : ℕ}
    (hq : q ∈ (Finset.Ico dstarSmallLossCutoff 3000000).filter Nat.Prime) : 41 ≤ q := by
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hq
  have h40 : 40 ≤ q := (Finset.mem_Ico.mp hi).1
  have hne : q ≠ 40 := fun h => (by decide : ¬Nat.Prime 40) (h ▸ hp)
  omega

private lemma dstar_minFac_mul_iff {q m : ℕ} (hq : q.Prime) (hm : 0 < m) :
    q ≤ (q*m).minFac ↔ m = 1 ∨ q ≤ m.minFac := by
  constructor
  · intro hlo
    by_cases h1 : m = 1
    · exact Or.inl h1
    · have hprime := Nat.minFac_prime h1
      exact Or.inr (hlo.trans (Nat.minFac_le_of_dvd hprime.two_le
        ((Nat.minFac_dvd m).trans (dvd_mul_left m q))))
  · intro h
    have htwo : 2 ≤ q*m := by
      simpa only [mul_one] using Nat.mul_le_mul hq.two_le hm
    have hprime : (q*m).minFac.Prime := Nat.minFac_prime (by omega)
    rcases hprime.dvd_mul.mp (Nat.minFac_dvd (q*m)) with hd | hd
    · rcases (Nat.dvd_prime hq).mp hd with he | he
      · exact (hprime.ne_one he).elim
      · exact he.ge
    · rcases h with h1 | hlo
      · exact (hprime.not_dvd_one (h1 ▸ hd)).elim
      · exact hlo.trans (Nat.minFac_le_of_dvd hprime.two_le hd)

private lemma dstar_mem_buchstab_bucket {n q p : ℕ} :
    p ∈ (dstarSifted n q).filter (fun p => q ∣ n - p) ↔
      p ≤ n - 2 ∧ p.Prime ∧ ¬p ∣ n ∧ q ≤ (n - p).minFac ∧ q ∣ n - p := by
  rw [dstar_sifted_eq_filter_minFac]
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  tauto

private lemma dstar_switch_counts (n : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 41 ≤ q) :
    (∑ q ∈ Q, ((dstarSifted n q).filter (fun p => q ∣ n - p)).card) =
      ∑ m ∈ Finset.Icc 1 ((n - 2) / 41), (dstarSwitchedBucketOn Q n m).card := by
  let M := Finset.Icc 1 ((n - 2) / 41)
  let A := Q.sigma (fun q => (dstarSifted n q).filter (fun p => q ∣ n - p))
  let B := M.sigma (dstarSwitchedBucketOn Q n)
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  change A.card = B.card
  let forward : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) :=
    fun a => ⟨(n - a.2) / a.1, a.1⟩
  let backward : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) :=
    fun b => ⟨b.2, n - b.2*b.1⟩
  refine Finset.card_bij' (s := A) (t := B) (fun a _ => forward a) (fun b _ => backward b) ?_ ?_ ?_ ?_
  · rintro ⟨q, p⟩ h
    have ha : (⟨q, p⟩ : Σ _ : ℕ, ℕ) ∈ A := h
    obtain ⟨hq, hp⟩ := Finset.mem_sigma.mp ha
    change q ∈ Q at hq
    change p ∈ (dstarSifted n q).filter (fun p => q ∣ n - p) at hp
    obtain ⟨hple, hpp, hpnd, hmin, hd⟩ := dstar_mem_buchstab_bucket.mp hp
    have hprime := (hQ q hq).1
    let m := (n - p) / q
    have hprod : q*m = n - p := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hd
    have hr : 2 ≤ n - p := by have := hpp.two_le; omega
    have hm : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro hzero
      rw [hzero, mul_zero] at hprod
      omega
    have hqm : q*m ≤ n - 2 := by rw [hprod]; have := hpp.two_le; omega
    have hmhi : m ≤ (n-2)/41 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 41)).mpr
      calc
        m*41 ≤ m*q := Nat.mul_le_mul_left _ (hQ q hq).2
        _ = q*m := Nat.mul_comm _ _
        _ ≤ n-2 := hqm
    have hp_eq : n - q*m = p := by rw [hprod, Nat.sub_sub_self (hple.trans (Nat.sub_le _ _))]
    have hp_min : m = 1 ∨ q ≤ m.minFac :=
      (dstar_minFac_mul_iff hprime hm).mp (by rw [hprod]; exact hmin)
    change (⟨m, q⟩ : Σ _ : ℕ, ℕ) ∈ B
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmhi⟩,
      Finset.mem_filter.mpr ⟨hq, hqm, hp_eq.symm ▸ hpp, hp_eq.symm ▸ hpnd, hp_min⟩⟩
  · rintro ⟨m, q⟩ h
    have hb : (⟨m, q⟩ : Σ _ : ℕ, ℕ) ∈ B := h
    obtain ⟨hm, hq⟩ := Finset.mem_sigma.mp hb
    change m ∈ M at hm
    change q ∈ dstarSwitchedBucketOn Q n m at hq
    obtain ⟨hq0, hqm, hpp, hpnd, hmin⟩ := Finset.mem_filter.mp hq
    have hprime := (hQ q hq0).1
    have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
    have htwo : 2 ≤ q*m := by simpa only [mul_one] using Nat.mul_le_mul hprime.two_le hm0
    have hnsub : n - (n - q*m) = q*m :=
      Nat.sub_sub_self (hqm.trans (Nat.sub_le _ _))
    have hmin0 := (dstar_minFac_mul_iff hprime hm0).mpr hmin
    change (⟨q, n - q*m⟩ : Σ _ : ℕ, ℕ) ∈ A
    refine Finset.mem_sigma.mpr ⟨hq0, (dstar_mem_buchstab_bucket (p := n - q*m)).mpr
      ⟨by omega, hpp, hpnd, ?_, ?_⟩⟩
    · rw [hnsub]; exact hmin0
    · rw [hnsub]; exact dvd_mul_right _ _
  · rintro ⟨q,p⟩ h
    have ha : (⟨q, p⟩ : Σ _ : ℕ, ℕ) ∈ A := h
    obtain ⟨hple, _, _, _, hd⟩ := dstar_mem_buchstab_bucket.mp (Finset.mem_sigma.mp ha).2
    have hp_eq : n - q * ((n - p)/q) = p := by
      rw [Nat.mul_comm q, Nat.div_mul_cancel hd, Nat.sub_sub_self (hple.trans (Nat.sub_le _ _))]
    change (⟨q, n - q * ((n - p)/q)⟩ : Σ _ : ℕ, ℕ) = ⟨q,p⟩
    rw [hp_eq]
  · rintro ⟨m,q⟩ h
    have hb : (⟨m, q⟩ : Σ _ : ℕ, ℕ) ∈ B := h
    obtain ⟨hq, hqm, _, _, _⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2
    have hprime := (hQ q hq).1
    have hm_eq : (n - (n - q*m))/q = m := by
      rw [Nat.sub_sub_self (hqm.trans (Nat.sub_le _ _))]
      exact Nat.mul_div_cancel_left m hprime.pos
    change (⟨(n - (n - q*m))/q, q⟩ : Σ _ : ℕ, ℕ) = ⟨m,q⟩
    rw [hm_eq]

/-- Switching the large Buchstab loss groups from their least prime factor to their cofactor. -/
lemma dstar_loss_large_eq_switched_sum (n : ℕ) :
    dstarLossLarge n =
      ∑ m ∈ Finset.Icc 1 ((n - 2) / 41), (dstarSwitchedBucket n m).card := by
  apply dstar_switch_counts
  intro q hq
  exact ⟨(Finset.mem_filter.mp hq).2, dstar_large_prime_ge hq⟩


/-- Largest possible q in the switched group with cofactor m. -/
def dstarSwitchEndpoint (n m : ℕ) : ℕ :=
  let c := min 2999999 ((n - 2) / m)
  if m = 1 then c else min c m.minFac

private lemma dstar_switched_bucket_subset_interval (n m : ℕ) (hm : 0 < m) :
    dstarSwitchedBucket n m ⊆ Finset.Icc 41 (dstarSwitchEndpoint n m) := by
  intro q hq
  obtain ⟨hmem, hprod, _, _, hfac⟩ := Finset.mem_filter.mp hq
  have hlt : q < 3000000 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2
  have hc : q ≤ min 2999999 ((n - 2) / m) :=
    le_min (by omega) ((Nat.le_div_iff_mul_le hm).mpr hprod)
  refine Finset.mem_Icc.mpr ⟨dstar_large_prime_ge hmem, ?_⟩
  unfold dstarSwitchEndpoint
  rcases hfac with h1 | hmin
  · simpa only [ite_eq_left h1] using hc
  · split
    · exact hc
    · exact le_min hc hmin

/-- An upper bound by a Selberg square, allowing the exceptions where either prime
is itself one of the small primes used by the sieve. -/
lemma dstar_switched_bucket_le_joint_square (n m t : ℕ) (hm : 0 < m)
    (D : Finset ℕ) (a : ℕ → ℝ) (h1 : 1 ∈ D) (ha : a 1 = 1)
    (hsupport : ∀ d ∈ D, ∀ r : ℕ, r.Prime → r ∣ d → r ≤ t) :
    ((dstarSwitchedBucket n m).card : ℝ) ≤
      (((dstarSwitchedBucket n m).filter (fun q => q ≤ t ∨ n - q*m ≤ t)).card : ℝ) +
      ∑ q ∈ Finset.Icc 41 (dstarSwitchEndpoint n m),
        (∑ d ∈ D.filter (fun d => d ∣ q * (n - q*m)), a d)^2 := by
  let B := dstarSwitchedBucket n m
  let bad := fun q : ℕ => q ≤ t ∨ n - q*m ≤ t
  let G := B.filter (fun q => ¬bad q)
  let f := fun q : ℕ => (∑ d ∈ D.filter (fun d => d ∣ q * (n - q*m)), a d)^2
  have hval : ∀ q ∈ G, f q = 1 := by
    intro q hq
    obtain ⟨hqB, hqgood⟩ := Finset.mem_filter.mp hq
    have hqt : t < q := lt_of_not_ge (fun h => hqgood (Or.inl h))
    have hpt : t < n - q*m := lt_of_not_ge (fun h => hqgood (Or.inr h))
    obtain ⟨hqQ, _, hp, _, _⟩ := Finset.mem_filter.mp hqB
    have hqprime := (Finset.mem_filter.mp hqQ).2
    have hD : D.filter (fun d => d ∣ q * (n - q*m)) = {1} := by
      ext d
      constructor
      · intro hd
        obtain ⟨hdD, hddiv⟩ := Finset.mem_filter.mp hd
        apply Finset.mem_singleton.mpr
        by_contra hne
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
        have hrt := hsupport d hdD r hr hrd
        rcases hr.dvd_mul.mp (hrd.trans hddiv) with hdq | hdp
        · rcases (Nat.dvd_prime hqprime).mp hdq with he | he
          · exact hr.ne_one he
          · exact (not_le_of_gt hqt) (he ▸ hrt)
        · rcases (Nat.dvd_prime hp).mp hdp with he | he
          · exact hr.ne_one he
          · exact (not_le_of_gt hpt) (he ▸ hrt)
      · intro hd
        have he : d = 1 := Finset.mem_singleton.mp hd
        subst d
        exact Finset.mem_filter.mpr ⟨h1, one_dvd _⟩
    change (∑ d ∈ D.filter (fun d => d ∣ q * (n - q*m)), a d)^2 = 1
    simp [hD, ha]
  have hsum : (G.card : ℝ) = ∑ q ∈ G, f q := by
    rw [Finset.sum_congr rfl hval]
    simp
  have hsub : G ⊆ Finset.Icc 41 (dstarSwitchEndpoint n m) :=
    (Finset.filter_subset _ _).trans (dstar_switched_bucket_subset_interval n m hm)
  have hle : (G.card : ℝ) ≤ ∑ q ∈ Finset.Icc 41 (dstarSwitchEndpoint n m), f q := by
    rw [hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => sq_nonneg _)
  have hsplit : (((B.filter bad).card : ℕ) : ℝ) + (G.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := B) bad
  change (B.card : ℝ) ≤ ((B.filter bad).card : ℝ) +
    ∑ q ∈ Finset.Icc 41 (dstarSwitchEndpoint n m), f q
  rw [← hsplit]
  exact add_le_add_right hle _


private lemma dstar_card_residue_Ico_error (a b d v : ℕ) (hab : a ≤ b) (hd : 0 < d) :
    |(((Finset.Ico a b).filter (fun q => q ≡ v [MOD d])).card : ℝ) -
      ((b : ℝ) - (a : ℝ)) / (d : ℝ)| ≤ 1 := by
  let s : ℚ := ((a : ℚ) - v) / (d : ℚ)
  let t : ℚ := ((b : ℚ) - v) / (d : ℚ)
  have hst : s ≤ t := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_sub_right (by exact_mod_cast hab) _
  have hceil : 0 ≤ ⌈t⌉ - ⌈s⌉ := sub_nonneg.mpr (Int.ceil_mono hst)
  have hinteger : (((Finset.Ico a b).filter (fun q => q ≡ v [MOD d])).card : ℤ) =
      ⌈t⌉ - ⌈s⌉ := by
    rw [Nat.Ico_filter_modEq_card a b hd v]
    exact max_eq_left hceil
  have hrat : (((Finset.Ico a b).filter (fun q => q ≡ v [MOD d])).card : ℚ) =
      (⌈t⌉ : ℚ) - (⌈s⌉ : ℚ) := by exact_mod_cast hinteger
  have hdiff : t - s = ((b : ℚ) - (a : ℚ)) / (d : ℚ) := by
    dsimp only [s,t]
    ring
  have hbound : |(((Finset.Ico a b).filter (fun q => q ≡ v [MOD d])).card : ℚ) -
      ((b : ℚ) - (a : ℚ)) / (d : ℚ)| ≤ 1 := by
    rw [hrat, ← hdiff]
    exact abs_le.mpr ⟨by linarith [Int.le_ceil t, Int.ceil_lt_add_one s],
      by linarith [Int.le_ceil s, Int.ceil_lt_add_one t]⟩
  have hcast : ((|(((Finset.Ico a b).filter (fun q => q ≡ v [MOD d])).card : ℚ) -
      ((b : ℚ) - (a : ℚ)) / (d : ℚ)| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hbound
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hcast

/-- Integer polynomial for the two linear forms in one switched group. -/
def dstarJointPoly (n m q : ℕ) : ℤ :=
  (q : ℤ) * ((n : ℤ) - (m : ℤ) * (q : ℤ))

def dstarJointResidues (n m d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun v => (d : ℤ) ∣ dstarJointPoly n m v)

private lemma dstar_joint_dvd_iff_of_modEq (n m d q v : ℕ) (h : q ≡ v [MOD d]) :
    (d : ℤ) ∣ dstarJointPoly n m q ↔ (d : ℤ) ∣ dstarJointPoly n m v := by
  have hZ : (q : ℤ) ≡ (v : ℤ) [ZMOD (d : ℤ)] := Int.natCast_modEq_iff.mpr h
  have hp : dstarJointPoly n m q ≡ dstarJointPoly n m v [ZMOD (d : ℤ)] :=
    hZ.mul ((Int.ModEq.refl (n : ℤ)).sub ((Int.ModEq.refl (m : ℤ)).mul hZ))
  constructor
  · intro hq
    exact Int.modEq_zero_iff_dvd.mp (hp.symm.trans (Int.modEq_zero_iff_dvd.mpr hq))
  · intro hv
    exact Int.modEq_zero_iff_dvd.mp (hp.trans (Int.modEq_zero_iff_dvd.mpr hv))

/-- Counting polynomial zeros in a finite interval costs at most one per residue class. -/
lemma dstar_joint_modulus_error (n m a b d : ℕ) (hab : a ≤ b) (hd : 0 < d) :
    |(((Finset.Ico a b).filter (fun q => (d : ℤ) ∣ dstarJointPoly n m q)).card : ℝ) -
      ((dstarJointResidues n m d).card : ℝ) * (((b : ℝ) - (a : ℝ)) / (d : ℝ))| ≤
      ((dstarJointResidues n m d).card : ℝ) := by
  let S := (Finset.Ico a b).filter (fun q => (d : ℤ) ∣ dstarJointPoly n m q)
  let R := dstarJointResidues n m d
  let L : ℝ := ((b : ℝ) - (a : ℝ)) / (d : ℝ)
  let C := fun v : ℕ => (Finset.Ico a b).filter (fun q => q ≡ v [MOD d])
  have hmap : Set.MapsTo (fun q : ℕ => q % d) (↑S : Set ℕ) (↑R : Set ℕ) := by
    intro q hq
    have hdiv := (Finset.mem_filter.mp (show q ∈ S from hq)).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    exact (dstar_joint_dvd_iff_of_modEq n m d q (q % d) (Nat.mod_modEq _ _).symm).mp hdiv
  have hclass (v : ℕ) (hv : v ∈ R) :
      S.filter (fun q => q % d = v) = C v := by
    obtain ⟨hvr, hvdiv⟩ := Finset.mem_filter.mp hv
    have hvmod : v % d = v := Nat.mod_eq_of_lt (Finset.mem_range.mp hvr)
    ext q
    simp only [S, C, Finset.mem_filter, Nat.ModEq, hvmod]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro h
      have he : q ≡ v [MOD d] := by unfold Nat.ModEq; rw [hvmod]; exact h.2
      exact ⟨⟨h.1, (dstar_joint_dvd_iff_of_modEq n m d q v he).mpr hvdiv⟩,h.2⟩
  have hc : (S.card : ℝ) = ∑ v ∈ R, ((C v).card : ℝ) := by
    have he : S.card = ∑ v ∈ R, (C v).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      exact Finset.sum_congr rfl (fun v hv => congrArg Finset.card (hclass v hv))
    simpa only [Nat.cast_sum] using (congrArg (fun k : ℕ => (k : ℝ)) he)
  change |(S.card : ℝ) - (R.card : ℝ) * L| ≤ (R.card : ℝ)
  rw [hc, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ R, |((C v).card : ℝ) - L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ R, (1 : ℝ) := Finset.sum_le_sum (fun v _ =>
      dstar_card_residue_Ico_error a b d v hab hd)
    _ = _ := by simp


/-- The main term and the interval remainder from expanding the Selberg square. -/
noncomputable def dstarJointMainError (n m A B : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
      ∑ d ∈ D, ∑ e ∈ D,
        (w d * w e * (((dstarJointResidues n m (d.lcm e)).card : ℝ) *
          (((B : ℝ) - (A : ℝ)) / (d.lcm e : ℝ))) +
          |w d * w e| * ((dstarJointResidues n m (d.lcm e)).card : ℝ))

private lemma dstar_joint_square_expansion (n m A B : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ q ∈ Finset.Ico A B,
      (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ dstarJointPoly n m q), w d)^2) =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e *
        (((Finset.Ico A B).filter
          (fun q => (d.lcm e : ℤ) ∣ dstarJointPoly n m q)).card : ℝ) := by
  let I := Finset.Ico A B
  let f := fun q d : ℕ => if (d : ℤ) ∣ dstarJointPoly n m q then w d else (0 : ℝ)
  calc
    _ = ∑ q ∈ I, ∑ d ∈ D, ∑ e ∈ D, f q d * f q e := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_filter, pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl
    _ = ∑ d ∈ D, ∑ e ∈ D,
        ∑ q ∈ I, if (d.lcm e : ℤ) ∣ dstarJointPoly n m q then w d * w e else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      refine Finset.sum_congr rfl (fun q _ => ?_)
      have he : (d.lcm e : ℤ) ∣ dstarJointPoly n m q ↔
          (d : ℤ) ∣ dstarJointPoly n m q ∧ (e : ℤ) ∣ dstarJointPoly n m q := by
        simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
      simp only [f, he]
      split <;> rename_i hd <;> split <;> rename_i he' <;> simp [hd, he']
    _ = _ := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A finite joint upper-sieve main term and explicit error for any Selberg weights. -/
lemma dstar_joint_square_le_main_error (n m A B : ℕ) (hAB : A ≤ B)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) :
    (∑ q ∈ Finset.Ico A B,
      (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ dstarJointPoly n m q), w d)^2) ≤
      dstarJointMainError n m A B D w := by
  rw [dstar_joint_square_expansion, dstarJointMainError]
  refine Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => ?_))
  let k := d.lcm e
  let rho := ((dstarJointResidues n m k).card : ℝ)
  let M := rho * (((B : ℝ) - (A : ℝ)) / (k : ℝ))
  let C := (((Finset.Ico A B).filter (fun q => (k : ℤ) ∣ dstarJointPoly n m q)).card : ℝ)
  have herr : |C - M| ≤ rho :=
    dstar_joint_modulus_error n m A B k hAB (Nat.lcm_pos (hD d hd) (hD e he))
  have h : w d * w e * (C - M) ≤ |w d * w e| * rho := calc
    _ ≤ |w d * w e * (C - M)| := le_abs_self _
    _ = _ := by rw [abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
  change w d * w e * C ≤ w d * w e * M + |w d * w e| * rho
  rw [mul_sub] at h
  linarith only [h]

/-- The evaluated upper bound for one switched group. -/
noncomputable def dstarSwitchedGroupUpper (n m t : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  (((dstarSwitchedBucket n m).filter (fun q => q ≤ t ∨ n - q*m ≤ t)).card : ℝ) +
    dstarJointMainError n m 41 (max 41 (dstarSwitchEndpoint n m + 1)) D w

lemma dstar_switched_bucket_le_joint_main_error (n m t : ℕ) (hm : 0 < m)
    (D : Finset ℕ) (w : ℕ → ℝ) (h1 : 1 ∈ D) (hw : w 1 = 1)
    (hD : ∀ d ∈ D, 0 < d)
    (hsupport : ∀ d ∈ D, ∀ r : ℕ, r.Prime → r ∣ d → r ≤ t) :
    ((dstarSwitchedBucket n m).card : ℝ) ≤ dstarSwitchedGroupUpper n m t D w := by
  let R := dstarSwitchEndpoint n m
  let b := max 41 (R + 1)
  have hR : R ≤ (n-2)/m := by
    unfold R dstarSwitchEndpoint
    split
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hI : Finset.Icc 41 R = Finset.Ico 41 b := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    dsimp only [b]
    omega
  have hweight :
      (∑ q ∈ Finset.Icc 41 R, (∑ d ∈ D.filter (fun d => d ∣ q * (n - q*m)), w d)^2) =
        ∑ q ∈ Finset.Ico 41 b, (∑ d ∈ D.filter (fun d : ℕ =>
          (d : ℤ) ∣ dstarJointPoly n m q), w d)^2 := by
    rw [← hI]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hqm : q*m ≤ n := ((Nat.le_div_iff_mul_le hm).mp
      ((Finset.mem_Icc.mp hq).2.trans hR)).trans (Nat.sub_le _ _)
    have hpoly : dstarJointPoly n m q = ((q * (n - q*m) : ℕ) : ℤ) := by
      rw [dstarJointPoly, Nat.cast_mul, Int.natCast_sub hqm, Nat.cast_mul]
      ring
    simp only [hpoly, Int.natCast_dvd_natCast]
  have hmajor := dstar_switched_bucket_le_joint_square n m t hm D w h1 hw hsupport
  have hmain := dstar_joint_square_le_main_error n m 41 b (le_max_left _ _) D hD w
  unfold dstarSwitchedGroupUpper
  rw [hweight] at hmajor
  exact hmajor.trans (add_le_add_right hmain _)

/-- The finite upper-sieve bound for all of the switched large loss groups. -/
lemma dstar_loss_large_le_joint_main_error (n t : ℕ)
    (D : Finset ℕ) (w : ℕ → ℕ → ℝ) (h1 : 1 ∈ D)
    (hw : ∀ m, w m 1 = 1) (hD : ∀ d ∈ D, 0 < d)
    (hsupport : ∀ d ∈ D, ∀ r : ℕ, r.Prime → r ∣ d → r ≤ t) :
    (dstarLossLarge n : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ((n-2)/41),
      dstarSwitchedGroupUpper n m t D (w m) := by
  rw [dstar_loss_large_eq_switched_sum, Nat.cast_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  exact dstar_switched_bucket_le_joint_main_error n m t (Finset.mem_Icc.mp hm).1
    D (w m) h1 (hw m) hD hsupport

/-- Apply the joint square bounds to the whole switched loss. -/
lemma dstar_loss_large_le_joint_squares (n t : ℕ)
    (D : Finset ℕ) (a : ℕ → ℕ → ℝ) (h1 : 1 ∈ D)
    (ha : ∀ m, a m 1 = 1)
    (hsupport : ∀ d ∈ D, ∀ r : ℕ, r.Prime → r ∣ d → r ≤ t) :
    (dstarLossLarge n : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ((n - 2) / 41),
      ((((dstarSwitchedBucket n m).filter (fun q => q ≤ t ∨ n - q*m ≤ t)).card : ℝ) +
        ∑ q ∈ Finset.Icc 41 (dstarSwitchEndpoint n m),
          (∑ d ∈ D.filter (fun d => d ∣ q * (n - q*m)), a m d)^2) := by
  rw [dstar_loss_large_eq_switched_sum, Nat.cast_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  exact dstar_switched_bucket_le_joint_square n m t (Finset.mem_Icc.mp hm).1
    D (a m) h1 (ha m) hsupport

private lemma dstar_density16_eq_one_of_primorial_dvd (n : ℕ) (h30 : 30 ∣ n)
    (hW : 7420738134810 ∣ n) : dstarSieveDensity16 n h30 = 1 := by
  have hP : dstarSievePrimes n 16 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => ?_)
    obtain ⟨hp, hlt, hnot⟩ := dstar_mem_sievePrimes.mp hq
    have htable : ∀ p ∈ (Finset.Ico 2 16).filter Nat.Prime, p ∣ 7420738134810 := by decide
    exact hnot ((htable q (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.two_le, hlt⟩,hp⟩)).trans hW)
  rw [dstar_sieveDensity16_eq_product]
  simp [dstarSieveProduct, hP]

/-- A lower bound exceeding the old budget rules out any upper bound satisfying that budget. -/
lemma dstar_no_old_large_loss_margin (n : ℕ) (h30 : 30 ∣ n)
    (hW : 7420738134810 ∣ n)
    (hloss : (429/1000 : ℝ) * ((dstarSieveBase n).card : ℝ) ≤ (dstarLossLarge n : ℝ)) :
    ¬ ∃ U : ℝ, (dstarLossLarge n : ℝ) ≤ U ∧
      dstarSmallLossBound n h30 + U <
        ((dstarSieveBase n).card : ℝ) * (11/16) - dstarError16 n := by
  rintro ⟨U, hU, hlt⟩
  rw [dstarSmallLossBound, dstar_density16_eq_one_of_primorial_dvd n h30 hW, mul_one,
    dstarError16] at hlt
  have hX : (0 : ℝ) ≤ ((dstarSieveBase n).card : ℝ) := by positivity
  have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
  have hc := mul_le_mul_of_nonneg_right
    (by norm_num : (11/16 : ℝ) - 4811/18480 ≤ 429/1000) hX
  linarith

/-- Keep the exact density at cutoff sixteen in the lower bound. -/
lemma dstar_sifted16_card_ge_density (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInput16 (n - 2)) :
    ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n ≤
      ((dstarSifted n 16).card : ℝ) := by
  let s := dstarBoundingSieve n 16 h30
  have hmain : dstarSieveDensity16 n h30 =
      s.mainSum (dstarRosserLowerWeight (16^4)) := by
    change (∑ d ∈ s.prodPrimes.divisors, (ArithmeticFunction.moebius d : ℝ) * s.nu d) =
      ∑ d ∈ s.prodPrimes.divisors, dstarRosserLowerWeight (16^4) d * s.nu d
    apply Finset.sum_congr rfl
    intro d hd
    rw [dstar_rosser16_eq_moebius ((Nat.dvd_of_mem_divisors hd).trans
      (dstar_prodPrimes16_dvd n h30))]
  exact dstar_sifted_card_ge_of_lower_weights n 16 h30 (dstarRosserLowerWeight (16^4))
    (dstar_rosser16_pointwise n h30) hmain.le (dstar_err16_le n hn hhi h30 hAP)

/-- Only small groups with q not dividing n consume the upper-bound budget. -/
noncomputable def dstarSmallLossBoundActive (n : ℕ) (h30 : 30 ∣ n) : ℝ :=
  ∑ q ∈ dstarSmallLossPrimes.filter (fun q => ¬q ∣ n),
    (((dstarSieveBase n).card : ℝ) / (q.totient : ℝ) * dstarSieveDensity16 n h30 +
      (37/2400 : ℝ) * dstarLogScale (n - 2) + 512)

lemma dstar_loss_small_le_active (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2)) :
    (dstarLossSmall n : ℝ) ≤ dstarSmallLossBoundActive n h30 := by
  have hsplit : dstarLossSmall n =
      ∑ q ∈ dstarSmallLossPrimes.filter (fun q => ¬q ∣ n), dstarBuchstabCount n q := by
    rw [dstarLossSmall, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hqn : q ∣ n
    · rw [dstar_buchstabCount_eq_zero_of_dvd n q (dstar_small_prime_facts hq).1 hqn]
      simp
    · simp [hqn]
  rw [hsplit, Nat.cast_sum, dstarSmallLossBoundActive]
  exact Finset.sum_le_sum (fun q hq =>
    dstar_buchstabCount_small_le n q hn hhi h30 hAP (Finset.mem_filter.mp hq).1)

lemma dstar_target_nonempty_of_large_loss_le_density
    (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2)) (U : ℝ)
    (hlarge : (dstarLossLarge n : ℝ) ≤ U)
    (hmargin : dstarSmallLossBoundActive n h30 + U <
      ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n) :
    ((A n 3000000).filter (fun p => 2 ≤ n - p)).Nonempty := by
  have hL := dstar_sifted16_card_ge_density n hn hhi h30 (dstar_bmor16_of_small hAP)
  have hsmall := dstar_loss_small_le_active n hn hhi h30 hAP
  have hsplit : ((dstarSifted n 16).card : ℝ) =
      ((dstarSifted n 3000000).card : ℝ) + (dstarLossSmall n : ℝ) +
        (dstarLossLarge n : ℝ) := by
    exact_mod_cast dstar_buchstab_card_split_small n
  have hpos : (0 : ℝ) < (dstarSifted n 3000000).card := by linarith
  apply Finset.card_pos.mp
  change 0 < (dstarSifted n 3000000).card
  exact_mod_cast hpos
-- END Dstar large Buchstab loss

-- BEGIN quantitative Buchstab loss

/-- The prime indices of a half-open Buchstab loss interval. -/
def dstarLossPrimesIn (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter Nat.Prime

/-- The number of candidates removed at prime indices in `[a,b)`. -/
def dstarLossIn (n a b : ℕ) : ℕ :=
  ∑ q ∈ dstarLossPrimesIn a b, dstarBuchstabCount n q

private lemma dstar_loss_primes_40_eq_41 (b : ℕ) :
    dstarLossPrimesIn 40 b = dstarLossPrimesIn 41 b := by
  ext q
  simp only [dstarLossPrimesIn, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    have hne : q ≠ 40 := fun he => (by decide : ¬Nat.Prime 40) (he ▸ hp)
    exact ⟨⟨by omega, hhi⟩, hp⟩
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    exact ⟨⟨(by decide : 40 ≤ 41).trans hlo, hhi⟩, hp⟩

lemma dstar_loss_large_eq_range (n : ℕ) :
    dstarLossLarge n = dstarLossIn n 41 3000000 :=
  congrArg (fun Q : Finset ℕ => ∑ q ∈ Q, dstarBuchstabCount n q) (dstar_loss_primes_40_eq_41 3000000)

private lemma dstar_interval_filter_split (f : ℕ → Prop) [DecidablePred f]
    {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    (Finset.Ico a b).filter f = (Finset.Ico a c).filter f ∪ (Finset.Ico c b).filter f := by
  ext q
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨ha, hb⟩, hp⟩
    rcases lt_or_ge q c with hc | hc
    · exact Or.inl ⟨⟨ha, hc⟩, hp⟩
    · exact Or.inr ⟨⟨hc, hb⟩, hp⟩
  · rintro (⟨⟨ha, hc⟩, hp⟩ | ⟨⟨hc, hb⟩, hp⟩)
    · exact ⟨⟨ha, hc.trans_le hcb⟩, hp⟩
    · exact ⟨⟨hac.trans hc, hb⟩, hp⟩

private lemma dstar_interval_filter_disjoint (f : ℕ → Prop) [DecidablePred f] (a c b : ℕ) :
    Disjoint ((Finset.Ico a c).filter f) ((Finset.Ico c b).filter f) := by
  refine Finset.disjoint_left.mpr (fun q hq hq' => ?_)
  exact (not_lt_of_ge (Finset.mem_Ico.mp (Finset.mem_filter.mp hq').1).1)
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2

lemma dstar_loss_in_split (n : ℕ) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    dstarLossIn n a b = dstarLossIn n a c + dstarLossIn n c b := by
  unfold dstarLossIn dstarLossPrimesIn
  rw [dstar_interval_filter_split Nat.Prime hac hcb,
    Finset.sum_union (dstar_interval_filter_disjoint Nat.Prime a c b)]

private lemma dstar_prime_count_le_base_add (n : ℕ) (hn : 0 < n) (hhi : n < 2^65) :
    ((n - 2).primesLE.card : ℝ) ≤ (dstarSieveBase n).card + 64 := by
  have hcard : (n - 2).primesLE.card = (dstarSieveBase n).card +
      ((n - 2).primesLE.filter (fun p => p ∣ n)).card := by
    unfold dstarSieveBase
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := (n-2).primesLE) (fun p => p ∣ n)).symm
  exact_mod_cast hcard.le.trans (Nat.add_le_add_left (dstar_card_excluded_primes_le n hn hhi) _)

/-- For small prime indices a bound in the original progression avoids summing
interval rounding errors over all switched cofactors. -/
lemma dstar_buchstab_count_le_bmor_progression (n q : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (hq : q.Prime) (hqlo : 3 ≤ q) (hqhi : q ≤ 10000) (hAP : dstarBMORInputSmall (n - 2)) :
    (dstarBuchstabCount n q : ℝ) ≤
      (((dstarSieveBase n).card : ℝ) + 64 + (67/80000 : ℝ) * dstarLogScale (n - 2)) /
        ((q - 1 : ℕ) : ℝ) + dstarLogScale (n - 2) / 840 := by
  have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
  have hphi : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hq.one_lt)
  by_cases hqn : q ∣ n
  · rw [dstar_buchstabCount_eq_zero_of_dvd n q hq hqn, Nat.cast_zero]
    positivity
  · have hsub : (dstarSifted n q).filter (fun p => q ∣ n - p) ⊆
        (n - 2).primesLE.filter (fun p => p ≡ n [MOD q]) := by
      intro p hp
      obtain ⟨hp_le, hp_prime, _, _, hdiv⟩ := dstar_mem_buchstab_bucket.mp hp
      refine Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩, ?_⟩
      exact (Nat.modEq_iff_dvd' (hp_le.trans (Nat.sub_le _ _))).mpr hdiv
    obtain ⟨center, hcenter, hAP⟩ := hAP
    have hclass := (abs_le.mp (hAP q n hqlo (hqhi.trans (by decide))
      (hq.coprime_iff_not_dvd.mpr hqn))).2
    rw [Nat.totient_prime hq, dstarBMORSmallCoeff, ite_eq_left hqhi] at hclass
    have hcen : center ≤ ((dstarSieveBase n).card : ℝ) + 64 +
        (67/80000 : ℝ) * dstarLogScale (n - 2) := by
      linarith [(abs_le.mp hcenter).1, dstar_prime_count_le_base_add n hn hhi]
    have hdiv := div_le_div_of_nonneg_right hcen hphi.le
    have hle : (dstarBuchstabCount n q : ℝ) ≤
        ((n - 2).primesLE.filter (fun p => p ≡ n [MOD q])).card := by
      exact_mod_cast (Finset.card_le_card hsub)
    linarith

private def dstarScaledPrimeReciprocal (q : ℕ) : ℕ := 1000000 / (q - 1) + 1

private lemma dstar_prime_reciprocal_le_scaled {q : ℕ} (hq : q.Prime) :
    (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ (dstarScaledPrimeReciprocal q : ℝ) / 1000000 := by
  have hpos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hN : 1000000 ≤ dstarScaledPrimeReciprocal q * (q - 1) :=
    ((Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self (1000000 / (q - 1)))).le
  have hR : (1000000 : ℝ) ≤ (dstarScaledPrimeReciprocal q : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hN
  have hrpos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hpos
  apply (div_le_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 1000000)).mpr
  simpa only [one_mul] using hR

private def dstarTrialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41]

private def dstarTrialPass (q : ℕ) : Bool :=
  dstarTrialDivisors.all (fun r => q == r || q % r != 0)

private def dstarTrialCandidates (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun q => dstarTrialPass q = true)

private lemma dstar_loss_primes_subset_trial (a b : ℕ) :
    dstarLossPrimesIn a b ⊆ dstarTrialCandidates a b := by
  intro q hq
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨hi, ?_⟩
  unfold dstarTrialPass
  rw [List.all_eq_true]
  intro r hr
  have htab : ∀ p ∈ dstarTrialDivisors, p ≠ 1 := by decide
  by_cases he : q = r
  · simp [he]
  · have hnd : ¬r ∣ q := fun hd => ((Nat.dvd_prime hp).mp hd).elim (htab r hr) (he ∘ Eq.symm)
    have hm : q % r ≠ 0 := fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
    simp [hm]

private def dstarLossPrimeStats (a b : ℕ) : ℕ × ℕ :=
  let Q := dstarTrialCandidates a b
  (Q.card, ∑ q ∈ Q, dstarScaledPrimeReciprocal q)

private lemma dstar_loss_prime_stats_split {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    dstarLossPrimeStats a b =
      ((dstarLossPrimeStats a c).1 + (dstarLossPrimeStats c b).1,
        (dstarLossPrimeStats a c).2 + (dstarLossPrimeStats c b).2) := by
  dsimp only [dstarLossPrimeStats, dstarTrialCandidates]
  rw [dstar_interval_filter_split (fun q => dstarTrialPass q = true) hac hcb,
    Finset.card_union_of_disjoint (dstar_interval_filter_disjoint _ a c b),
    Finset.sum_union (dstar_interval_filter_disjoint _ a c b)]

private lemma dstar_loss_in_le_of_prime_stats (n b count scaledSum : ℕ)
    (hn : 0 < n) (hhi : n < 2^65) (hb : b ≤ 10000) (hAP : dstarBMORInputSmall (n - 2))
    (hstats : dstarLossPrimeStats 41 b = (count, scaledSum)) :
    (dstarLossIn n 41 b : ℝ) ≤
      (scaledSum : ℝ) / 1000000 *
        (((dstarSieveBase n).card : ℝ) + 64 + (67/80000 : ℝ) * dstarLogScale (n - 2)) +
      (count : ℝ) * (dstarLogScale (n - 2) / 840) := by
  let Q := dstarTrialCandidates 41 b
  let H := dstarLogScale (n - 2)
  let X' := ((dstarSieveBase n).card : ℝ) + 64 + (67/80000 : ℝ) * H
  have hH : 0 ≤ H := by unfold H dstarLogScale; positivity
  have hX' : 0 ≤ X' := by dsimp only [X']; positivity
  have hc : Q.card = count := congrArg Prod.fst hstats
  have hs : (∑ q ∈ Q, dstarScaledPrimeReciprocal q) = scaledSum := congrArg Prod.snd hstats
  calc
    (dstarLossIn n 41 b : ℝ) = ∑ q ∈ dstarLossPrimesIn 41 b, (dstarBuchstabCount n q : ℝ) := by
      simp only [dstarLossIn, Nat.cast_sum]
    _ ≤ ∑ q ∈ dstarLossPrimesIn 41 b, ((dstarScaledPrimeReciprocal q : ℝ) / 1000000 * X' + H / 840) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      obtain ⟨hiq, hp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ico.mp hiq
      refine (dstar_buchstab_count_le_bmor_progression n q hn hhi hp
        ((by decide : 3 ≤ 41).trans hqlo) (hqhi.le.trans hb) hAP).trans ?_
      have h := mul_le_mul_of_nonneg_right (dstar_prime_reciprocal_le_scaled hp) hX'
      have he : (1 : ℝ) / ((q - 1 : ℕ) : ℝ) * X' = X' / ((q - 1 : ℕ) : ℝ) := by
        rw [div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv]
      rw [he] at h
      exact add_le_add h (le_refl (H / 840))
    _ ≤ ∑ q ∈ Q, ((dstarScaledPrimeReciprocal q : ℝ) / 1000000 * X' + H / 840) :=
      Finset.sum_le_sum_of_subset_of_nonneg (dstar_loss_primes_subset_trial 41 b) (fun q _ _ => by positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        ← Nat.cast_sum, hs, Finset.sum_const, nsmul_eq_mul, hc]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private lemma dstar_loss_prime_stats_41_450 :
    dstarLossPrimeStats 41 450 = (75, 492419) := by
  have step100 : dstarLossPrimeStats 41 100 = (13, 213816) := by decide +kernel
  have step200 : dstarLossPrimeStats 100 200 = (21, 147306) := by decide +kernel
  have through200 : dstarLossPrimeStats 41 200 = (34, 361122) := by
    rw [dstar_loss_prime_stats_split (a := 41) (c := 100) (b := 200) (by decide) (by decide), step100, step200]
    rfl
  have step300 : dstarLossPrimeStats 200 300 = (16, 64087) := by decide +kernel
  have through300 : dstarLossPrimeStats 41 300 = (50, 425209) := by
    rw [dstar_loss_prime_stats_split (a := 41) (c := 200) (b := 300) (by decide) (by decide), through200, step300]
    rfl
  have step400 : dstarLossPrimeStats 300 400 = (16, 46063) := by decide +kernel
  have through400 : dstarLossPrimeStats 41 400 = (66, 471272) := by
    rw [dstar_loss_prime_stats_split (a := 41) (c := 300) (b := 400) (by decide) (by decide), through300, step400]
    rfl
  have step450 : dstarLossPrimeStats 400 450 = (9, 21147) := by decide +kernel
  rw [dstar_loss_prime_stats_split (a := 41) (c := 400) (b := 450) (by decide) (by decide), through400, step450]
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private lemma dstar_loss_prime_stats_450_1800 :
    dstarLossPrimeStats 450 1800 = (191, 199795) := by
  have step500 : dstarLossPrimeStats 450 500 = (8, 16879) := by decide +kernel
  have step600 : dstarLossPrimeStats 500 600 = (14, 25388) := by decide +kernel
  have through600 : dstarLossPrimeStats 450 600 = (22, 42267) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 500) (b := 600) (by decide) (by decide), step500, step600]
    rfl
  have step700 : dstarLossPrimeStats 600 700 = (16, 24908) := by decide +kernel
  have through700 : dstarLossPrimeStats 450 700 = (38, 67175) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 600) (b := 700) (by decide) (by decide), through600, step700]
    rfl
  have step800 : dstarLossPrimeStats 700 800 = (14, 18786) := by decide +kernel
  have through800 : dstarLossPrimeStats 450 800 = (52, 85961) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 700) (b := 800) (by decide) (by decide), through700, step800]
    rfl
  have step900 : dstarLossPrimeStats 800 900 = (15, 17735) := by decide +kernel
  have through900 : dstarLossPrimeStats 450 900 = (67, 103696) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 800) (b := 900) (by decide) (by decide), through800, step900]
    rfl
  have step1000 : dstarLossPrimeStats 900 1000 = (14, 14740) := by decide +kernel
  have through1000 : dstarLossPrimeStats 450 1000 = (81, 118436) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 900) (b := 1000) (by decide) (by decide), through900, step1000]
    rfl
  have step1100 : dstarLossPrimeStats 1000 1100 = (16, 15249) := by decide +kernel
  have through1100 : dstarLossPrimeStats 450 1100 = (97, 133685) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 1000) (b := 1100) (by decide) (by decide), through1000, step1100]
    rfl
  have step1200 : dstarLossPrimeStats 1100 1200 = (12, 10473) := by decide +kernel
  have through1200 : dstarLossPrimeStats 450 1200 = (109, 144158) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 1100) (b := 1200) (by decide) (by decide), through1100, step1200]
    rfl
  have step1300 : dstarLossPrimeStats 1200 1300 = (15, 12011) := by decide +kernel
  have through1300 : dstarLossPrimeStats 450 1300 = (124, 156169) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 1200) (b := 1300) (by decide) (by decide), through1200, step1300]
    rfl
  have step1400 : dstarLossPrimeStats 1300 1400 = (11, 8216) := by decide +kernel
  have through1400 : dstarLossPrimeStats 450 1400 = (135, 164385) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 1300) (b := 1400) (by decide) (by decide), through1300, step1400]
    rfl
  have step1500 : dstarLossPrimeStats 1400 1500 = (17, 11687) := by decide +kernel
  have through1500 : dstarLossPrimeStats 450 1500 = (152, 176072) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 1400) (b := 1500) (by decide) (by decide), through1400, step1500]
    rfl
  have step1600 : dstarLossPrimeStats 1500 1600 = (12, 7727) := by decide +kernel
  have through1600 : dstarLossPrimeStats 450 1600 = (164, 183799) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 1500) (b := 1600) (by decide) (by decide), through1500, step1600]
    rfl
  have step1700 : dstarLossPrimeStats 1600 1700 = (15, 9135) := by decide +kernel
  have through1700 : dstarLossPrimeStats 450 1700 = (179, 192934) := by
    rw [dstar_loss_prime_stats_split (a := 450) (c := 1600) (b := 1700) (by decide) (by decide), through1600, step1700]
    rfl
  have step1800 : dstarLossPrimeStats 1700 1800 = (12, 6861) := by decide +kernel
  rw [dstar_loss_prime_stats_split (a := 450) (c := 1700) (b := 1800) (by decide) (by decide), through1700, step1800]
  rfl

private lemma dstar_loss_prime_stats_41_1800 : dstarLossPrimeStats 41 1800 = (266, 692214) := by
  rw [dstar_loss_prime_stats_split (a := 41) (c := 450) (b := 1800) (by decide) (by decide),
    dstar_loss_prime_stats_41_450, dstar_loss_prime_stats_450_1800]
  rfl

/-- The whole interval in the counterexample is controlled using the existing
BMOR input and a kernel-checked reciprocal sum over its 266 primes. -/
lemma dstar_loss_41_1800_le (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (hAP : dstarBMORInputSmall (n - 2)) :
    (dstarLossIn n 41 1800 : ℝ) ≤
      (693/1000 : ℝ) * ((dstarSieveBase n).card : ℝ) +
        (8/25 : ℝ) * dstarLogScale (n - 2) + 45 := by
  have h := dstar_loss_in_le_of_prime_stats n 1800 266 692214 hn hhi (by decide)
    hAP dstar_loss_prime_stats_41_1800
  have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
  have hX : (0 : ℝ) ≤ (dstarSieveBase n).card := by positivity
  change (dstarLossIn n 41 1800 : ℝ) ≤ (692214/1000000 : ℝ) *
    (((dstarSieveBase n).card : ℝ) + 64 + (67/80000 : ℝ) * dstarLogScale (n - 2)) +
    266 * (dstarLogScale (n - 2) / 840) at h
  linarith only [h, hH, hX]

/-- An initial interval with a strict bound even for the smallest density at sixteen. -/
lemma dstar_loss_41_450_le (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (hAP : dstarBMORInputSmall (n - 2)) :
    (dstarLossIn n 41 450 : ℝ) ≤
      (493/1000 : ℝ) * ((dstarSieveBase n).card : ℝ) +
        (9/100 : ℝ) * dstarLogScale (n - 2) + 32 := by
  have h := dstar_loss_in_le_of_prime_stats n 450 75 492419 hn hhi (by decide)
    hAP dstar_loss_prime_stats_41_450
  have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
  have hX : (0 : ℝ) ≤ (dstarSieveBase n).card := by positivity
  change (dstarLossIn n 41 450 : ℝ) ≤ (492419/1000000 : ℝ) *
    (((dstarSieveBase n).card : ℝ) + 64 + (67/80000 : ℝ) * dstarLogScale (n - 2)) +
    75 * (dstarLogScale (n - 2) / 840) at h
  linarith only [h, hH, hX]

private noncomputable def dstarJointMainCoeff (n m : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e *
    ((dstarJointResidues n m (d.lcm e)).card : ℝ) / (d.lcm e : ℝ)

private noncomputable def dstarJointAbsError (n m : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, |w d * w e| * ((dstarJointResidues n m (d.lcm e)).card : ℝ)

private lemma dstar_joint_main_error_eq (n m A B : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) :
    dstarJointMainError n m A B D w =
      ((B : ℝ) - (A : ℝ)) * dstarJointMainCoeff n m D w + dstarJointAbsError n m D w := by
  unfold dstarJointMainError dstarJointMainCoeff dstarJointAbsError
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

private lemma dstar_joint_main_coeff_nonneg (n m : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d) : 0 ≤ dstarJointMainCoeff n m D w := by
  by_contra! hneg
  let C := dstarJointMainCoeff n m D w
  let E := dstarJointAbsError n m D w
  have hpos : 0 < -C := by linarith only [hneg]
  obtain ⟨N, hN⟩ := exists_nat_gt (E / -C)
  have hprod := (div_lt_iff₀ hpos).mp hN
  have hmain := (Finset.sum_nonneg (fun q (_ : q ∈ Finset.Ico 0 N) =>
    sq_nonneg (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ dstarJointPoly n m q), w d))).trans
      (dstar_joint_square_le_main_error n m 0 N (Nat.zero_le N) D hD w)
  rw [dstar_joint_main_error_eq, Nat.cast_zero, sub_zero] at hmain
  change 0 ≤ (N : ℝ) * C + E at hmain
  linarith only [hmain, hprod]

/-- The unsplit absolute error charges at least one even on a group with no
eligible q. This comes from the `(1,1)` coefficient in the Selberg square. -/
lemma dstar_joint_untrimmed_group_ge_one (n m t : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d) (h1 : 1 ∈ D) (hw : w 1 = 1) :
    1 ≤ dstarSwitchedGroupUpper n m t D w := by
  let F := fun d e : ℕ => |w d * w e| * ((dstarJointResidues n m (d.lcm e)).card : ℝ)
  have hF (d e : ℕ) : 0 ≤ F d e := by dsimp only [F]; positivity
  have hE : 1 ≤ dstarJointAbsError n m D w := calc
    1 = F 1 1 := by
      simp [F, hw, dstarJointResidues, Finset.range_one]
    _ ≤ ∑ e ∈ D, F 1 e := Finset.single_le_sum (fun e _ => hF 1 e) h1
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, F d e := Finset.single_le_sum
      (fun d _ => Finset.sum_nonneg (fun e _ => hF d e)) h1
    _ = _ := rfl
  unfold dstarSwitchedGroupUpper
  rw [dstar_joint_main_error_eq]
  have hB : (41 : ℝ) ≤ ((max 41 (dstarSwitchEndpoint n m + 1) : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left 41 (dstarSwitchEndpoint n m + 1))
  have hM := mul_nonneg (sub_nonneg.mpr hB) (dstar_joint_main_coeff_nonneg n m D w hD)
  have hExc : (0 : ℝ) ≤ ((dstarSwitchedBucket n m).filter
    (fun q => q ≤ t ∨ n - q*m ≤ t)).card := by positivity
  exact hE.trans ((le_add_of_nonneg_left hM).trans (le_add_of_nonneg_left hExc))

lemma dstar_joint_untrimmed_sum_ge_cofactor_count (n t : ℕ) (D : Finset ℕ)
    (w : ℕ → ℕ → ℝ) (hD : ∀ d ∈ D, 0 < d) (h1 : 1 ∈ D) (hw : ∀ m, w m 1 = 1) :
    (((n-2)/41 : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 ((n-2)/41), dstarSwitchedGroupUpper n m t D (w m) := by
  have h := Finset.sum_le_sum (s := Finset.Icc 1 ((n-2)/41)) (f := fun _ => (1 : ℝ))
    (fun m _ => dstar_joint_untrimmed_group_ge_one n m t D (w m) hD h1 (hw m))
  simpa [Nat.card_Icc] using h

/- Möbius weights for a joint sieve on q and n - m*q. -/

/-- The divisors of the wheel carry the ordinary, exact Möbius weights. -/
def dstarJointWheelModulus : ℕ := 30030

noncomputable def dstarJointMobiusWeight (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ)

/-- The residues surviving the joint wheel for the two linear forms. -/
def dstarJointWheelResidues (n m P : ℕ) : Finset ℕ :=
  (Finset.range P).filter (fun v => P.Coprime (dstarJointPoly n m v).natAbs)

lemma dstar_joint_mobius_square (n m P q : ℕ) (hP : 0 < P) :
    (∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℤ) ∣ dstarJointPoly n m q),
      dstarJointMobiusWeight d)^2 =
      if P.Coprime (dstarJointPoly n m q).natAbs then 1 else 0 := by
  let s := (dstarJointPoly n m q).natAbs
  let g := P.gcd s
  have hg : g ≠ 0 := by
    intro hz
    have hd := Nat.gcd_dvd_left P s
    change g ∣ P at hd
    exact hP.ne' (by simpa only [hz, zero_dvd_iff] using hd)
  have hf : P.divisors.filter (fun d : ℕ => (d : ℤ) ∣ dstarJointPoly n m q) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Int.natCast_dvd]
    constructor
    · intro h
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors h.1) h.2, hg⟩
    · intro h
      have hd := Nat.dvd_of_mem_divisors h
      exact ⟨Nat.mem_divisors.mpr ⟨hd.trans (Nat.gcd_dvd_left _ _), hP.ne'⟩,
        hd.trans (Nat.gcd_dvd_right _ _)⟩
  have hmu : (∑ d ∈ g.divisors, dstarJointMobiusWeight d) =
      if g = 1 then 1 else 0 := by
    unfold dstarJointMobiusWeight
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    split <;> norm_num
  rw [hf, hmu]
  change (if g = 1 then (1 : ℝ) else 0)^2 = if g = 1 then 1 else 0
  split <;> norm_num

private lemma dstar_joint_wheel_pass_modEq (n m P q v : ℕ) (h : q ≡ v [MOD P]) :
    P.Coprime (dstarJointPoly n m q).natAbs ↔ P.Coprime (dstarJointPoly n m v).natAbs := by
  let G := fun u => P.gcd (dstarJointPoly n m u).natAbs
  have hdiv {u v : ℕ} (hmod : u ≡ v [MOD P]) : G u ∣ G v := by
    have hd := Nat.gcd_dvd_left P (dstarJointPoly n m u).natAbs
    exact Nat.dvd_gcd hd (Int.natCast_dvd.mp ((dstar_joint_dvd_iff_of_modEq n m (G u) u v
      (Nat.ModEq.of_dvd hd hmod)).mp (Int.natCast_dvd.mpr (Nat.gcd_dvd_right P _))))
  change G q = 1 ↔ G v = 1
  rw [Nat.dvd_antisymm (hdiv h) (hdiv h.symm)]

private lemma dstar_joint_wheel_fibers (n m P a b : ℕ) (hP : 0 < P) :
    ((Finset.Ico a b).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)).card =
      ∑ v ∈ dstarJointWheelResidues n m P,
        ((Finset.Ico a b).filter (fun q => q ≡ v [MOD P])).card := by
  let S := (Finset.Ico a b).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)
  let R := dstarJointWheelResidues n m P
  have hmap : Set.MapsTo (fun q : ℕ => q % P) (↑S : Set ℕ) (↑R : Set ℕ) := by
    intro q hq
    have hpass := (Finset.mem_filter.mp (show q ∈ S from hq)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP),
      (dstar_joint_wheel_pass_modEq n m P q _ (Nat.mod_modEq _ _).symm).mp hpass⟩
  rw [show ((Finset.Ico a b).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)) = S from rfl,
    Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl (fun v hv => congrArg Finset.card ?_)
  have hvlt : v < P := Finset.mem_range.mp (Finset.mem_filter.mp (show v ∈ R from hv)).1
  have hpass := (Finset.mem_filter.mp (show v ∈ R from hv)).2
  ext q
  simp only [S, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hiq, _⟩, hf⟩
    exact ⟨hiq, by change q % P = v % P; simpa only [Nat.mod_eq_of_lt hvlt] using hf⟩
  · rintro ⟨hiq, hmod⟩
    exact ⟨⟨hiq, (dstar_joint_wheel_pass_modEq n m P q v hmod).mpr hpass⟩,
      by change q % P = v % P at hmod; simpa only [Nat.mod_eq_of_lt hvlt] using hmod⟩

/-- The exact integer count, obtained by rounding once per surviving residue class. -/
lemma dstar_joint_wheel_card_eq_ceil (n m P a b : ℕ) (hP : 0 < P) (hab : a ≤ b) :
    (((Finset.Ico a b).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)).card : ℤ) =
      ∑ v ∈ dstarJointWheelResidues n m P,
        (⌈((b : ℚ) - (v : ℚ)) / (P : ℚ)⌉ - ⌈((a : ℚ) - (v : ℚ)) / (P : ℚ)⌉) := by
  rw [dstar_joint_wheel_fibers n m P a b hP, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Nat.Ico_filter_modEq_card a b hP v]
  have h : ((a : ℚ) - (v : ℚ)) / (P : ℚ) ≤ ((b : ℚ) - (v : ℚ)) / (P : ℚ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hab) _) (by positivity)
  exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono h))

/-- An interval of length L has main term L * (# wheel residues) / P.
The signed remainder has absolute value at most the number of wheel residues. -/
lemma dstar_joint_wheel_interval_error (n m P a b : ℕ) (hP : 0 < P) (hab : a ≤ b) :
    |(((Finset.Ico a b).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)).card : ℝ) -
      ((dstarJointWheelResidues n m P).card : ℝ) * (((b : ℝ) - (a : ℝ)) / (P : ℝ))| ≤
      ((dstarJointWheelResidues n m P).card : ℝ) := by
  rw [dstar_joint_wheel_fibers n m P a b hP, Nat.cast_sum,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ dstarJointWheelResidues n m P,
        |(((Finset.Ico a b).filter (fun q => q ≡ v [MOD P])).card : ℝ) -
          (((b : ℝ) - (a : ℝ)) / (P : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ dstarJointWheelResidues n m P, (1 : ℝ) := Finset.sum_le_sum
      (fun v _ => dstar_card_residue_Ico_error a b P v hab hP)
    _ = _ := by simp

private lemma dstar_joint_wheel_complete_blocks (n m P a k : ℕ) (hP : 0 < P) :
    ((Finset.Ico a (a + k*P)).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)).card =
      k * (dstarJointWheelResidues n m P).card := by
  have hp : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have hcasts (v : ℕ) :
      ((↑(a + k*P) : ℚ) - (v : ℚ)) / (P : ℚ) =
        ((a : ℚ) - (v : ℚ)) / (P : ℚ) + ((k : ℤ) : ℚ) := by
    push_cast
    field_simp
    ring
  have he : (((Finset.Ico a (a + k*P)).filter (fun q =>
      P.Coprime (dstarJointPoly n m q).natAbs)).card : ℤ) =
      ((k * (dstarJointWheelResidues n m P).card : ℕ) : ℤ) := by
    rw [dstar_joint_wheel_card_eq_ceil n m P a (a + k*P) hP (Nat.le_add_right _ _)]
    simp_rw [hcasts, Int.ceil_add_intCast, add_sub_cancel_left, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_mul, mul_comm (k : ℤ)]
  exact_mod_cast he

/-- Charge no more than the actual size of the final incomplete block. -/
lemma dstar_joint_wheel_card_le_block_bound (n m P a b : ℕ) (hP : 0 < P) (hab : a ≤ b) :
    ((Finset.Ico a b).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)).card ≤
      ((b-a)/P) * (dstarJointWheelResidues n m P).card +
        min ((b-a)%P) (dstarJointWheelResidues n m P).card := by
  let k := (b-a)/P
  let r := (b-a)%P
  let c := a + k*P
  let R := dstarJointWheelResidues n m P
  let F := fun q => P.Coprime (dstarJointPoly n m q).natAbs
  let S := fun i j : ℕ => (Finset.Ico i j).filter F
  have hb : b = c + r := by
    have hdecompose := Nat.div_add_mod (b-a) P
    change P*k + r = b-a at hdecompose
    dsimp only [c]
    rw [Nat.mul_comm k]
    omega
  have hac : a ≤ c := Nat.le_add_right _ _
  have hcb : c ≤ b := hb.symm ▸ Nat.le_add_right c r
  have hr : r < P := Nat.mod_lt _ hP
  have hsplit : S a b = S a c ∪ S c b := by
    ext q
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    omega
  have hd : Disjoint (S a c) (S c b) := by
    refine Finset.disjoint_left.mpr (fun q hq hq' => ?_)
    exact (not_lt_of_ge (Finset.mem_Ico.mp (Finset.mem_filter.mp hq').1).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
  have hI : (S c b).card ≤ r := by
    have hh := Finset.card_le_card (Finset.filter_subset F (Finset.Ico c b))
    simpa only [Nat.card_Ico, hb, Nat.add_sub_cancel_left] using hh
  have hmap : Set.MapsTo (fun q : ℕ => q%P) (↑(S c b) : Set ℕ) (↑R : Set ℕ) := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP),
      (dstar_joint_wheel_pass_modEq n m P q _ (Nat.mod_modEq _ _).symm).mp
        (Finset.mem_filter.mp hq).2⟩
  have hinj : Set.InjOn (fun q : ℕ => q%P) (↑(S c b) : Set ℕ) := by
    intro q hq v hv hmod
    obtain ⟨hql, hqu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
    obtain ⟨hvl, hvu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1
    have aux (i j : ℕ) (hi : c ≤ i) (hj : j < b) (hij : i ≤ j) (h : i ≡ j [MOD P]) : i = j := by
      have hdiff := (Nat.modEq_iff_dvd' hij).mp h
      have hl : j-i < P := by omega
      have he : j-i = 0 := Nat.eq_zero_of_dvd_of_lt hdiff hl
      omega
    rcases le_total q v with hqv | hvq
    · exact aux q v hql hvu hqv hmod
    · exact (aux v q hvl hqu hvq hmod.symm).symm
  have hk : (S c b).card ≤ R.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun q hq => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      exact hmap hv)
  change (S a b).card ≤ k * R.card + min r R.card
  rw [hsplit, Finset.card_union_of_disjoint hd, dstar_joint_wheel_complete_blocks n m P a k hP]
  exact Nat.add_le_add_left (le_min hI hk) _

/-- Cofactors that can occur when the least prime factor is at least `a`. -/
def dstarSwitchCofactors (n a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((n - 2) / a)).filter (fun m => n.Coprime m ∧ (m = 1 ∨ a ≤ m.minFac))

private lemma dstar_cofactor_coprime {n m q : ℕ} (hprod : q * m ≤ n)
    (hp : (n - q * m).Prime) (hpn : ¬(n - q * m) ∣ n) : n.Coprime m :=
  Nat.Coprime.coprime_dvd_right (dvd_mul_left m q)
    ((Nat.coprime_self_sub_right hprod).mp (hp.coprime_iff_not_dvd.mpr hpn).symm)

/-- The switched identity can omit every cofactor that fails either necessary condition. -/
lemma dstar_loss_in_eq_active_switch (n a b : ℕ) (ha : 41 ≤ a) :
    dstarLossIn n a b = ∑ m ∈ dstarSwitchCofactors n a,
      (dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m).card := by
  let Q := dstarLossPrimesIn a b
  change (∑ q ∈ Q, ((dstarSifted n q).filter (fun p => q ∣ n - p)).card) = _
  have hQ : ∀ q ∈ Q, q.Prime ∧ 41 ≤ q := by
    intro q hq
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hq
    exact ⟨hp, ha.trans (Finset.mem_Ico.mp hi).1⟩
  rw [dstar_switch_counts n Q hQ]
  symm
  refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
  · have hm' : m ∈ Finset.Icc 1 ((n - 2) / a) := (Finset.mem_filter.mp hm).1
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm'
    exact Finset.mem_Icc.mpr ⟨hl, hu.trans (Nat.div_le_div_left ha (by decide))⟩
  · apply Finset.card_eq_zero.mpr
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => ?_)
    obtain ⟨hqQ, hprod, hp, hpn, hfac⟩ := Finset.mem_filter.mp hq
    have haq : a ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hqQ).1).1
    have hpa : a * m ≤ n - 2 := (Nat.mul_le_mul_right _ haq).trans hprod
    have hap : 0 < a := (by decide : 0 < 41).trans_le ha
    apply hnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
      (Nat.le_div_iff_mul_le hap).mpr (by simpa only [Nat.mul_comm m a] using hpa)⟩,
      dstar_cofactor_coprime (hprod.trans (Nat.sub_le _ _)) hp hpn, hfac.imp_right haq.trans⟩

/-- The right endpoint, excluded, for the q-interval of one cofactor. -/
def dstarJointWheelEnd (n m a b : ℕ) : ℕ :=
  let R := min (b - 1) ((n - 2) / m)
  max a ((if m = 1 then R else min R m.minFac) + 1)

def dstarJointWheelCandidates (n m a b : ℕ) : Finset ℕ :=
  (Finset.Ico a (dstarJointWheelEnd n m a b)).filter (fun q =>
    dstarJointWheelModulus.Coprime (dstarJointPoly n m q).natAbs)

private lemma dstar_gt13_coprime_wheel {p : ℕ} (hp : p.Prime) (hgt : 13 < p) :
    dstarJointWheelModulus.Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have hm : p ∈ dstarJointWheelModulus.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hd, by decide⟩
  let P : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hin : dstarJointWheelModulus = ∏ r ∈ P, r := by decide
  have hP : ∀ r ∈ P, Nat.Prime r := by decide
  rw [hin, Nat.primeFactors_prod hP] at hm
  have htab : ∀ r ∈ P, r ≤ 13 := by decide
  exact (not_le_of_gt hgt) (htab p hm)

private lemma dstar_switched_nonexceptional_subset_wheel (n m a b : ℕ) (ha : 41 ≤ a)
    (hm : 0 < m) :
    ((dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m).filter (fun q => 13 < n - q*m)) ⊆
      dstarJointWheelCandidates n m a b := by
  intro q hq
  obtain ⟨hq, hpgt⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqQ, hprod, hp, _, hfac⟩ := Finset.mem_filter.mp hq
  obtain ⟨hi, hqPrime⟩ := Finset.mem_filter.mp hqQ
  obtain ⟨hqa, hqb⟩ := Finset.mem_Ico.mp hi
  have hR : q ≤ min (b - 1) ((n - 2) / m) := le_min (by omega)
    ((Nat.le_div_iff_mul_le hm).mpr hprod)
  have hend : q < dstarJointWheelEnd n m a b := by
    refine lt_of_lt_of_le (Nat.lt_succ_of_le ?_) (le_max_right _ _)
    split
    · exact hR
    · rename_i hne
      exact le_min hR (hfac.resolve_left hne)
  have hpoly : (dstarJointPoly n m q).natAbs = q * (n - q*m) := by
    have hh : q * m ≤ n := hprod.trans (Nat.sub_le _ _)
    rw [← Int.natAbs_natCast (q * (n - q*m)), dstarJointPoly, Nat.cast_mul, Int.natCast_sub hh,
      Nat.cast_mul, mul_comm (m : ℤ)]
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqa, hend⟩, by
    rw [hpoly]
    exact (dstar_gt13_coprime_wheel hqPrime ((by decide : 13 < 41).trans_le (ha.trans hqa))).mul_right
      (dstar_gt13_coprime_wheel hp hpgt)⟩

private lemma dstar_switched_exception_count_le_primesLE (n a b t : ℕ) :
    (∑ m ∈ dstarSwitchCofactors n a,
      ((dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m).filter (fun q => n - q*m ≤ t)).card) ≤ (t.primesLE.filter (fun p => ¬p ∣ n)).card := by
  let M := dstarSwitchCofactors n a
  let B := fun m => (dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m).filter
    (fun q => n - q*m ≤ t)
  let f := fun s : Σ _ : ℕ, ℕ => n - s.2*s.1
  let P := t.primesLE.filter (fun p => ¬p ∣ n)
  have hdata (s : Σ _ : ℕ, ℕ) (hs : s ∈ M.sigma B) :
      (f s).Prime ∧ ¬f s ∣ n ∧ f s ≤ t ∧ s.2 = (n - f s).minFac ∧
        s.2 * s.1 = n - f s := by
    obtain ⟨hm, hq⟩ := Finset.mem_sigma.mp hs
    obtain ⟨hq, hple⟩ := Finset.mem_filter.mp hq
    obtain ⟨hQ, hprod, hp, hpn, hfac⟩ := Finset.mem_filter.mp hq
    have hmpos : 0 < s.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hqprime := (Finset.mem_filter.mp hQ).2
    have hsub : n - f s = s.2 * s.1 := Nat.sub_sub_self (hprod.trans (Nat.sub_le _ _))
    have heq : s.2 = (s.2 * s.1).minFac := le_antisymm
      ((dstar_minFac_mul_iff hqprime hmpos).mpr hfac)
      (Nat.minFac_le_of_dvd hqprime.two_le (dvd_mul_right s.2 s.1))
    exact ⟨hp, hpn, hple, hsub ▸ heq, hsub.symm⟩
  have hmap : Set.MapsTo f (↑(M.sigma B) : Set (Σ _ : ℕ, ℕ)) (↑P : Set ℕ) := by
    intro s hs
    rcases hdata s hs with ⟨hp, hpn, hple, _, _⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hple, hp⟩, hpn⟩
  have hinj : Set.InjOn f (↑(M.sigma B) : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨m, q⟩ hs ⟨m', q'⟩ ht he
    obtain ⟨_, _, _, hq, hm⟩ := hdata ⟨m, q⟩ hs
    obtain ⟨_, _, _, hq', hm'⟩ := hdata ⟨m', q'⟩ ht
    rw [he, ← hq'] at hq
    change q = q' at hq
    subst q'
    rw [he, ← hm'] at hm
    change q * m = q * m' at hm
    have hQ := (Finset.mem_filter.mp (Finset.mem_filter.mp
      ((Finset.mem_sigma.mp hs).2)).1).1
    have hqpos := (Finset.mem_filter.mp hQ).2.pos
    rw [Nat.eq_of_mul_eq_mul_left hqpos hm]
  calc
    _ = (M.sigma B).card := (Finset.card_sigma M B).symm
    _ ≤ ((M.sigma B).image f).card := (Finset.card_image_of_injOn hinj).ge
    _ ≤ P.card := Finset.card_le_card (fun v hv => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
      exact hmap hs)

private lemma dstar_switched_exception_count_le (n a b : ℕ) (h30 : 30 ∣ n) :
    (∑ m ∈ dstarSwitchCofactors n a,
      ((dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m).filter (fun q => n - q*m ≤ 13)).card) ≤ 3 := by
  refine (dstar_switched_exception_count_le_primesLE n a b 13).trans ?_
  have hsub : ((13 : ℕ).primesLE.filter (fun p => ¬p ∣ n)) ⊆ ({7, 11, 13} : Finset ℕ) := by
    intro p hp
    obtain ⟨hp, hpn⟩ := Finset.mem_filter.mp hp
    have htab : ∀ p ∈ (13 : ℕ).primesLE, p ∣ 30 ∨ p ∈ ({7, 11, 13} : Finset ℕ) := by decide
    exact (htab p hp).resolve_left (fun h => hpn (h.trans h30))
  exact (Finset.card_le_card hsub).trans (by decide)

/-- A concrete joint-wheel upper bound. The small-prime exceptions are charged
once across all cofactors and empty cofactors are excluded before summation. -/
def dstarLossWheelBound (n a b : ℕ) : ℕ :=
  3 + ∑ m ∈ dstarSwitchCofactors n a, (dstarJointWheelCandidates n m a b).card

lemma dstar_loss_in_le_joint_wheel (n a b : ℕ) (ha : 41 ≤ a) (h30 : 30 ∣ n) :
    dstarLossIn n a b ≤ dstarLossWheelBound n a b := by
  rw [dstar_loss_in_eq_active_switch n a b ha, dstarLossWheelBound]
  let Q := dstarLossPrimesIn a b
  calc
    _ = ∑ m ∈ dstarSwitchCofactors n a,
        (((dstarSwitchedBucketOn Q n m).filter (fun q => n - q*m ≤ 13)).card +
          ((dstarSwitchedBucketOn Q n m).filter (fun q => 13 < n - q*m)).card) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simpa only [not_le] using (Finset.card_filter_add_card_filter_not
        (s := dstarSwitchedBucketOn Q n m) (fun q => n - q*m ≤ 13)).symm
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      refine Nat.add_le_add (dstar_switched_exception_count_le n a b h30)
        (Finset.sum_le_sum (fun m hm => ?_))
      exact Finset.card_le_card (dstar_switched_nonexceptional_subset_wheel n m a b ha
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)

/-- The elementary scale comparison once the ordinary prime-count lower bound
`x / log x ≤ π(x)` is supplied at `x = n - 2`. -/
lemma dstar_base_card_ge_log_scale (n : ℕ) (hn : 4000000000000000000 < n) (hhi : n < 2^65)
    (hpi : ((n - 2 : ℕ) : ℝ) / Real.log ((n - 2 : ℕ) : ℝ) ≤ ((n - 2).primesLE.card : ℝ)) :
    40 * dstarLogScale (n - 2) + 10000000 ≤ ((dstarSieveBase n).card : ℝ) := by
  let x : ℝ := ((n - 2 : ℕ) : ℝ)
  let L := Real.log x
  let H := dstarLogScale (n - 2)
  have hN : (3999999999999999999 : ℕ) ≤ n - 2 := by omega
  have hxlo : (3999999999999999999 : ℝ) ≤ x := by
    dsimp only [x]
    exact_mod_cast hN
  have hxpos : 0 < x := by linarith
  have hLlo : (41 : ℝ) < L := by
    change (41 : ℝ) < Real.log x
    apply (Real.lt_log_iff_exp_lt hxpos).mpr
    calc
      Real.exp 41 = (Real.exp 1)^41 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (11/4 : ℝ)^41 := pow_le_pow_left₀ (Real.exp_nonneg _) (by
        linarith [Real.exp_one_lt_d9]) _
      _ < _ := lt_of_lt_of_le (by norm_num : (11/4 : ℝ)^41 < 3999999999999999999) hxlo
  have hLhi : L < 50 := by
    change Real.log x < 50
    apply (Real.log_lt_iff_lt_exp hxpos).mpr
    have hxhiN : n - 2 ≤ 2^65 := (Nat.sub_le n 2).trans hhi.le
    have hxhi : x ≤ ((2 : ℝ)^65) := by
      dsimp only [x]
      exact_mod_cast hxhiN
    calc
      x ≤ (2 : ℝ)^65 := hxhi
      _ < (5/2 : ℝ)^50 := by norm_num
      _ ≤ (Real.exp 1)^50 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp 50 := by rw [← Real.exp_nat_mul]; norm_num
  have hLpos : 0 < L := by linarith
  have hbig : (10000064 : ℝ) ≤ H := by
    change (10000064 : ℝ) ≤ x / L^2
    have hs : L^2 ≤ (50 : ℝ)^2 := pow_le_pow_left₀ hLpos.le hLhi.le _
    exact (le_div_iff₀ (pow_pos hLpos _)).mpr (by linarith)
  have hLH : L * H = x / L := by
    change L * (x / L^2) = x / L
    field_simp [hLpos.ne']
  have hmul : (41 : ℝ) * H ≤ L * H := mul_le_mul_of_nonneg_right hLlo.le (by linarith)
  have hpr := dstar_prime_count_le_base_add n (by omega) hhi
  change x / L ≤ ((n - 2).primesLE.card : ℝ) at hpi
  change 40 * H + 10000000 ≤ _
  linarith

private lemma dstar_sieveDensity16_ge (n : ℕ) (h30 : 30 ∣ n) :
    (11/16 : ℝ) ≤ dstarSieveDensity16 n h30 := by
  let s := dstarBoundingSieve n 16 h30
  have he : s.mainSum (dstarRosserLowerWeight (16^4)) = dstarSieveDensity16 n h30 := by
    change (∑ d ∈ s.prodPrimes.divisors, dstarRosserLowerWeight (16^4) d * s.nu d) =
      ∑ d ∈ s.prodPrimes.divisors, (ArithmeticFunction.moebius d : ℝ) * s.nu d
    exact Finset.sum_congr rfl (fun d hd => congrArg (fun r : ℝ => r * s.nu d)
      (dstar_rosser16_eq_moebius ((Nat.dvd_of_mem_divisors hd).trans (dstar_prodPrimes16_dvd n h30))))
  rw [← he]
  exact dstar_main16_ge n h30

private lemma dstar_small_loss_bound_active_le (n : ℕ) (h30 : 30 ∣ n) :
    dstarSmallLossBoundActive n h30 ≤ dstarSmallLossBound n h30 := by
  let F := fun q : ℕ => ((dstarSieveBase n).card : ℝ) / (q.totient : ℝ) *
    dstarSieveDensity16 n h30 + (37/2400 : ℝ) * dstarLogScale (n - 2) + 512
  unfold dstarSmallLossBoundActive
  change (∑ q ∈ dstarSmallLossPrimes.filter (fun q => ¬q ∣ n), F q) ≤ _
  have hF (q : ℕ) : 0 ≤ F q := by
    have hV := dstar_sieveDensity16_nonneg n h30
    have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
    dsimp only [F]
    positivity
  calc
    _ ≤ ∑ q ∈ dstarSmallLossPrimes, F q := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun q _ _ => hF q)
    _ = _ := by
      rw [dstar_small_primes_eq]
      have h17 : (17 : ℕ).totient = 16 := by decide
      have h19 : (19 : ℕ).totient = 18 := by decide
      have h23 : (23 : ℕ).totient = 22 := by decide
      have h29 : (29 : ℕ).totient = 28 := by decide
      have h31 : (31 : ℕ).totient = 30 := by decide
      have h37 : (37 : ℕ).totient = 36 := by decide
      norm_num [F, Finset.sum_insert, h17, h19, h23, h29, h31, h37, dstarSmallLossBound]
      ring

/-- One split point for the corrected density reduction. The two upper bounds
are supplied independently for their respective half-open intervals. -/
lemma dstar_target_nonempty_of_split_large_loss
    (n c : ℕ) (hc : 41 ≤ c) (hcz : c ≤ 3000000)
    (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (U V : ℝ) (hU : (dstarLossIn n 41 c : ℝ) ≤ U) (hV : (dstarLossIn n c 3000000 : ℝ) ≤ V)
    (hmargin : dstarSmallLossBoundActive n h30 + (U + V) <
      ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n) :
    ((A n 3000000).filter (fun p => 2 ≤ n - p)).Nonempty := by
  apply dstar_target_nonempty_of_large_loss_le_density n hn hhi h30 hAP (U + V) _ hmargin
  rw [dstar_loss_large_eq_range, dstar_loss_in_split n hc hcz, Nat.cast_add]
  exact add_le_add hU hV

/-- The numerical prefix estimate leaves a single upper bound for the remaining tail. -/
lemma dstar_target_nonempty_of_tail_1800
    (n : ℕ) (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (U : ℝ) (htail : (dstarLossIn n 1800 3000000 : ℝ) ≤ U)
    (hmargin : dstarSmallLossBoundActive n h30 +
      (((693/1000 : ℝ) * ((dstarSieveBase n).card : ℝ) +
        (8/25 : ℝ) * dstarLogScale (n - 2) + 45) + U) <
        ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n) :
    ((A n 3000000).filter (fun p => 2 ≤ n - p)).Nonempty := by
  exact dstar_target_nonempty_of_split_large_loss n 1800 (by decide) (by decide) hn hhi h30 hAP
    _ U (dstar_loss_41_1800_le n hn hhi hAP) htail hmargin

/-- A uniformly strict comparison for the first 75 large-prime groups. -/
lemma dstar_prefix_450_strict_margin
    (n : ℕ) (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (hscale : 40 * dstarLogScale (n - 2) + 10000000 ≤ ((dstarSieveBase n).card : ℝ)) :
    dstarSmallLossBoundActive n h30 + (dstarLossIn n 41 450 : ℝ) +
        ((dstarSieveBase n).card : ℝ) / 100 <
      ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n := by
  have hpref := dstar_loss_41_450_le n hn hhi hAP
  have hsmall := dstar_small_loss_bound_active_le n h30
  have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
  have hX := (show (0 : ℝ) ≤ (dstarSieveBase n).card by positivity)
  have hV := mul_le_mul_of_nonneg_left (dstar_sieveDensity16_ge n h30) hX
  rw [dstarSmallLossBound] at hsmall
  rw [dstarError16]
  linarith only [hpref, hsmall, hscale, hV, hH]

private lemma dstar_small_loss_bound_active_eq_zero (n : ℕ) (h30 : 30 ∣ n)
    (hW : 7420738134810 ∣ n) : dstarSmallLossBoundActive n h30 = 0 := by
  have H : (dstarSmallLossPrimes.filter (fun q => ¬q ∣ n)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => ?_)
    obtain ⟨hp, hqn⟩ := Finset.mem_filter.mp hq
    have htab : ∀ p ∈ dstarSmallLossPrimes, p ∣ 7420738134810 := by
      rw [dstar_small_primes_eq]
      decide
    exact hqn ((htab q hp).trans hW)
  simp only [dstarSmallLossBoundActive, H, Finset.sum_empty]

/-- On the family used to disprove the old margin, the entire prefix fits and
leaves a strict reserve of at least 29 percent of the base count. -/
lemma dstar_prefix_1800_strict_margin_of_primorial_dvd
    (n : ℕ) (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (hW : 7420738134810 ∣ n)
    (hscale : 40 * dstarLogScale (n - 2) + 10000000 ≤ ((dstarSieveBase n).card : ℝ)) :
    dstarSmallLossBoundActive n h30 + (dstarLossIn n 41 1800 : ℝ) +
        (29/100 : ℝ) * ((dstarSieveBase n).card : ℝ) <
      ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n := by
  have hpref := dstar_loss_41_1800_le n hn hhi hAP
  have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
  rw [dstar_small_loss_bound_active_eq_zero n h30 hW,
    dstar_density16_eq_one_of_primorial_dvd n h30 hW, dstarError16]
  linarith only [hpref, hscale, hH]

-- END quantitative Buchstab loss

-- BEGIN averaged Buchstab loss
/-- Prime indices with potentially nonempty Buchstab groups. -/
def dstarActiveLossPrimes (n a b : ℕ) : Finset ℕ :=
  (dstarLossPrimesIn a b).filter (fun q => ¬q ∣ n)

lemma dstar_loss_in_eq_sum_active (n a b : ℕ) :
    dstarLossIn n a b = ∑ q ∈ dstarActiveLossPrimes n a b, dstarBuchstabCount n q := by
  rw [dstarLossIn, dstarActiveLossPrimes, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  by_cases hqn : q ∣ n
  · rw [ite_eq_right (not_not.mpr hqn),
      dstar_buchstabCount_eq_zero_of_dvd n q (Finset.mem_filter.mp hq).2 hqn]
  · rw [ite_eq_left hqn]

private lemma dstar_mem_active_loss_primes {n a b q : ℕ}
    (hq : q ∈ dstarActiveLossPrimes n a b) : a ≤ q ∧ q < b ∧ q.Prime ∧ ¬q ∣ n := by
  obtain ⟨hq', hqn⟩ := Finset.mem_filter.mp hq
  obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hq'
  exact ⟨(Finset.mem_Ico.mp hI).1, (Finset.mem_Ico.mp hI).2, hp, hqn⟩

private lemma dstar_buchstab_count_le_progression_sifted (n w q : ℕ) (hw : w ≤ q)
    (h30 : 30 ∣ n) :
    (dstarBuchstabCount n q : ℝ) ≤ (dstarProgressionBucketSieve n w q h30).siftedSum := by
  rw [dstar_progression_bucket_siftedSum]
  have hsub : dstarSifted n q ⊆ dstarSifted n w := by
    intro p hp
    rw [dstar_sifted_eq_filter_minFac] at hp ⊢
    obtain ⟨hB, hq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hB, hw.trans hq⟩
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

private lemma dstar_prime_lt_of_dvd_sieveProduct {n w r : ℕ} (hr : r.Prime)
    (hd : r ∣ dstarSieveProduct n w) (h30 : 30 ∣ n) : r < w := by
  have hpos : dstarSieveProduct n w ≠ 0 := (dstarBoundingSieve n w h30).prodPrimes_ne_zero
  have hm : r ∈ (dstarSieveProduct n w).primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hd, hpos⟩
  rw [dstarSieveProduct, Nat.primeFactors_prod (fun p hp => (dstar_mem_sievePrimes.mp hp).1)] at hm
  exact (dstar_mem_sievePrimes.mp hm).2.1

private lemma dstar_coprime_of_dvd_presieve {n w q d : ℕ} (hq : q.Prime) (hw : w ≤ q)
    (hd : d ∣ dstarSieveProduct n w) (h30 : 30 ∣ n) : q.Coprime d :=
  hq.coprime_iff_not_dvd.mpr (fun h => (not_lt_of_ge hw) (dstar_prime_lt_of_dvd_sieveProduct hq
    (h.trans hd) h30))

/-- Discrepancy of one reduced progression in the shifted prime base. -/
noncomputable def dstarAPRem (n r : ℕ) : ℝ :=
  (((dstarSieveBase n).filter (fun p => p ≡ n [MOD r])).card : ℝ) -
    ((dstarSieveBase n).card : ℝ) / (r.totient : ℝ)

private lemma dstar_rem_eq_apRem (n w r : ℕ) (h30 : 30 ∣ n) :
    (dstarBoundingSieve n w h30).rem r = dstarAPRem n r :=
  dstar_boundingSieve_rem n w r h30

/-- The retained sieve divisors for the three prefix ranges. -/
private def dstarPresieveModuli (w : ℕ) : Finset ℕ :=
  if w = 16 then dstarModuli16.erase 1001 else if w = 12 then {1, 7, 11, 77} else {1, 7}

private noncomputable def dstarPresieveRatio (w : ℕ) : ℝ :=
  if w = 16 then 496 / 495 else if w = 12 then 12 / 11 else 40 / 33

/-- At cutoff 16, drop the triple term of the upper Bonferroni sum. -/
private noncomputable def dstarPresieveWeight (w d : ℕ) : ℝ :=
  dstarSmallUpperWeight d + if w = 16 ∧ d = 1001 then 1 else 0

private lemma dstar_presieve_weight_upper (w : ℕ) :
    BoundingSieve.IsUpperMoebius (dstarPresieveWeight w) := by
  intro m
  refine (dstar_small_upper_weight m).trans (Finset.sum_le_sum (fun d _ => ?_))
  apply le_add_of_nonneg_right
  split <;> norm_num

private lemma dstar_moebius_1001 : ArithmeticFunction.moebius 1001 = -1 := by
  have hp : (1001 : ℕ) = 7 * 11 * 13 := by decide
  rw [hp, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide)]
  rw [ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7),
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 11),
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 13)]
  norm_num

private lemma dstar_presieve_weight_abs_le (w d : ℕ) : |dstarPresieveWeight w d| ≤ 1 := by
  unfold dstarPresieveWeight dstarSmallUpperWeight
  split
  · rename_i h
    rw [h.2, dstar_moebius_1001]
    norm_num
  · rw [add_zero]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

private lemma dstar_sievePrimes16_subset (n : ℕ) (h30 : 30 ∣ n) :
    dstarSievePrimes n 16 ⊆ dstarPrimes16 := by
  have he : ((Finset.Ico 2 16).filter Nat.Prime).filter (fun p => ¬p ∣ (30 : ℕ)) =
      dstarPrimes16 := by decide
  rw [← he]
  intro p h
  obtain ⟨hp, hp16, hpn⟩ := dstar_mem_sievePrimes.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.two_le, hp16⟩, hp⟩,
    fun hd => hpn (hd.trans h30)⟩

private lemma dstar_sievePrimes_eq_filter16 (n w : ℕ) (hw : w ≤ 16) :
    dstarSievePrimes n w = (dstarSievePrimes n 16).filter (fun p => p < w) := by
  ext p
  simp only [Finset.mem_filter, dstar_mem_sievePrimes]
  exact ⟨fun h => ⟨⟨h.1, h.2.1.trans_le hw, h.2.2⟩, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩

private lemma dstar_presieve_zero_of_not_mem (n w d : ℕ) (h30 : 30 ∣ n)
    (hw : w = 8 ∨ w = 12 ∨ w = 16) (hd : d ∣ dstarSieveProduct n w)
    (hmem : d ∉ dstarPresieveModuli w) : dstarPresieveWeight w d = 0 := by
  have hw16 : w ≤ 16 := by omega
  have hsub : dstarSievePrimes n w ⊆ dstarPrimes16.filter (fun p => p < w) := by
    rw [dstar_sievePrimes_eq_filter16 n w hw16]
    exact Finset.filter_subset_filter _ (dstar_sievePrimes16_subset n h30)
  have hprod : dstarSieveProduct n w ∣ ∏ p ∈ dstarPrimes16.filter (fun p => p < w), p :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  let P := ∏ p ∈ dstarPrimes16.filter (fun p => p < w), p
  change dstarSieveProduct n w ∣ P at hprod
  have hP : P ≠ 0 := by rcases hw with rfl | rfl | rfl <;> decide
  have hdP : d ∈ P.divisors := Nat.mem_divisors.mpr ⟨hd.trans hprod, hP⟩
  have he : P.divisors = if w = 16 then dstarModuli16 else dstarPresieveModuli w := by
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  rw [he] at hdP
  by_cases hv : w = 16
  · subst w
    rw [ite_eq_left (rfl : (16 : ℕ) = 16)] at hdP
    have hd' : d = 1001 := by
      by_contra hne
      apply hmem
      exact Finset.mem_erase.mpr ⟨hne, hdP⟩
    subst d
    norm_num [dstarPresieveWeight, dstarSmallUpperWeight, dstar_moebius_1001]
  · rw [ite_eq_right hv] at hdP
    exact (hmem hdP).elim

private lemma dstar_presieve_density_eq (n w : ℕ) (h30 : 30 ∣ n) :
    (dstarBoundingSieve n w h30).mainSum dstarSmallUpperWeight =
      ∏ p ∈ dstarSievePrimes n w, (1 - (p.totient : ℝ)⁻¹) := by
  let s := dstarBoundingSieve n w h30
  have he : s.prodPrimes.primeFactors = dstarSievePrimes n w := by
    change (dstarSieveProduct n w).primeFactors = _
    exact Nat.primeFactors_prod (fun p hp => (dstar_mem_sievePrimes.mp hp).1)
  rw [← he]
  exact (s.nu_mult.prodPrimeFactors_one_sub s.nu s.prodPrimes_ne_zero).symm

private lemma dstar_presieve_main_comparison (n w : ℕ) (h30 : 30 ∣ n)
    (hw : w = 8 ∨ w = 12 ∨ w = 16) :
    (dstarBoundingSieve n w h30).mainSum (dstarPresieveWeight w) ≤
      dstarPresieveRatio w * dstarSieveDensity16 n h30 := by
  let T := dstarSievePrimes n 16
  have hT : T ∈ dstarPrimes16.powerset := Finset.mem_powerset.mpr (dstar_sievePrimes16_subset n h30)
  have htab : ∀ S ∈ dstarPrimes16.powerset,
      (∏ p ∈ S.filter (fun p => p < 8), (1 - (p.totient : ℚ)⁻¹)) ≤
        (40/33 : ℚ) * ∏ p ∈ S, (1 - (p.totient : ℚ)⁻¹) ∧
      (∏ p ∈ S.filter (fun p => p < 12), (1 - (p.totient : ℚ)⁻¹)) ≤
        (12/11 : ℚ) * ∏ p ∈ S, (1 - (p.totient : ℚ)⁻¹) := by decide +kernel
  have hdensity : dstarSieveDensity16 n h30 = ∏ p ∈ T, (1 - (p.totient : ℝ)⁻¹) :=
    dstar_presieve_density_eq n 16 h30
  have he (u : ℕ) (hu : u ≠ 16) : dstarPresieveWeight u = dstarSmallUpperWeight := by
    funext d
    simp [dstarPresieveWeight, hu]
  rcases hw with rfl | rfl | rfl
  · rw [he 8 (by decide), dstar_presieve_density_eq, dstar_sievePrimes_eq_filter16 n 8 (by decide),
      hdensity]
    have ht := Rat.cast_le (K := ℝ).mpr (htab T hT).1
    push_cast at ht
    exact ht
  · rw [he 12 (by decide), dstar_presieve_density_eq, dstar_sievePrimes_eq_filter16 n 12 (by decide),
      hdensity]
    have ht := Rat.cast_le (K := ℝ).mpr (htab T hT).2
    push_cast at ht
    exact ht
  · let s := dstarBoundingSieve n 16 h30
    have hφ : (1001 : ℕ).totient = 720 := by decide +kernel
    have hcorr : (∑ d ∈ s.prodPrimes.divisors, if d = 1001 then s.nu d else 0) ≤ (1/720 : ℝ) := by
      rw [Finset.sum_ite_eq']
      split
      · change ((1001 : ℕ).totient : ℝ)⁻¹ ≤ 1/720
        norm_num [hφ]
      · norm_num
    have hex : s.mainSum (dstarPresieveWeight 16) = dstarSieveDensity16 n h30 +
        ∑ d ∈ s.prodPrimes.divisors, if d = 1001 then s.nu d else 0 := by
      change (∑ d ∈ s.prodPrimes.divisors, dstarPresieveWeight 16 d * s.nu d) =
        (∑ d ∈ s.prodPrimes.divisors, dstarSmallUpperWeight d * s.nu d) + _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      by_cases heq : d = 1001 <;> simp [dstarPresieveWeight, heq, add_mul]
    change s.mainSum (dstarPresieveWeight 16) ≤ (496/495 : ℝ) * dstarSieveDensity16 n h30
    rw [hex]
    linarith only [hcorr, dstar_sieveDensity16_ge n h30]

private def dstarPresieveErrorUnits (q d : ℕ) : ℕ := if q*d ≤ 10000 then 53 else 275

private lemma dstar_presieve_rem_bound (n w q d : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2)) (hq : q.Prime) (hqlo : 41 ≤ q)
    (hqn : ¬q ∣ n) (hw : w ≤ q) (hd : d ∣ dstarSieveProduct n w)
    (hmod : q*d ≤ 37037) :
    |(dstarProgressionBucketSieve n w q h30).rem d| ≤
      ((dstarPresieveErrorUnits q d : ℝ) / 43725) * dstarLogScale (n - 2) + 64 := by
  let H := dstarLogScale (n - 2)
  have hH : 0 ≤ H := by unfold H dstarLogScale; positivity
  have hcd := dstar_coprime_of_dvd_presieve hq hw hd h30
  rw [dstar_progression_bucket_rem n w q d h30 hcd]
  have hc : (q*d).Coprime n := Nat.coprime_mul_iff_left.mpr
    ⟨hq.coprime_iff_not_dvd.mpr hqn, Nat.Coprime.coprime_dvd_left hd (dstar_coprime_sieve_product n w)⟩
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (dstarBoundingSieve n w h30).prodPrimes_ne_zero)
  have hlo : 3 ≤ q*d := (show 3 ≤ q by omega).trans (Nat.le_mul_of_pos_right q hdpos)
  have hphiN : 40 ≤ (q*d).totient := by
    rw [Nat.totient_mul hcd, Nat.totient_prime hq]
    simpa only [mul_one] using Nat.mul_le_mul (show 40 ≤ q-1 by omega)
      (Nat.totient_pos.mpr hdpos)
  have hphi : (40 : ℝ) ≤ ((q*d).totient : ℝ) := by exact_mod_cast hphiN
  have hphip : 0 < ((q*d).totient : ℝ) := by linarith
  obtain ⟨center, htotal, hclass⟩ := hAP
  have hgap := dstar_prime_count_gap_le_of_center _ _ _ _ _ _ hphip
    (hclass (q*d) n hlo hmod hc) htotal
  have he := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 67/80000) hH)
    (by norm_num : (0 : ℝ) < 40) hphi
  refine dstar_rem_abs_le_add_excluded n w (q*d) hn hhi h30 (by linarith) (hgap.trans ?_)
  change dstarBMORSmallCoeff (q*d) * H + ((67/80000 : ℝ) * H) / ((q*d).totient : ℝ) ≤
    ((dstarPresieveErrorUnits q d : ℕ) : ℝ) / 43725 * H
  by_cases h : q*d ≤ 10000
  · rw [dstarBMORSmallCoeff, dstarPresieveErrorUnits, ite_eq_left h, ite_eq_left h]
    norm_num only [Nat.cast_ofNat]
    linarith only [he, hH]
  · rw [dstarBMORSmallCoeff, dstarPresieveErrorUnits, ite_eq_right h, ite_eq_right h]
    norm_num only [Nat.cast_ofNat]
    linarith only [he, hH]

private lemma dstar_buchstab_le_presieve (n w q : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (hw : w = 8 ∨ w = 12 ∨ w = 16) (hq : q.Prime) (hqlo : 41 ≤ q) (hqn : ¬q ∣ n)
    (hmod : ∀ d ∈ dstarPresieveModuli w, q*d ≤ 37037) :
    (dstarBuchstabCount n q : ℝ) ≤
      dstarPresieveRatio w * (((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30) /
        ((q-1 : ℕ) : ℝ) +
      ∑ d ∈ dstarPresieveModuli w,
        ((dstarPresieveErrorUnits q d : ℝ) / 43725 * dstarLogScale (n - 2) + 64) := by
  let s := dstarProgressionBucketSieve n w q h30
  let D := dstarPresieveModuli w
  let H := dstarLogScale (n - 2)
  let F := fun d => (dstarPresieveErrorUnits q d : ℝ) / 43725 * H + 64
  have hH : 0 ≤ H := by unfold H dstarLogScale; positivity
  have hwq : w ≤ q := by omega
  have hbase := (dstar_buchstab_count_le_progression_sifted n w q hwq h30).trans
      (s.siftedSum_le_mainSum_errSum_of_upperMoebius (dstarPresieveWeight w) (dstar_presieve_weight_upper w))
  have hsplit : s.errSum (dstarPresieveWeight w) = ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ∈ D),
      |dstarPresieveWeight w d| * |s.rem d| := by
    rw [Finset.sum_filter, BoundingSieve.errSum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    by_cases hmem : d ∈ D
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem, dstar_presieve_zero_of_not_mem n w d h30 hw
        (Nat.dvd_of_mem_divisors hd) hmem, abs_zero, zero_mul]
  have he : s.errSum (dstarPresieveWeight w) ≤ ∑ d ∈ D, F d := by
    rw [hsplit]
    refine (Finset.sum_le_sum (fun d hd => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.mp hd).2)
        (fun d _ _ => by dsimp only [F]; positivity))
    obtain ⟨hdP, hdD⟩ := Finset.mem_filter.mp hd
    calc
      _ ≤ 1 * |s.rem d| := mul_le_mul_of_nonneg_right (dstar_presieve_weight_abs_le w d) (abs_nonneg _)
      _ ≤ F d := by
        rw [one_mul]
        exact dstar_presieve_rem_bound n w q d hn hhi h30 hAP hq hqlo hqn hwq
          (Nat.dvd_of_mem_divisors hdP) (hmod d hdD)
  have hmain := dstar_presieve_main_comparison n w h30 hw
  have hmass : 0 ≤ s.totalMass := by
    change 0 ≤ ((dstarSieveBase n).card : ℝ) / (q.totient : ℝ)
    positivity
  have hprod := mul_le_mul_of_nonneg_left hmain hmass
  have hc : s.totalMass * (dstarPresieveRatio w * dstarSieveDensity16 n h30) =
      dstarPresieveRatio w * (((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30) /
        ((q-1 : ℕ) : ℝ) := by
    change ((dstarSieveBase n).card : ℝ) / (q.totient : ℝ) * _ = _
    rw [Nat.totient_prime hq]
    ring
  rw [hc] at hprod
  exact hbase.trans (add_le_add hprod he)

private lemma dstar_presieved_loss_le_of_stats (n a b w count reciprocal units : ℕ)
    (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (ha : 41 ≤ a) (hw : w = 8 ∨ w = 12 ∨ w = 16)
    (hmod : ∀ d ∈ dstarPresieveModuli w, b*d ≤ 37037)
    (hstats : dstarLossPrimeStats a b = (count, reciprocal))
    (hunits : (∑ q ∈ dstarTrialCandidates a b, ∑ d ∈ dstarPresieveModuli w,
      dstarPresieveErrorUnits q d) = units) :
    (dstarLossIn n a b : ℝ) ≤
      (reciprocal : ℝ) / 1000000 * (dstarPresieveRatio w *
        (((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30)) +
      (units : ℝ) / 43725 * dstarLogScale (n - 2) +
      64 * (dstarPresieveModuli w).card * count := by
  let Q := dstarActiveLossPrimes n a b
  let T := dstarTrialCandidates a b
  let D := dstarPresieveModuli w
  let H := dstarLogScale (n - 2)
  let X := dstarPresieveRatio w * (((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30)
  let f := fun q => (dstarScaledPrimeReciprocal q : ℝ) / 1000000 * X +
    ∑ d ∈ D, ((dstarPresieveErrorUnits q d : ℝ) / 43725 * H + 64)
  have hH : 0 ≤ H := by unfold H dstarLogScale; positivity
  have hX : 0 ≤ X := by
    have hV := dstar_sieveDensity16_nonneg n h30
    dsimp only [X, dstarPresieveRatio]
    split <;> positivity
  have hc : T.card = count := congrArg Prod.fst hstats
  have hr : (∑ q ∈ T, dstarScaledPrimeReciprocal q) = reciprocal := congrArg Prod.snd hstats
  have hsub : Q ⊆ T := (Finset.filter_subset _ _).trans (dstar_loss_primes_subset_trial a b)
  have hinner (q : ℕ) : (∑ d ∈ D, ((dstarPresieveErrorUnits q d : ℝ) / 43725 * H + 64)) =
      ((∑ d ∈ D, dstarPresieveErrorUnits q d : ℕ) : ℝ) / 43725 * H +
      (D.card : ℝ) * 64 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum,
      Finset.sum_const, nsmul_eq_mul]
  calc
    (dstarLossIn n a b : ℝ) = ∑ q ∈ Q, (dstarBuchstabCount n q : ℝ) := by
      rw [dstar_loss_in_eq_sum_active, Nat.cast_sum]
    _ ≤ ∑ q ∈ Q, f q := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      obtain ⟨hqa, hqb, hqp, hqn⟩ := dstar_mem_active_loss_primes hq
      have hqmod (d : ℕ) (hd : d ∈ D) : q*d ≤ 37037 := (Nat.mul_le_mul_right d hqb.le).trans (hmod d hd)
      refine (dstar_buchstab_le_presieve n w q hn hhi h30 hAP hw hqp (ha.trans hqa) hqn hqmod).trans ?_
      have h := mul_le_mul_of_nonneg_right (dstar_prime_reciprocal_le_scaled hqp) hX
      have he : (1 : ℝ) / ((q-1 : ℕ) : ℝ) * X = X / ((q-1 : ℕ) : ℝ) := by
        rw [div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv]
      rw [he] at h
      exact add_le_add h le_rfl
    _ ≤ ∑ q ∈ T, f q := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by
      dsimp only [f]
      positivity)
    _ = _ := by
      dsimp only [f]
      simp_rw [hinner, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, hr,
        ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, hunits]
      rw [Finset.sum_const, nsmul_eq_mul, hc]
      ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma dstar_prefix_data_first :
    dstarLossPrimeStats 41 185 = (30, 340495) ∧
    (∑ q ∈ dstarTrialCandidates 41 185, ∑ d ∈ dstarPresieveModuli 16,
      dstarPresieveErrorUnits q d) = 21564 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma dstar_prefix_data_second :
    dstarLossPrimeStats 185 481 = (50, 162695) ∧
    (∑ q ∈ dstarTrialCandidates 185 481, ∑ d ∈ dstarPresieveModuli 12,
      dstarPresieveErrorUnits q d) = 21700 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma dstar_prefix_data_third :
    dstarLossPrimeStats 481 1200 = (104, 133387) ∧
    (∑ q ∈ dstarTrialCandidates 481 1200, ∑ d ∈ dstarPresieveModuli 8,
      dstarPresieveErrorUnits q d) = 11024 := by decide +kernel

/-- A density-sensitive estimate from BMOR moduli at most 37037. -/
lemma dstar_loss_41_1200_le_presieved (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2)) :
    (dstarLossIn n 41 1200 : ℝ) ≤ (681/1000 : ℝ) *
      (((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30) +
      (5/4 : ℝ) * dstarLogScale (n - 2) + 40000 := by
  let Z := ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30
  let H := dstarLogScale (n - 2)
  have h₁ := dstar_presieved_loss_le_of_stats n 41 185 16 30 340495 21564 hn hhi h30 hAP
    (by decide) (by decide) (by decide +kernel) dstar_prefix_data_first.1 dstar_prefix_data_first.2
  have h₂ := dstar_presieved_loss_le_of_stats n 185 481 12 50 162695 21700 hn hhi h30 hAP
    (by decide) (by decide) (by decide +kernel) dstar_prefix_data_second.1 dstar_prefix_data_second.2
  have h₃ := dstar_presieved_loss_le_of_stats n 481 1200 8 104 133387 11024 hn hhi h30 hAP
    (by decide) (by decide) (by decide +kernel) dstar_prefix_data_third.1 dstar_prefix_data_third.2
  have hc₁ : (dstarPresieveModuli 16).card = 7 := by decide
  have hc₂ : (dstarPresieveModuli 12).card = 4 := by decide
  have hc₃ : (dstarPresieveModuli 8).card = 2 := by decide
  rw [hc₁] at h₁
  rw [hc₂] at h₂
  rw [hc₃] at h₃
  change (dstarLossIn n 41 185 : ℝ) ≤ (340495/1000000 : ℝ)*((496/495 : ℝ)*Z) +
    (21564/43725 : ℝ)*H + 64*7*30 at h₁
  change (dstarLossIn n 185 481 : ℝ) ≤ (162695/1000000 : ℝ)*((12/11 : ℝ)*Z) +
    (21700/43725 : ℝ)*H + 64*4*50 at h₂
  change (dstarLossIn n 481 1200 : ℝ) ≤ (133387/1000000 : ℝ)*((40/33 : ℝ)*Z) +
    (11024/43725 : ℝ)*H + 64*2*104 at h₃
  have hH : 0 ≤ H := by unfold H dstarLogScale; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; exact mul_nonneg (by positivity) (dstar_sieveDensity16_nonneg n h30)
  rw [dstar_loss_in_split n (a := 41) (c := 185) (b := 1200) (by decide) (by decide),
    dstar_loss_in_split n (a := 185) (c := 481) (b := 1200) (by decide) (by decide), Nat.cast_add, Nat.cast_add]
  change _ ≤ (681/1000 : ℝ) * Z + (5/4 : ℝ) * H + 40000
  linarith only [h₁, h₂, h₃, hH, hZ]

/-- A strict reserve through q < 1200, including the minimum-density branch. -/
lemma dstar_prefix_1200_strict_margin
    (n : ℕ) (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (hscale : 40 * dstarLogScale (n - 2) + 10000000 ≤ ((dstarSieveBase n).card : ℝ)) :
    dstarSmallLossBoundActive n h30 + (dstarLossIn n 41 1200 : ℝ) +
        ((dstarSieveBase n).card : ℝ) / 200 <
      ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n := by
  have hpref := dstar_loss_41_1200_le_presieved n hn hhi h30 hAP
  have hsmall := dstar_small_loss_bound_active_le n h30
  have hX : (0 : ℝ) ≤ (dstarSieveBase n).card := by positivity
  have hV := mul_le_mul_of_nonneg_left (dstar_sieveDensity16_ge n h30) hX
  rw [dstarSmallLossBound] at hsmall
  rw [dstarError16]
  linarith only [hpref, hsmall, hscale, hV, hX]

/-- Combine the new prefix estimate with a certified bound on the remaining loss. -/
lemma dstar_target_nonempty_of_tail_1200
    (n : ℕ) (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n - 2))
    (U : ℝ) (htail : (dstarLossIn n 1200 3000000 : ℝ) ≤ U)
    (hmargin : U < (319/1000 : ℝ) * (((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30) -
      dstarSmallLossBoundActive n h30 - (63/50 : ℝ) * dstarLogScale (n - 2) - 40448) :
    ((A n 3000000).filter (fun p => 2 ≤ n - p)).Nonempty := by
  refine dstar_target_nonempty_of_split_large_loss n 1200 (by decide) (by decide) hn hhi h30 hAP
    _ U (dstar_loss_41_1200_le_presieved n hn hhi h30 hAP) htail ?_
  rw [dstarError16]
  linarith only [hmargin]

/-- Pairs (q,d) whose product is within the progression modulus budget. -/
def dstarAPTags (n a b D : ℕ) (w : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (dstarActiveLossPrimes n a b).sigma (fun q =>
    (dstarSieveProduct n (w q)).divisors.filter (fun d => q*d ≤ D))

def dstarAPModulus (i : Σ _ : ℕ, ℕ) : ℕ := i.1 * i.2

private lemma dstar_mem_apTags {n a b D : ℕ} {w : ℕ → ℕ} {i : Σ _ : ℕ, ℕ}
    (hi : i ∈ dstarAPTags n a b D w) :
    i.1 ∈ dstarActiveLossPrimes n a b ∧ i.2 ∣ dstarSieveProduct n (w i.1) ∧
      0 < i.2 ∧ dstarAPModulus i ≤ D := by
  obtain ⟨hq, hd⟩ := Finset.mem_sigma.mp hi
  obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hd
  exact ⟨hq, Nat.dvd_of_mem_divisors hp, Nat.pos_of_mem_divisors hp, hb⟩

/-- The prime index q is the largest prime divisor of its progression modulus.
Thus each modulus is charged once, even when we sum over the full q range. -/
lemma dstar_apModulus_injOn (n a b D : ℕ) (w : ℕ → ℕ) (h30 : 30 ∣ n)
    (hw : ∀ q ∈ dstarActiveLossPrimes n a b, w q ≤ q) :
    Set.InjOn dstarAPModulus (↑(dstarAPTags n a b D w) : Set (Σ _ : ℕ, ℕ)) := by
  intro i hi j hj hij
  obtain ⟨hiQ, hiP, _, _⟩ := dstar_mem_apTags hi
  obtain ⟨hjQ, hjP, _, _⟩ := dstar_mem_apTags hj
  have hip := (dstar_mem_active_loss_primes hiQ).2.2.1
  have hjp := (dstar_mem_active_loss_primes hjQ).2.2.1
  have hlt {q r d : ℕ} (hp : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hbound : w r ≤ r)
      (hdP : d ∣ dstarSieveProduct n (w r)) (hdvd : q ∣ r*d) : q < r := by
    rcases hp.dvd_mul.mp hdvd with hd | hd
    · rcases (Nat.dvd_prime hr).mp hd with hb | hb
      · exact (hp.ne_one hb).elim
      · exact (hqr hb).elim
    · exact (dstar_prime_lt_of_dvd_sieveProduct hp (hd.trans hdP) h30).trans_le hbound
  have heq : i.1 = j.1 := by
    by_contra hne
    have hdivi : i.1 ∣ dstarAPModulus j := hij ▸ dvd_mul_right i.1 i.2
    have hdivj : j.1 ∣ dstarAPModulus i := hij.symm ▸ dvd_mul_right j.1 j.2
    exact (not_lt_of_ge (hlt hjp hip (fun h => hne h.symm) (hw _ hiQ) hiP hdivj).le)
      (hlt hip hjp hne (hw _ hjQ) hjP hdivi)
  rcases i with ⟨q, d⟩
  rcases j with ⟨q', d'⟩
  change q = q' at heq
  subst q'
  exact congrArg (fun e : ℕ => (⟨q, e⟩ : Σ _ : ℕ, ℕ)) (Nat.eq_of_mul_eq_mul_left hip.pos hij)

private lemma dstar_apModuli_subset_reduced (n a b D : ℕ) (w : ℕ → ℕ) :
    (dstarAPTags n a b D w).image dstarAPModulus ⊆
      (Finset.Icc 1 D).filter (fun r => r.Coprime n) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hq, hdP, hdp, hD⟩ := dstar_mem_apTags hi
  obtain ⟨_, _, hp, hqn⟩ := dstar_mem_active_loss_primes hq
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hdp, hD⟩, ?_⟩
  exact Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr hqn,
    Nat.Coprime.coprime_dvd_left hdP (dstar_coprime_sieve_product n (w i.1))⟩

/-- The main coefficient after expanding the upper sieve in p-progressions. -/
noncomputable def dstarAPMain (n a b D : ℕ) (w : ℕ → ℕ) (weight : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ dstarAPTags n a b D w, weight i.1 i.2 / ((dstarAPModulus i).totient : ℝ)

/-- Expand all the upper sieve terms before taking any absolute values. -/
lemma dstar_loss_in_le_ap_main_signed_error (n a b D : ℕ) (h30 : 30 ∣ n)
    (w : ℕ → ℕ) (weight : ℕ → ℕ → ℝ)
    (hw : ∀ q ∈ dstarActiveLossPrimes n a b, w q ≤ q)
    (hupper : ∀ q ∈ dstarActiveLossPrimes n a b, BoundingSieve.IsUpperMoebius (weight q))
    (hlevel : ∀ q ∈ dstarActiveLossPrimes n a b, ∀ d, D < q*d → weight q d = 0) :
    (dstarLossIn n a b : ℝ) ≤ ((dstarSieveBase n).card : ℝ) * dstarAPMain n a b D w weight +
      ∑ i ∈ dstarAPTags n a b D w, weight i.1 i.2 * dstarAPRem n (dstarAPModulus i) := by
  let X := ((dstarSieveBase n).card : ℝ)
  let Q := dstarActiveLossPrimes n a b
  let S := dstarAPTags n a b D w
  let F := fun (q d : ℕ) => weight q d * (X / ((q*d).totient : ℝ) + dstarAPRem n (q*d))
  have hqbound (q : ℕ) (hq : q ∈ Q) : (dstarBuchstabCount n q : ℝ) ≤
      ∑ d ∈ (dstarSieveProduct n (w q)).divisors.filter (fun d => q*d ≤ D), F q d := by
    let s := dstarProgressionBucketSieve n (w q) q h30
    let P := s.prodPrimes.divisors
    have hp := (dstar_mem_active_loss_primes hq).2.2.1
    calc
      _ ≤ s.siftedSum := dstar_buchstab_count_le_progression_sifted n (w q) q (hw q hq) h30
      _ ≤ ∑ d ∈ P, weight q d * s.multSum d :=
        s.siftedSum_le_sum_of_upperMoebius (weight q) (hupper q hq)
      _ = ∑ d ∈ P, F q d := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hcop := dstar_coprime_of_dvd_presieve hp (hw q hq) (Nat.dvd_of_mem_divisors hd) h30
        rw [dstar_progression_bucket_multSum n (w q) q d h30 hcop, BoundingSieve.multSum_eq_main_err,
          dstar_rem_eq_apRem]
        change weight q d * ((((q*d).totient : ℝ)⁻¹ * X) + dstarAPRem n (q*d)) = F q d
        rw [mul_comm _ X, ← div_eq_mul_inv]
      _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        by_cases hv : q*d ≤ D
        · rw [ite_eq_left hv]
        · rw [ite_eq_right hv]
          simp only [F, hlevel q hq d (lt_of_not_ge hv), zero_mul]
  calc
    (dstarLossIn n a b : ℝ) = ∑ q ∈ Q, (dstarBuchstabCount n q : ℝ) := by
      rw [dstar_loss_in_eq_sum_active, Nat.cast_sum]
    _ ≤ ∑ i ∈ S, F i.1 i.2 := by
      rw [show S = Q.sigma (fun q => (dstarSieveProduct n (w q)).divisors.filter (fun d => q*d ≤ D)) from rfl,
        Finset.sum_sigma]
      exact Finset.sum_le_sum hqbound
    _ = _ := by
      unfold dstarAPMain
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [F, dstarAPModulus]
      ring

/-- The ordinary prime-count error, centred at pi(x) / phi(r). -/
noncomputable def dstarAPOrdinaryError (n r : ℕ) : ℝ :=
  |(((n - 2).primesLE.filter (fun p => p ≡ n [MOD r])).card : ℝ) -
    ((n - 2).primesLE.card : ℝ) / (r.totient : ℝ)|

private lemma dstar_apRem_le_ordinary_add (n r : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hr : 0 < r) :
    |dstarAPRem n r| ≤ dstarAPOrdinaryError n r + 64 := by
  rw [← dstar_rem_eq_apRem n 16 r h30]
  have hφ : (1 : ℝ) ≤ (r.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hr)
  exact dstar_rem_abs_le_add_excluded n 16 r hn hhi h30 hφ le_rfl

/-- A BV input on ordinary prime-count errors pays for all retained moduli once. -/
lemma dstar_loss_in_le_ap_average (n a b D : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (w : ℕ → ℕ) (weight : ℕ → ℕ → ℝ) (B E : ℝ) (hB : 0 ≤ B)
    (hw : ∀ q ∈ dstarActiveLossPrimes n a b, w q ≤ q)
    (hupper : ∀ q ∈ dstarActiveLossPrimes n a b, BoundingSieve.IsUpperMoebius (weight q))
    (hlevel : ∀ q ∈ dstarActiveLossPrimes n a b, ∀ d, D < q*d → weight q d = 0)
    (hweight : ∀ i ∈ dstarAPTags n a b D w, |weight i.1 i.2| ≤ B)
    (hBV : (∑ r ∈ (Finset.Icc 1 D).filter (fun r => r.Coprime n), dstarAPOrdinaryError n r) ≤ E) :
    (dstarLossIn n a b : ℝ) ≤ ((dstarSieveBase n).card : ℝ) * dstarAPMain n a b D w weight +
      B * (E + 64 * ((dstarAPTags n a b D w).card : ℝ)) := by
  let S := dstarAPTags n a b D w
  let M := S.image dstarAPModulus
  have hinj := dstar_apModulus_injOn n a b D w h30 hw
  have hsub := dstar_apModuli_subset_reduced n a b D w
  have hsum : (∑ r ∈ M, (dstarAPOrdinaryError n r + 64)) ≤ E + 64 * (S.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      show M.card = S.card from Finset.card_image_of_injOn hinj, mul_comm (S.card : ℝ)]
    exact add_le_add
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => abs_nonneg _)).trans hBV) le_rfl
  refine (dstar_loss_in_le_ap_main_signed_error n a b D h30 w weight hw hupper hlevel).trans ?_
  refine add_le_add le_rfl ?_
  calc
    (∑ i ∈ S, weight i.1 i.2 * dstarAPRem n (dstarAPModulus i)) ≤
        ∑ i ∈ S, B * (dstarAPOrdinaryError n (dstarAPModulus i) + 64) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hr : 0 < dstarAPModulus i :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub (Finset.mem_image_of_mem _ hi))).1).1
      calc
        _ ≤ |weight i.1 i.2 * dstarAPRem n (dstarAPModulus i)| := le_abs_self _
        _ = |weight i.1 i.2| * |dstarAPRem n (dstarAPModulus i)| := abs_mul _ _
        _ ≤ _ := mul_le_mul (hweight i hi) (dstar_apRem_le_ordinary_add n _ hn hhi h30 hr)
          (abs_nonneg _) hB
    _ = B * ∑ r ∈ M, (dstarAPOrdinaryError n r + 64) := by
      rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hB

/-- Limit the length of an individual Selberg divisor to floor(sqrt(D/q)). -/
noncomputable def dstarAPTruncatedWeight (D q : ℕ) (α : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ≤ (D/q).sqrt then α d else 0

/-- Products q*lcm(d,e) stay in the chosen BV modulus range. -/
lemma dstar_ap_lambdaSquared_zero_of_level (D q d : ℕ) (α : ℕ → ℝ) (hD : D < q*d) :
    BoundingSieve.lambdaSquared (dstarAPTruncatedWeight D q α) d = 0 := by
  unfold BoundingSieve.lambdaSquared
  refine Finset.sum_eq_zero (fun e heD => Finset.sum_eq_zero (fun f hfD => ?_))
  by_cases hl : d = e.lcm f
  · have hs : ¬(e ≤ (D/q).sqrt ∧ f ≤ (D/q).sqrt) := by
      rintro ⟨he, hf⟩
      apply (not_le_of_gt hD)
      calc
        q*d = q * e.lcm f := by rw [hl]
        _ ≤ q * (e*f) := Nat.mul_le_mul_left _ (Nat.le_of_dvd
          (Nat.mul_pos (Nat.pos_of_mem_divisors heD) (Nat.pos_of_mem_divisors hfD)) (Nat.lcm_dvd_mul e f))
        _ ≤ q * ((D/q).sqrt * (D/q).sqrt) := Nat.mul_le_mul_left _ (Nat.mul_le_mul he hf)
        _ ≤ q * (D/q) := Nat.mul_le_mul_left _ (by simpa only [pow_two] using Nat.sqrt_le (D/q))
        _ ≤ D := by simpa [Nat.mul_comm] using Nat.div_mul_le_self D q
    by_cases he : e ≤ (D/q).sqrt
    · have hf : ¬f ≤ (D/q).sqrt := fun h => hs ⟨he, h⟩
      simp [hl, dstarAPTruncatedWeight, he, hf]
    · simp [hl, dstarAPTruncatedWeight, he]
  · simp [hl]

/-- Squared weights have a certified normalisation and modulus budget. -/
lemma dstar_ap_truncated_weight_upper (D q : ℕ) (α : ℕ → ℝ) (hq : 0 < q) (hqD : q ≤ D)
    (hα : α 1 = 1) : BoundingSieve.IsUpperMoebius
      (BoundingSieve.lambdaSquared (dstarAPTruncatedWeight D q α)) := by
  have hR : 1 ≤ (D/q).sqrt := Nat.le_sqrt.mpr (by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hq).mpr (by simpa only [one_mul] using hqD : 1 * q ≤ D))
  exact BoundingSieve.upperMoebius_lambdaSquared _ (by simp [dstarAPTruncatedWeight, hR, hα])

private lemma dstar_selberg_moebius_moment (s : BoundingSieve) (α : ℕ → ℝ) (hα : α 1 = 1) :
    (∑ l ∈ s.prodPrimes.divisors, dstarSmallUpperWeight l *
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * α d else 0)) = 1 := by
  let P := s.prodPrimes.divisors
  calc
    _ = ∑ d ∈ P, (s.nu d * α d) * (∑ l ∈ P.filter (fun l => l ∣ d), dstarSmallUpperWeight l) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      by_cases h : l ∣ d <;> simp [h, mul_comm]
    _ = ∑ d ∈ P, if d = 1 then s.nu d * α d else 0 := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hdiv : P.filter (fun l => l ∣ d) = d.divisors := by
        ext l
        constructor
        · intro hl
          exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hl).2, (Nat.pos_of_mem_divisors hd).ne'⟩
        · intro hl
          have hld := Nat.dvd_of_mem_divisors hl
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨hld.trans (Nat.dvd_of_mem_divisors hd), s.prodPrimes_ne_zero⟩, hld⟩
      have hμ : (∑ l ∈ d.divisors, dstarSmallUpperWeight l) = if d = 1 then 1 else 0 := by
        unfold dstarSmallUpperWeight
        rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
          ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
        split <;> norm_num
      rw [hdiv, hμ]
      split <;> simp
    _ = 1 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero)]
      rw [s.nu_mult.map_one, hα, one_mul]

/-- Cauchy-Schwarz gives the optimal main-term lower limit at a fixed divisor cutoff. -/
lemma dstar_selberg_main_ge_inv_sum (s : BoundingSieve) (R : ℕ) (α : ℕ → ℝ)
    (hα : α 1 = 1) (hcut : ∀ d, R < d → α d = 0) :
    (∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ R), s.selbergTerms l)⁻¹ ≤
      s.mainSum (BoundingSieve.lambdaSquared α) := by
  let P := s.prodPrimes.divisors
  let L := P.filter (fun l => l ≤ R)
  let Y := fun l => ∑ d ∈ P, if l ∣ d then s.nu d * α d else 0
  have hzero (l : ℕ) (hR : R < l) : Y l = 0 := by
    refine Finset.sum_eq_zero (fun d hd => ?_)
    by_cases h : l ∣ d
    · rw [ite_eq_left h, hcut d (hR.trans_le (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) h)), mul_zero]
    · rw [ite_eq_right h]
  have hY : (∑ l ∈ L, dstarSmallUpperWeight l * Y l) = 1 := by
    rw [show L = P.filter (fun l => l ≤ R) from rfl, Finset.sum_filter]
    calc
      _ = ∑ l ∈ P, dstarSmallUpperWeight l * Y l := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases h : l ≤ R
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, hzero l (lt_of_not_ge h), mul_zero]
      _ = 1 := dstar_selberg_moebius_moment s α hα
  have hg (l : ℕ) (hl : l ∈ L) : 0 < s.selbergTerms l :=
    s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)
  have hc := Finset.sq_sum_div_le_sum_sq_div L (fun l => dstarSmallUpperWeight l * Y l) hg
  rw [hY, one_pow, one_div] at hc
  calc
    _ ≤ ∑ l ∈ L, (dstarSmallUpperWeight l * Y l)^2 / s.selbergTerms l := hc
    _ ≤ ∑ l ∈ L, (Y l)^2 / s.selbergTerms l := by
      refine Finset.sum_le_sum (fun l hl => div_le_div_of_nonneg_right ?_ (hg l hl).le)
      have hμ : |dstarSmallUpperWeight l| ≤ (1 : ℝ) := by
        change |(ArithmeticFunction.moebius l : ℝ)| ≤ 1
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := l))
      rw [mul_pow]
      simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right
        (sq_le_sq' (abs_le.mp hμ).1 (abs_le.mp hμ).2) (sq_nonneg (Y l))
    _ ≤ ∑ l ∈ P, (Y l)^2 / s.selbergTerms l := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun l hl _ => ?_)
      exact div_nonneg (sq_nonneg _) (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le
    _ = _ := by
      rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [div_eq_mul_inv, mul_comm]

/-- The usual Selberg coefficients on the retained divisor range. -/
noncomputable def dstarAPSelbergWeight (n w q D : ℕ) (h30 : 30 ∣ n) (d : ℕ) : ℝ :=
  let s := dstarBoundingSieve n w h30
  let L := s.prodPrimes.divisors.filter (fun r => r ≤ (D/q).sqrt)
  let G := ∑ r ∈ L, s.selbergTerms r
  dstarSmallUpperWeight d * (s.nu d)⁻¹ *
    (∑ r ∈ L.filter (fun r => d ∣ r), s.selbergTerms r) / G

lemma dstar_ap_selberg_weight_one (n w q D : ℕ) (h30 : 30 ∣ n)
    (hq : 0 < q) (hqD : q ≤ D) : dstarAPSelbergWeight n w q D h30 1 = 1 := by
  let s := dstarBoundingSieve n w h30
  let L := s.prodPrimes.divisors.filter (fun r => r ≤ (D/q).sqrt)
  have hR : 1 ≤ (D/q).sqrt := Nat.le_sqrt.mpr (by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hq).mpr (by simpa only [one_mul] using hqD : 1*q ≤ D))
  have hL : 1 ∈ L := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, hR⟩
  have hG : 0 < (∑ r ∈ L, s.selbergTerms r) := by
    refine Finset.sum_pos' (fun r hr => ?_) ⟨1, hL, s.selbergTerms_pos (one_dvd _)⟩
    exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)).le
  have hν : s.nu 1 = 1 := by
    change (((1 : ℕ).totient : ℝ)⁻¹) = 1
    norm_num
  change dstarSmallUpperWeight 1 * (s.nu 1)⁻¹ *
    (∑ r ∈ L.filter (fun r => 1 ∣ r), s.selbergTerms r) / (∑ r ∈ L, s.selbergTerms r) = 1
  simp [dstarSmallUpperWeight, hν, hG.ne']

/-- The expanded Λ² coefficients used in the packed progression sum. -/
noncomputable def dstarAPSelbergLambda (n D : ℕ) (h30 : 30 ∣ n) (w : ℕ → ℕ) (q : ℕ) : ℕ → ℝ :=
  BoundingSieve.lambdaSquared (dstarAPTruncatedWeight D q (dstarAPSelbergWeight n (w q) q D h30))

/-- A concrete choice of weights with the analytic mean error left as an input. -/
lemma dstar_loss_in_le_selberg_ap_average (n a b D : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (w : ℕ → ℕ) (B E : ℝ) (hB : 0 ≤ B)
    (hw : ∀ q ∈ dstarActiveLossPrimes n a b, w q ≤ q)
    (hcap : b ≤ D+1)
    (hweight : ∀ i ∈ dstarAPTags n a b D w, |dstarAPSelbergLambda n D h30 w i.1 i.2| ≤ B)
    (hBV : (∑ r ∈ (Finset.Icc 1 D).filter (fun r => r.Coprime n), dstarAPOrdinaryError n r) ≤ E) :
    (dstarLossIn n a b : ℝ) ≤ ((dstarSieveBase n).card : ℝ) *
      dstarAPMain n a b D w (dstarAPSelbergLambda n D h30 w) +
      B * (E + 64 * ((dstarAPTags n a b D w).card : ℝ)) := by
  refine dstar_loss_in_le_ap_average n a b D hn hhi h30 w _ B E hB hw ?_ ?_ hweight hBV
  · intro q hq
    obtain ⟨_, hb, hp, _⟩ := dstar_mem_active_loss_primes hq
    have hqD : q ≤ D := by omega
    exact dstar_ap_truncated_weight_upper D q _ hp.pos hqD
      (dstar_ap_selberg_weight_one n (w q) q D h30 hp.pos hqD)
  · intro q _ d hd
    exact dstar_ap_lambdaSquared_zero_of_level D q d _ hd

lemma dstar_sieveDensity16_eq_min_of_coprime (n : ℕ) (h30 : 30 ∣ n)
    (hcop : (1001 : ℕ).Coprime n) : dstarSieveDensity16 n h30 = (11/16 : ℝ) := by
  have he : dstarSievePrimes n 16 = dstarPrimes16 := by
    refine Finset.Subset.antisymm (dstar_sievePrimes16_subset n h30) ?_
    intro q hq
    have htab : ∀ p ∈ dstarPrimes16, p.Prime ∧ p < 16 ∧ p ∣ 1001 := by decide
    obtain ⟨hp, hq16, hqdiv⟩ := htab q hq
    exact dstar_mem_sievePrimes.mpr ⟨hp, hq16,
      hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hqdiv hcop)⟩
  change (dstarBoundingSieve n 16 h30).mainSum dstarSmallUpperWeight = _
  rw [dstar_presieve_density_eq, he]
  have h7 : (7 : ℕ).totient = 6 := by decide
  have h11 : (11 : ℕ).totient = 10 := by decide
  have h13 : (13 : ℕ).totient = 12 := by decide
  norm_num [dstarPrimes16, Finset.prod_insert, h7, h11, h13]

/-- The fixed 0.693*X prefix estimate leaves a negative budget at minimum density. -/
lemma dstar_no_tail_1800_margin_min_density (n : ℕ) (h30 : 30 ∣ n)
    (hV : dstarSieveDensity16 n h30 = (11/16 : ℝ)) :
    ¬ ∃ U : ℝ, (dstarLossIn n 1800 3000000 : ℝ) ≤ U ∧
      U < ((dstarSieveBase n).card : ℝ) * (dstarSieveDensity16 n h30 - 693/1000) -
        dstarSmallLossBoundActive n h30 - (33/100 : ℝ) * dstarLogScale (n - 2) - 493 := by
  rintro ⟨U, hU, hm⟩
  have hU₀ : 0 ≤ U := (by positivity : (0 : ℝ) ≤ (dstarLossIn n 1800 3000000 : ℕ)).trans hU
  have hX₀ : (0 : ℝ) ≤ (dstarSieveBase n).card := by positivity
  have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
  have hsmall : 0 ≤ dstarSmallLossBoundActive n h30 := by
    have hh := dstar_sieveDensity16_nonneg n h30
    unfold dstarSmallLossBoundActive
    exact Finset.sum_nonneg (fun q _ => by positivity)
  rw [hV] at hm
  linarith only [hU₀, hX₀, hsmall, hH, hm]

private lemma dstar_example_min_density_exp_bound :
    (4000000000000054080 : ℝ) < Real.exp (Real.exp (19/5)) := by
  have h₁ : (2718/1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₂ : (27/25 : ℝ) ≤ Real.exp (2/25) := by
    have h := Real.add_one_le_exp (2/25 : ℝ)
    linarith only [h]
  have h43 : (43 : ℝ) < Real.exp (19/5) := calc
    _ < (2718/1000 : ℝ)^3 * (27/25 : ℝ)^10 := by norm_num
    _ ≤ (Real.exp 1)^3 * (Real.exp (2/25))^10 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁.le 3) (pow_le_pow_left₀ (by norm_num) h₂ 10)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
  calc
    _ < (2718/1000 : ℝ)^43 := by norm_num
    _ ≤ (Real.exp 1)^43 := pow_le_pow_left₀ (by norm_num) h₁.le 43
    _ = Real.exp 43 := by rw [← Real.exp_nat_mul]; norm_num
    _ < _ := Real.exp_lt_exp.mpr h43

/-- A valid D* input on which the requested tail-1800 budget is impossible. -/
lemma dstar_example_no_tail_1800_margin :
    ∃ (n : ℕ) (h30 : 30 ∣ n), 4000000000000032780 ≤ n ∧
      (n : ℝ) < Real.exp (Real.exp (19/5)) ∧ dstarSieveDensity16 n h30 = (11/16 : ℝ) ∧
      ¬ ∃ U : ℝ, (dstarLossIn n 1800 3000000 : ℝ) ≤ U ∧
        U < ((dstarSieveBase n).card : ℝ) * (dstarSieveDensity16 n h30 - 693/1000) -
          dstarSmallLossBoundActive n h30 - (33/100 : ℝ) * dstarLogScale (n - 2) - 493 := by
  let n : ℕ := 4000000000000054080
  have h30 : 30 ∣ n := by decide
  have hV := dstar_sieveDensity16_eq_min_of_coprime n h30 (by decide)
  refine ⟨n, h30, by decide, ?_, hV, dstar_no_tail_1800_margin_min_density n h30 hV⟩
  exact dstar_example_min_density_exp_bound
-- END averaged Buchstab loss

-- BEGIN optimized switched joint sieve

/-- Raising the Buchstab cutoff only removes candidates. -/
lemma dstar_sifted_antitone (n : ℕ) : Antitone (dstarSifted n) := by
  intro w z hw p hp
  rw [dstar_sifted_eq_filter_minFac] at hp ⊢
  obtain ⟨hpB, hmin⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpB, hw.trans hmin⟩

lemma dstar_sifted_17_eq_16 (n : ℕ) : dstarSifted n 17 = dstarSifted n 16 := by
  have h := dstar_buchstab_card n 16 17 (by decide)
  rw [show (Finset.Ico 16 17).filter Nat.Prime = ∅ by decide, Finset.sum_empty, add_zero] at h
  exact Finset.eq_of_subset_of_card_le (dstar_sifted_antitone n (by decide : 16 ≤ 17)) h.ge

lemma dstar_sifted_19_card_add_loss (n : ℕ) :
    (dstarSifted n 19).card + dstarBuchstabCount n 17 = (dstarSifted n 16).card := by
  have h := dstar_buchstab_card n 16 19 (by decide)
  rw [show (Finset.Ico 16 19).filter Nat.Prime = {17} by decide, Finset.sum_singleton] at h
  exact h.symm

lemma dstar_joint_residues_card_mul (n m r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hco : r.Coprime s) :
    (dstarJointResidues n m (r*s)).card =
      (dstarJointResidues n m r).card * (dstarJointResidues n m s).card := by
  let C := dstarJointResidues n m (r*s)
  let U := dstarJointResidues n m r
  let V := dstarJointResidues n m s
  let f := fun z : ℕ => (z % r, z % s)
  let g := fun z : ℕ × ℕ => (Nat.chineseRemainder hco z.1 z.2).1 % (r*s)
  have hprod : 0 < r*s := Nat.mul_pos hr hs
  have hgr (z : ℕ × ℕ) : g z ≡ z.1 [MOD r] :=
    (Nat.ModEq.of_dvd (dvd_mul_right r s) (Nat.mod_modEq _ _)).trans (Nat.chineseRemainder hco z.1 z.2).2.1
  have hgs (z : ℕ × ℕ) : g z ≡ z.2 [MOD s] :=
    (Nat.ModEq.of_dvd (dvd_mul_left s r) (Nat.mod_modEq _ _)).trans (Nat.chineseRemainder hco z.1 z.2).2.2
  change C.card = U.card * V.card
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun z _ => f z) (fun z _ => g z) ?_ ?_ ?_ ?_
  · intro z hz
    have hd := (Finset.mem_filter.mp hz).2
    have hdiv : r*s ∣ (dstarJointPoly n m z).natAbs := Int.natCast_dvd.mp hd
    have hdr : (r : ℤ) ∣ dstarJointPoly n m z := Int.natCast_dvd.mpr ((dvd_mul_right r s).trans hdiv)
    have hds : (s : ℤ) ∣ dstarJointPoly n m z := Int.natCast_dvd.mpr ((dvd_mul_left s r).trans hdiv)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt z hr),
      (dstar_joint_dvd_iff_of_modEq n m r z (z%r) (Nat.mod_modEq _ _).symm).mp hdr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt z hs),
        (dstar_joint_dvd_iff_of_modEq n m s z (z%s) (Nat.mod_modEq _ _).symm).mp hds⟩⟩
  · intro z hz
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hprod), Int.natCast_dvd.mpr ?_⟩
    exact hco.mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp ((dstar_joint_dvd_iff_of_modEq n m r (g z) z.1 (hgr z)).mpr
        (Finset.mem_filter.mp hu).2))
      (Int.natCast_dvd.mp ((dstar_joint_dvd_iff_of_modEq n m s (g z) z.2 (hgs z)).mpr
        (Finset.mem_filter.mp hv).2))
  · intro z hz
    have h1 := Nat.chineseRemainder_modEq_unique hco (Nat.mod_modEq z r).symm (Nat.mod_modEq z s).symm
    have h2 : g (f z) ≡ z [MOD r*s] := (Nat.mod_modEq _ _).trans h1.symm
    exact h2.eq_of_lt_of_lt (Nat.mod_lt _ hprod) (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)
  · intro z hz
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hz
    apply Prod.ext
    · exact ((Nat.mod_modEq _ _).trans (hgr z)).eq_of_lt_of_lt (Nat.mod_lt _ hr)
        (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
    · exact ((Nat.mod_modEq _ _).trans (hgs z)).eq_of_lt_of_lt (Nat.mod_lt _ hs)
        (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)

/-- For a prime modulus, the two linear forms have one shared root or two distinct roots. -/
lemma dstar_joint_residues_prime_card (n m l : ℕ) (hl : l.Prime) (hcop : m.Coprime n) :
    (dstarJointResidues n m l).card = if l ∣ n ∨ l ∣ m then 1 else 2 := by
  let : Fact l.Prime := ⟨hl⟩
  have hcast (x : ℕ) : (x : ZMod l) = 0 ↔ l ∣ x := by
    simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x : ℤ) l)
  have hpoly (q : ℕ) : (l : ℤ) ∣ dstarJointPoly n m q ↔
      (q : ZMod l) = 0 ∨ (n : ZMod l) - (m : ZMod l) * (q : ZMod l) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [dstarJointPoly, Int.cast_mul, Int.cast_sub, Int.cast_natCast, mul_eq_zero]
  have hval (x : ZMod l) (q : ℕ) (hq : q < l) : (q : ZMod l) = x ↔ q = x.val := by
    constructor
    · intro h
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hq] using congrArg ZMod.val h
    · rintro rfl
      simp
  by_cases hm : l ∣ m
  · have hnd : ¬l ∣ n := fun hd => hl.not_dvd_one (by simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd hm hd)
    have hM : (m : ZMod l) = 0 := (hcast m).mpr hm
    have hN : (n : ZMod l) ≠ 0 := fun h => hnd ((hcast n).mp h)
    have he : dstarJointResidues n m l = {0} := by
      ext q
      simp only [dstarJointResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
        hpoly, hM, zero_mul, sub_zero, hN, or_false]
      constructor
      · rintro ⟨hq, hz⟩
        simpa only [ZMod.val_zero] using (hval 0 q hq).mp hz
      · rintro rfl
        exact ⟨hl.pos, by simp⟩
    simp [he, hm]
  · have hM : (m : ZMod l) ≠ 0 := fun h => hm ((hcast m).mp h)
    let x : ZMod l := (n : ZMod l) / (m : ZMod l)
    have hx (q : ℕ) : (n : ZMod l) - (m : ZMod l) * (q : ZMod l) = 0 ↔ (q : ZMod l) = x := by
      constructor
      · intro h
        exact (eq_div_iff hM).mpr (by simpa only [mul_comm] using (sub_eq_zero.mp h).symm)
      · intro h
        exact sub_eq_zero.mpr (by simpa only [mul_comm] using ((eq_div_iff hM).mp h).symm)
    have he : dstarJointResidues n m l = {0, x.val} := by
      ext q
      simp only [dstarJointResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        hpoly, hx]
      constructor
      · rintro ⟨hq, h | h⟩
        · exact Or.inl (by simpa only [ZMod.val_zero] using (hval 0 q hq).mp h)
        · exact Or.inr ((hval x q hq).mp h)
      · rintro (rfl | rfl)
        · exact ⟨hl.pos, Or.inl (by simp)⟩
        · exact ⟨ZMod.val_lt x, Or.inr (by simp)⟩
    by_cases hn : l ∣ n
    · have hN : (n : ZMod l) = 0 := (hcast n).mpr hn
      have hx0 : x = 0 := by simp [x, hN]
      simp [he, hx0, hn]
    · have hN : (n : ZMod l) ≠ 0 := fun h => hn ((hcast n).mp h)
      have hx0 : x ≠ 0 := div_ne_zero hN hM
      have hv0 : x.val ≠ 0 := fun h => hx0 (by simpa [h] using (ZMod.natCast_val (R := ZMod l) x).symm)
      have h0v : 0 ∉ ({x.val} : Finset ℕ) := by simpa using Ne.symm hv0
      rw [he, Finset.card_insert_of_notMem h0v, Finset.card_singleton]
      simp [hn, hm]

private lemma dstar_joint_residues_prod (n m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (dstarJointResidues n m (∏ p ∈ S, p)).card = ∏ p ∈ S, (dstarJointResidues n m p).card := by
  induction S using Finset.induction_on with
  | empty => simp [dstarJointResidues, Finset.range_one]
  | @insert p S hp ih =>
    have hp' := hS p (Finset.mem_insert_self p S)
    have hT (q : ℕ) (hq : q ∈ S) := hS q (Finset.mem_insert_of_mem hq)
    have hco : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp' (hT q hq)).mpr (fun h => hp (h.symm ▸ hq)))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, dstar_joint_residues_card_mul n m _ _ hp'.pos
      (Finset.prod_pos (fun q hq => (hT q hq).pos)) hco, ih hT]

/-- Multiplicative density of simultaneous divisibility for the two linear forms. -/
noncomputable def dstarJointNu (n m : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun l => ((dstarJointResidues n m l).card : ℝ) / (l : ℝ))

lemma dstar_joint_nu_eq_root_density (n m d : ℕ) (hd : Squarefree d) :
    dstarJointNu n m d = ((dstarJointResidues n m d).card : ℝ) / (d : ℝ) := by
  rw [dstarJointNu, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero, Finset.prod_div_distrib,
    ← Nat.cast_prod, ← Nat.cast_prod, ← dstar_joint_residues_prod n m d.primeFactors
      (fun p hp => (Nat.mem_primeFactors.mp hp).1), Nat.prod_primeFactors_of_squarefree hd]

/-- One `BoundingSieve` for the polynomial q(n-m*q).  The multiplicity weights
keep repeated values of the polynomial in the interval. -/
noncomputable def dstarJointBoundingSieve (n m P a b : ℕ) (hsq : Squarefree P)
    (h2 : 2 ∣ n) (hcop : m.Coprime n) : BoundingSieve where
  support := (Finset.Ico a b).image (fun q => (dstarJointPoly n m q).natAbs)
  prodPrimes := P
  prodPrimes_squarefree := hsq
  weights := fun v => ((Finset.Ico a b).filter (fun q => (dstarJointPoly n m q).natAbs = v)).card
  weights_nonneg := fun _ => by positivity
  totalMass := (b : ℝ) - (a : ℝ)
  nu := dstarJointNu n m
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro l hl _
    rw [dstar_joint_nu_eq_root_density n m l hl.prime.squarefree, dstar_joint_residues_prime_card n m l hl hcop]
    have hPos : 0 < (l : ℝ) := by exact_mod_cast hl.pos
    split <;> positivity
  nu_lt_one_of_prime := by
    intro l hl _
    rw [dstar_joint_nu_eq_root_density n m l hl.prime.squarefree, dstar_joint_residues_prime_card n m l hl hcop]
    have hPos : 0 < (l : ℝ) := by exact_mod_cast hl.pos
    apply (div_lt_one hPos).mpr
    by_cases h : l ∣ n ∨ l ∣ m
    · rw [ite_eq_left h]
      exact_mod_cast hl.one_lt
    · rw [ite_eq_right h]
      have hne : l ≠ 2 := fun he => h (Or.inl (he.symm ▸ h2))
      exact_mod_cast (lt_of_le_of_ne hl.two_le (Ne.symm hne))

private lemma dstar_sum_count_image (I : Finset ℕ) (f : ℕ → ℕ) (g : ℕ → Prop) [DecidablePred g] :
    (∑ v ∈ I.image f, if g v then (((I.filter (fun q => f q = v)).card : ℝ)) else 0) =
      ((I.filter (fun q => g (f q))).card : ℝ) := by
  calc
    _ = ∑ v ∈ I.image f, ∑ q ∈ I.filter (fun q => f q = v), if g (f q) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have hconst : (∑ q ∈ I.filter (fun q => f q = v), if g (f q) then (1 : ℝ) else 0) =
          ∑ _q ∈ I.filter (fun q => f q = v), if g v then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [(Finset.mem_filter.mp hq).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      split <;> simp
    _ = _ := by
      rw [Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem f hq),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma dstar_joint_sieve_multSum (n m P a b d : ℕ) (hsq : Squarefree P)
    (h2 : 2 ∣ n) (hcop : m.Coprime n) :
    (dstarJointBoundingSieve n m P a b hsq h2 hcop).multSum d =
      (((Finset.Ico a b).filter (fun q => (d : ℤ) ∣ dstarJointPoly n m q)).card : ℝ) := by
  unfold BoundingSieve.multSum dstarJointBoundingSieve
  simpa only [Int.natCast_dvd] using (dstar_sum_count_image (Finset.Ico a b)
    (fun q => (dstarJointPoly n m q).natAbs) (fun v => d ∣ v))

lemma dstar_joint_sieve_siftedSum (n m P a b : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n) (hcop : m.Coprime n) :
    (dstarJointBoundingSieve n m P a b hsq h2 hcop).siftedSum =
      (((Finset.Ico a b).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)).card : ℝ) :=
  dstar_sum_count_image (Finset.Ico a b) (fun q => (dstarJointPoly n m q).natAbs) (fun v => P.Coprime v)

/-- No rounding cost is charged for modulus 1 or for an empty interval. -/
def dstarJointRounding (n m a b d : ℕ) : ℕ :=
  if a = b ∨ d = 1 then 0 else (dstarJointResidues n m d).card

lemma dstar_joint_sieve_rem_le_rounding (n m P a b d : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n)
    (hcop : m.Coprime n) (hab : a ≤ b) (hd : d ∣ P) :
    |(dstarJointBoundingSieve n m P a b hsq h2 hcop).rem d| ≤ (dstarJointRounding n m a b d : ℝ) := by
  let s := dstarJointBoundingSieve n m P a b hsq h2 hcop
  change |s.multSum d - s.nu d * (s.totalMass)| ≤ _
  rw [show s.multSum d = (((Finset.Ico a b).filter (fun q => (d : ℤ) ∣ dstarJointPoly n m q)).card : ℝ) from
    dstar_joint_sieve_multSum n m P a b d hsq h2 hcop]
  by_cases he : a = b
  · subst b
    change |(((Finset.Ico a a).filter (fun q => (d : ℤ) ∣ dstarJointPoly n m q)).card : ℝ) -
      s.nu d * ((a : ℝ) - (a : ℝ))| ≤ _
    simp [dstarJointRounding]
  · by_cases hd1 : d = 1
    · subst d
      rw [s.nu_mult.map_one]
      change |(((Finset.Ico a b).filter (fun q => (1 : ℤ) ∣ dstarJointPoly n m q)).card : ℝ) -
        1 * ((b : ℝ) - (a : ℝ))| ≤ _
      simp [dstarJointRounding, Nat.card_Ico, Nat.cast_sub hab]
    · have hsqD : Squarefree d := s.squarefree_of_dvd_prodPrimes hd
      have hdpos : 0 < d := Nat.pos_of_ne_zero hsqD.ne_zero
      change |(((Finset.Ico a b).filter (fun q => (d : ℤ) ∣ dstarJointPoly n m q)).card : ℝ) -
        dstarJointNu n m d * ((b : ℝ) - (a : ℝ))| ≤ _
      rw [dstar_joint_nu_eq_root_density n m d hsqD, dstarJointRounding, ite_eq_right (not_or.mpr ⟨he, hd1⟩)]
      have hmul : ((dstarJointResidues n m d).card : ℝ) / (d : ℝ) * ((b : ℝ) - (a : ℝ)) =
          ((dstarJointResidues n m d).card : ℝ) * (((b : ℝ) - (a : ℝ)) / (d : ℝ)) := by ring
      rw [hmul]
      exact dstar_joint_modulus_error n m a b d hab hdpos

private lemma dstar_sum_moebius_between_divisors (k l : ℕ) (hk : Squarefree k) (hl : 0 < l) :
    (∑ d ∈ k.divisors.filter (fun d => l ∣ d), dstarSmallUpperWeight d) =
      if l = k then dstarSmallUpperWeight l else 0 := by
  by_cases hlk : l ∣ k
  · obtain ⟨c, hc⟩ := hlk
    rw [hc] at hk ⊢
    have hc0 : c ≠ 0 := fun h => hk.ne_zero (by simp [h])
    have hchange : (∑ d ∈ (l*c).divisors.filter (fun d => l ∣ d), dstarSmallUpperWeight d) =
        ∑ u ∈ c.divisors, dstarSmallUpperWeight (l*u) := by
      symm
      refine Finset.sum_bij (fun u _ => l*u) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left hl).mpr (Nat.dvd_of_mem_divisors hu), hk.ne_zero⟩,
            dvd_mul_right l u⟩
      · intro u _ v _ he
        exact Nat.eq_of_mul_eq_mul_left hl he
      · intro d hd
        obtain ⟨hd, hld⟩ := Finset.mem_filter.mp hd
        obtain ⟨u, rfl⟩ := hld
        exact ⟨u, Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left hl (Nat.dvd_of_mem_divisors hd), hc0⟩, rfl⟩
    rw [hchange]
    have hprod : (∑ u ∈ c.divisors, dstarSmallUpperWeight (l*u)) =
        dstarSmallUpperWeight l * ∑ u ∈ c.divisors, dstarSmallUpperWeight u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hu' : Squarefree (l*u) := hk.squarefree_of_dvd
        ((Nat.mul_dvd_mul_iff_left hl).mpr (Nat.dvd_of_mem_divisors hu))
      unfold dstarSmallUpperWeight
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hu'),
        Int.cast_mul]
    have hμ : (∑ u ∈ c.divisors, dstarSmallUpperWeight u) = if c = 1 then 1 else 0 := by
      unfold dstarSmallUpperWeight
      rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      split <;> norm_num
    rw [hprod, hμ]
    by_cases h : c = 1
    · simp [h]
    · have hne : l ≠ l*c := fun e => h ((Nat.eq_of_mul_eq_mul_left hl
        (by simpa only [Nat.mul_one] using e : l*1 = l*c)).symm)
      simp [h, hne]
  · have he : (k.divisors.filter (fun d => l ∣ d)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr (fun d hd hld => ?_)
      exact hlk (hld.trans (Nat.dvd_of_mem_divisors hd))
    have hne : l ≠ k := fun h => hlk (by simp [h])
    rw [he, Finset.sum_empty, ite_eq_right hne]

/-- The Selberg denominator for divisors at most R. -/
noncomputable def dstarSelbergDenominator (s : BoundingSieve) (R : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ R), s.selbergTerms l

private lemma dstar_selberg_denominator_pos (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    0 < dstarSelbergDenominator s R := by
  unfold dstarSelbergDenominator
  refine Finset.sum_pos' (fun d hd => (s.selbergTerms_pos
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)).le) ?_
  exact ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, hR⟩,
    s.selbergTerms_pos (one_dvd _)⟩

/-- Selberg's minimizing weights, with support restricted to the divisors at most R. -/
noncomputable def dstarOptimalSelbergWeight (s : BoundingSieve) (R d : ℕ) : ℝ :=
  dstarSmallUpperWeight d * (s.nu d)⁻¹ *
    (∑ k ∈ s.prodPrimes.divisors.filter (fun k => k ≤ R ∧ d ∣ k), s.selbergTerms k) /
    dstarSelbergDenominator s R

lemma dstar_optimal_selberg_weight_one (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    dstarOptimalSelbergWeight s R 1 = 1 := by
  have he : (s.prodPrimes.divisors.filter (fun k => k ≤ R ∧ 1 ∣ k)) =
      s.prodPrimes.divisors.filter (fun k => k ≤ R) := by simp
  rw [dstarOptimalSelbergWeight, he]
  change dstarSmallUpperWeight 1 * (s.nu 1)⁻¹ * dstarSelbergDenominator s R /
    dstarSelbergDenominator s R = 1
  simp [dstarSmallUpperWeight, s.nu_mult.map_one, (dstar_selberg_denominator_pos s R hR).ne']

lemma dstar_optimal_selberg_weight_zero (s : BoundingSieve) (R d : ℕ) (hd : R < d) :
    dstarOptimalSelbergWeight s R d = 0 := by
  have h : s.prodPrimes.divisors.filter (fun k => k ≤ R ∧ d ∣ k) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun k hk hk' => ?_)
    exact (not_le_of_gt hd) ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hk) hk'.2).trans hk'.1)
  simp [dstarOptimalSelbergWeight, h]

private lemma dstar_optimal_selberg_moment (s : BoundingSieve) (R l : ℕ) (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * dstarOptimalSelbergWeight s R d else 0) =
      if l ≤ R then dstarSmallUpperWeight l * s.selbergTerms l / dstarSelbergDenominator s R else 0 := by
  let P := s.prodPrimes.divisors
  let L := P.filter (fun k => k ≤ R)
  let G := dstarSelbergDenominator s R
  let μ := dstarSmallUpperWeight
  have hL (d : ℕ) : P.filter (fun k => k ≤ R ∧ d ∣ k) = L.filter (fun k => d ∣ k) := by
    simp only [L, Finset.filter_filter]
  have hlpos : 0 < l := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hl, s.prodPrimes_ne_zero⟩)
  calc
    _ = (∑ d ∈ P, ∑ k ∈ L, if l ∣ d ∧ d ∣ k then μ d * s.selbergTerms k else 0) / G := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      by_cases hld : l ∣ d
      · simp only [hld, true_and, ite_eq_left, dstarOptimalSelbergWeight]
        rw [hL, ← Finset.sum_filter, ← Finset.mul_sum]
        change s.nu d * (μ d * (s.nu d)⁻¹ * (∑ k ∈ L.filter (fun k => d ∣ k), s.selbergTerms k) / G) = _
        field_simp [s.nu_ne_zero (Nat.dvd_of_mem_divisors hd)]
      · simp [hld]
    _ = (∑ k ∈ L, (if l = k then μ l else 0) * s.selbergTerms k) / G := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := (Finset.mem_filter.mp hk).1
      have hd : P.filter (fun d => l ∣ d ∧ d ∣ k) = k.divisors.filter (fun d => l ∣ d) := by
        ext d
        constructor
        · intro h
          obtain ⟨_, hl', hdk⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdk, (Nat.pos_of_mem_divisors hk').ne'⟩, hl'⟩
        · intro h
          obtain ⟨hdK, hl'⟩ := Finset.mem_filter.mp h
          have hdk := Nat.dvd_of_mem_divisors hdK
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨hdk.trans (Nat.dvd_of_mem_divisors hk'), s.prodPrimes_ne_zero⟩, hl', hdk⟩
      rw [← Finset.sum_filter, hd, ← Finset.sum_mul, dstar_sum_moebius_between_divisors k l
        (s.squarefree_of_mem_divisors_prodPrimes hk') hlpos]
    _ = _ := by
      have he : (∑ k ∈ L, (if l = k then μ l else 0) * s.selbergTerms k) =
          if l ∈ L then μ l * s.selbergTerms l else 0 := by
        simp_rw [ite_mul, zero_mul, eq_comm (a := l)]
        rw [Finset.sum_ite_eq']
      rw [he]
      have hp : l ∈ P := Nat.mem_divisors.mpr ⟨hl, s.prodPrimes_ne_zero⟩
      have hmem : l ∈ L ↔ l ≤ R := by
        simp only [L, Finset.mem_filter, hp, true_and]
      by_cases h : l ≤ R
      · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hh => h (hmem.mp hh)), ite_eq_right h, zero_div]

/-- The optimized main term attains the lower limit 1/G at the chosen cutoff. -/
lemma dstar_optimal_selberg_main (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    s.mainSum (BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R)) =
      (dstarSelbergDenominator s R)⁻¹ := by
  let G := dstarSelbergDenominator s R
  have hG : G ≠ 0 := (dstar_selberg_denominator_pos s R hR).ne'
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _ = ∑ l ∈ s.prodPrimes.divisors, if l ≤ R then s.selbergTerms l / G^2 else 0 := by
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [dstar_optimal_selberg_moment s R l (Nat.dvd_of_mem_divisors hl)]
      by_cases h : l ≤ R
      · simp only [ite_eq_left h, mul_pow, div_pow]
        have hμ : (dstarSmallUpperWeight l)^2 = 1 := by
          unfold dstarSmallUpperWeight
          exact_mod_cast (ArithmeticFunction.moebius_sq_eq_one_of_squarefree
            (s.squarefree_of_mem_divisors_prodPrimes hl))
        rw [hμ, one_mul]
        change (s.selbergTerms l)⁻¹ * (s.selbergTerms l ^ 2 / G ^ 2) = _
        field_simp [(s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne']
      · simp [h]
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.sum_div]
      change G / G^2 = G⁻¹
      field_simp [hG]

/-- The optimized group main term plus a remainder summed over moduli. -/
noncomputable def dstarJointSelbergBound (n m P a b R : ℕ) (hsq : Squarefree P)
    (h2 : 2 ∣ n) (hcop : m.Coprime n) : ℝ :=
  let s := dstarJointBoundingSieve n m P a b hsq h2 hcop
  let weight := BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R)
  ((b : ℝ) - (a : ℝ)) / dstarSelbergDenominator s R +
    ∑ d ∈ P.divisors, |weight d| * (dstarJointRounding n m a b d : ℝ)

lemma dstar_joint_sieve_card_le_optimal (n m P a b R : ℕ) (hsq : Squarefree P)
    (h2 : 2 ∣ n) (hcop : m.Coprime n) (hab : a ≤ b) (hR : 1 ≤ R) :
    (((Finset.Ico a b).filter (fun q => P.Coprime (dstarJointPoly n m q).natAbs)).card : ℝ) ≤
      dstarJointSelbergBound n m P a b R hsq h2 hcop := by
  let s := dstarJointBoundingSieve n m P a b hsq h2 hcop
  let weight := BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R)
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius weight
    (BoundingSieve.upperMoebius_lambdaSquared _ (dstar_optimal_selberg_weight_one s R hR))
  have hm : s.mainSum weight = (dstarSelbergDenominator s R)⁻¹ := dstar_optimal_selberg_main s R hR
  rw [hm] at h
  rw [← dstar_joint_sieve_siftedSum n m P a b hsq h2 hcop]
  refine h.trans ?_
  change ((b : ℝ) - (a : ℝ)) * (dstarSelbergDenominator s R)⁻¹ +
      ∑ d ∈ P.divisors, |weight d| * |s.rem d| ≤
    ((b : ℝ) - (a : ℝ)) / dstarSelbergDenominator s R +
      ∑ d ∈ P.divisors, |weight d| * (dstarJointRounding n m a b d : ℝ)
  rw [div_eq_mul_inv]
  refine add_le_add le_rfl (Finset.sum_le_sum (fun d hd => ?_))
  exact mul_le_mul_of_nonneg_left
    (dstar_joint_sieve_rem_le_rounding n m P a b d hsq h2 hcop hab (Nat.dvd_of_mem_divisors hd))
    (abs_nonneg _)

private lemma dstar_switched_nonexceptional_subset_joint (n m a b t P : ℕ) (ht : t < a)
    (hm : 0 < m) (hP : ∀ r : ℕ, r.Prime → r ∣ P → r ≤ t) :
    ((dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m).filter (fun q => t < n - q*m)) ⊆
      (Finset.Ico a (dstarJointWheelEnd n m a b)).filter
        (fun q => P.Coprime (dstarJointPoly n m q).natAbs) := by
  intro q hq
  obtain ⟨hq, hpgt⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqQ, hprod, hp, _, hfac⟩ := Finset.mem_filter.mp hq
  obtain ⟨hi, hqp⟩ := Finset.mem_filter.mp hqQ
  obtain ⟨hqa, hqb⟩ := Finset.mem_Ico.mp hi
  have hR : q ≤ min (b - 1) ((n - 2) / m) := le_min (by omega)
    ((Nat.le_div_iff_mul_le hm).mpr hprod)
  have he : q < dstarJointWheelEnd n m a b := by
    refine lt_of_lt_of_le (Nat.lt_succ_of_le ?_) (le_max_right _ _)
    split
    · exact hR
    · rename_i hne
      exact le_min hR (hfac.resolve_left hne)
  have hpoly : (dstarJointPoly n m q).natAbs = q * (n - q*m) := by
    have hh : q * m ≤ n := hprod.trans (Nat.sub_le _ _)
    rw [← Int.natAbs_natCast (q * (n - q*m)), dstarJointPoly, Nat.cast_mul, Int.natCast_sub hh,
      Nat.cast_mul, mul_comm (m : ℤ)]
  have hprime_cop {r : ℕ} (hr : r.Prime) (hrt : t < r) : P.Coprime r :=
    (hr.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hrt) (hP r hr h))).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqa, he⟩, by
    rw [hpoly]
    exact (hprime_cop hqp (ht.trans_le hqa)).mul_right (hprime_cop hp hpgt)⟩

/-- Upper bound the switched Buchstab loss by individually optimized joint
sieves. Each small-prime exception is paid for once across the whole sum. -/
lemma dstar_loss_in_le_optimized_joint_selberg (n a b t P : ℕ) (R : ℕ → ℕ)
    (ha : 41 ≤ a) (ht : t < a) (h2 : 2 ∣ n) (hsq : Squarefree P)
    (hP : ∀ r : ℕ, r.Prime → r ∣ P → r ≤ t)
    (hR : ∀ m ∈ dstarSwitchCofactors n a, 1 ≤ R m) :
    (dstarLossIn n a b : ℝ) ≤ ((t.primesLE.filter (fun p => ¬p ∣ n)).card : ℝ) +
      ∑ m ∈ (dstarSwitchCofactors n a).attach,
        dstarJointSelbergBound n m.val P a (dstarJointWheelEnd n m.val a b) (R m.val) hsq h2
          ((Finset.mem_filter.mp m.property).2.1.symm) := by
  let M := dstarSwitchCofactors n a
  let J := fun m => dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m
  have hsplit (m : ℕ) : (J m).card =
      ((J m).filter (fun q => n - q*m ≤ t)).card + ((J m).filter (fun q => t < n - q*m)).card := by
    simpa only [not_le] using (Finset.card_filter_add_card_filter_not (s := J m)
      (fun q => n - q*m ≤ t)).symm
  rw [dstar_loss_in_eq_active_switch n a b ha, Nat.cast_sum]
  simp_rw [show dstarSwitchedBucketOn (dstarLossPrimesIn a b) n = J from rfl, hsplit, Nat.cast_add]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · exact_mod_cast (dstar_switched_exception_count_le_primesLE n a b t)
  · rw [← Finset.sum_attach M (fun m => (((J m).filter (fun q => t < n - q*m)).card : ℝ))]
    refine Finset.sum_le_sum (fun m _ => ?_)
    have hm : 0 < m.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp m.property).1).1
    have hc : m.val.Coprime n := (Finset.mem_filter.mp m.property).2.1.symm
    have hsub := dstar_switched_nonexceptional_subset_joint n m.val a b t P ht hm hP
    have hcard : (((J m.val).filter (fun q => t < n - q*m.val)).card : ℝ) ≤
        (((Finset.Ico a (dstarJointWheelEnd n m.val a b)).filter
          (fun q => P.Coprime (dstarJointPoly n m.val q).natAbs)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (dstar_joint_sieve_card_le_optimal n m.val P a (dstarJointWheelEnd n m.val a b)
      (R m.val) hsq h2 hc (le_max_left _ _) (hR m.val m.property))

private lemma dstar_small_loss_bound_active_eq_full (n : ℕ) (h30 : 30 ∣ n)
    (hcop : (247357937827 : ℕ).Coprime n) :
    dstarSmallLossBoundActive n h30 = dstarSmallLossBound n h30 := by
  have hD : ∀ q ∈ dstarSmallLossPrimes, q.Prime ∧ q ∣ (247357937827 : ℕ) := by
    rw [dstar_small_primes_eq]
    decide
  have he : (dstarSmallLossPrimes.filter (fun q => ¬q ∣ n)) = dstarSmallLossPrimes := by
    refine Finset.filter_eq_self.mpr (fun q hq => ?_)
    have hd := hD q hq
    exact hd.1.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hd.2 hcop)
  unfold dstarSmallLossBoundActive
  rw [he, dstar_small_primes_eq]
  have h17 : (17 : ℕ).totient = 16 := by decide
  have h19 : (19 : ℕ).totient = 18 := by decide
  have h23 : (23 : ℕ).totient = 22 := by decide
  have h29 : (29 : ℕ).totient = 28 := by decide
  have h31 : (31 : ℕ).totient = 30 := by decide
  have h37 : (37 : ℕ).totient = 36 := by decide
  norm_num [Finset.sum_insert, h17, h19, h23, h29, h31, h37, dstarSmallLossBound]
  ring

/-- An actual tail exceeding 4.2 percent of the base rules out the current
prefix-1200 budget when all of the primes between seven and thirty-seven are active. -/
lemma dstar_no_current_tail_margin_of_actual_loss (n : ℕ) (h30 : 30 ∣ n)
    (hcop : (247357937827 : ℕ).Coprime n)
    (hactual : (21/500 : ℝ) * ((dstarSieveBase n).card : ℝ) < (dstarLossIn n 1200 3000000 : ℝ)) :
    ¬ ∃ U : ℝ, (dstarLossIn n 1200 3000000 : ℝ) ≤ U ∧
      U < (319/1000 : ℝ) * (((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30) -
        dstarSmallLossBoundActive n h30 - (63/50 : ℝ) * dstarLogScale (n - 2) - 40448 := by
  rintro ⟨U, hU, hm⟩
  have hV := dstar_sieveDensity16_eq_min_of_coprime n h30
    (Nat.Coprime.coprime_dvd_left (by decide : (1001 : ℕ) ∣ 247357937827) hcop)
  rw [dstar_small_loss_bound_active_eq_full n h30 hcop, dstarSmallLossBound, hV] at hm
  have hX : (0 : ℝ) ≤ (dstarSieveBase n).card := by positivity
  have hH : 0 ≤ dstarLogScale (n - 2) := by unfold dstarLogScale; positivity
  linarith only [hm, hU, hactual, hX, hH]

/-- The rational comparison needed by the finite semiprime averaging argument. -/
lemma dstar_tail_semiprime_average_numeric :
    let A : ℚ := 4000000000000033000
    let B : ℚ := 25000000000000000000
    let pMin : ℚ := 100000000000000000
    let v : ℚ := 7201/147840
    let δ : ℚ := 59719680/3212440751
    let W : ℚ := 7420738134810
    let C := v*(B-A)*(A+B-2*pMin)/(45*76) - (10/840)*(2*B)/(39^2)*(B/29)*(1+5/58)
    0 < C ∧
      (21/500) * ((17/(16*42)) * (δ*(B-A)*(A+B)/2 + 2*B*W)) <
        C*(739/1000) - v*(B-A)*3000000^2/45 := by
  norm_num

-- END optimized switched joint sieve

-- BEGIN Dstar optimized global loss

/-- The joint Selberg bound for an interval of length `N` using the root
densities of the squarefree wheel `P`. -/
noncomputable def dstarJointSelbergCost (n P N R : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n) : ℝ :=
  dstarJointSelbergBound n 1 P 0 N R hsq h2 (Nat.coprime_one_left n)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
private lemma dstar_joint_bound_eq_cost (n m P a b R : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n)
    (hcop : m.Coprime n) (hPm : P.Coprime m) (hab : a ≤ b) :
    dstarJointSelbergBound n m P a b R hsq h2 hcop =
      dstarJointSelbergCost n P (b-a) R hsq h2 := by
  let s := dstarJointBoundingSieve n m P a b hsq h2 hcop
  let s₁ := dstarJointBoundingSieve n 1 P 0 (b-a) hsq h2 (Nat.coprime_one_left n)
  have hρ (d : ℕ) (hd : d ∣ P) : (dstarJointResidues n m d).card = (dstarJointResidues n 1 d).card := by
    have hsqD := hsq.squarefree_of_dvd hd
    have he := Nat.prod_primeFactors_of_squarefree hsqD
    calc
      _ = ∏ l ∈ d.primeFactors, (dstarJointResidues n m l).card := by
        rw [← dstar_joint_residues_prod n m d.primeFactors (fun _ hl => Nat.prime_of_mem_primeFactors hl), he]
      _ = ∏ l ∈ d.primeFactors, (dstarJointResidues n 1 l).card := by
        refine Finset.prod_congr rfl (fun l hl => ?_)
        obtain ⟨hlp, hld, _⟩ := Nat.mem_primeFactors.mp hl
        have hlm := hlp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left (hld.trans hd) hPm)
        rw [dstar_joint_residues_prime_card n m l hlp hcop,
          dstar_joint_residues_prime_card n 1 l hlp (Nat.coprime_one_left n)]
        simp only [hlm, hlp.not_dvd_one, or_false]
      _ = _ := by
        rw [← dstar_joint_residues_prod n 1 d.primeFactors (fun _ hl => Nat.prime_of_mem_primeFactors hl), he]
  have hν (d : ℕ) (hd : d ∣ P) : s.nu d = s₁.nu d := by
    change dstarJointNu n m d = dstarJointNu n 1 d
    simp only [dstar_joint_nu_eq_root_density _ _ _ (hsq.squarefree_of_dvd hd), hρ d hd]
  have hg (d : ℕ) (hd : d ∣ P) : s.selbergTerms d = s₁.selbergTerms d := by
    rw [BoundingSieve.selbergTerms_apply, BoundingSieve.selbergTerms_apply, hν d hd]
    congr 1
    refine Finset.prod_congr rfl (fun l hl => ?_)
    rw [hν l ((Nat.dvd_of_mem_primeFactors hl).trans hd)]
  have hG : dstarSelbergDenominator s R = dstarSelbergDenominator s₁ R := by
    unfold dstarSelbergDenominator
    change (∑ d ∈ P.divisors.filter (fun d => d ≤ R), s.selbergTerms d) =
      ∑ d ∈ P.divisors.filter (fun d => d ≤ R), s₁.selbergTerms d
    exact Finset.sum_congr rfl (fun d hd => hg d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1))
  have hw (d : ℕ) (hd : d ∣ P) : dstarOptimalSelbergWeight s R d = dstarOptimalSelbergWeight s₁ R d := by
    let D := P.divisors.filter (fun k => k ≤ R ∧ d ∣ k)
    have hsum : (∑ k ∈ D, s.selbergTerms k) = ∑ k ∈ D, s₁.selbergTerms k :=
      Finset.sum_congr rfl (fun k hk => hg k (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1))
    change dstarSmallUpperWeight d * (s.nu d)⁻¹ * (∑ k ∈ D, s.selbergTerms k) / dstarSelbergDenominator s R =
      dstarSmallUpperWeight d * (s₁.nu d)⁻¹ * (∑ k ∈ D, s₁.selbergTerms k) / dstarSelbergDenominator s₁ R
    rw [hν d hd, hG, hsum]
  have hΛ (d : ℕ) (hd : d ∣ P) : BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R) d =
      BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s₁ R) d := by
    unfold BoundingSieve.lambdaSquared
    refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => ?_))
    rw [hw u ((Nat.dvd_of_mem_divisors hu).trans hd), hw v ((Nat.dvd_of_mem_divisors hv).trans hd)]
  change ((b : ℝ) - a) / dstarSelbergDenominator s R +
      ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R) d| *
        (dstarJointRounding n m a b d : ℝ) =
    (((b-a : ℕ) : ℝ) - 0) / dstarSelbergDenominator s₁ R +
      ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s₁ R) d| *
        (dstarJointRounding n 1 0 (b-a) d : ℝ)
  have herr : (∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R) d| *
        (dstarJointRounding n m a b d : ℝ)) =
      ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s₁ R) d| *
        (dstarJointRounding n 1 0 (b-a) d : ℝ) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [hΛ d (Nat.dvd_of_mem_divisors hd)]
    have hzero : 0 = b-a ↔ a = b := by omega
    simp only [dstarJointRounding, hzero, hρ d (Nat.dvd_of_mem_divisors hd)]
  rw [hG, herr, sub_zero, Nat.cast_sub hab]

private lemma dstar_joint_cost_at_divisor (n P N R : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n)
    (hR : 1 ≤ R) :
    ∃ u ∈ P.divisors, dstarJointSelbergCost n P N R hsq h2 = dstarJointSelbergCost n P N u hsq h2 := by
  let D := P.divisors.filter (fun d => d ≤ R)
  have hD : D.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hsq.ne_zero, hR⟩⟩
  let u := D.max' hD
  have hu := Finset.mem_filter.mp (Finset.max'_mem D hD)
  have hle (d : ℕ) (hd : d ∈ P.divisors) : d ≤ R ↔ d ≤ u :=
    ⟨fun h => Finset.le_max' D d (Finset.mem_filter.mpr ⟨hd,h⟩), fun h => h.trans hu.2⟩
  have he : P.divisors.filter (fun d => d ≤ R) = P.divisors.filter (fun d => d ≤ u) := by
    refine Finset.filter_congr (fun d hd => hle d hd)
  have hem (d : ℕ) : P.divisors.filter (fun k => k ≤ R ∧ d ∣ k) =
      P.divisors.filter (fun k => k ≤ u ∧ d ∣ k) := by
    refine Finset.filter_congr (fun k hk => and_congr_left' (hle k hk))
  let s := dstarJointBoundingSieve n 1 P 0 N hsq h2 (Nat.coprime_one_left n)
  have hG : dstarSelbergDenominator s R = dstarSelbergDenominator s u := by
    unfold dstarSelbergDenominator
    exact congrArg (fun S : Finset ℕ => ∑ d ∈ S, s.selbergTerms d) he
  have hw : dstarOptimalSelbergWeight s R = dstarOptimalSelbergWeight s u := by
    funext d
    change dstarSmallUpperWeight d * (s.nu d)⁻¹ *
        (∑ k ∈ P.divisors.filter (fun k => k ≤ R ∧ d ∣ k), s.selbergTerms k) / dstarSelbergDenominator s R =
      dstarSmallUpperWeight d * (s.nu d)⁻¹ *
        (∑ k ∈ P.divisors.filter (fun k => k ≤ u ∧ d ∣ k), s.selbergTerms k) / dstarSelbergDenominator s u
    rw [hG, hem d]
  refine ⟨u, hu.1, ?_⟩
  change (N - (0 : ℝ)) / dstarSelbergDenominator s R +
      ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R) d| *
        (dstarJointRounding n 1 0 N d : ℝ) =
    (N - (0 : ℝ)) / dstarSelbergDenominator s u +
      ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s u) d| *
        (dstarJointRounding n 1 0 N d : ℝ)
  rw [hG, hw]

/-- Minimize the main term and the rounding allowance together. Every cutoff
has the same cost as one of the positive divisors of the wheel. -/
noncomputable def dstarJointSelbergEnvelope (n P N : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n) : ℝ :=
  P.divisors.inf' ⟨1, Nat.one_mem_divisors.mpr hsq.ne_zero⟩
    (fun R => dstarJointSelbergCost n P N R hsq h2)

lemma dstar_joint_selberg_envelope_le (n P N R : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n)
    (hR : 1 ≤ R) :
    dstarJointSelbergEnvelope n P N hsq h2 ≤ dstarJointSelbergCost n P N R hsq h2 := by
  obtain ⟨u, hu, he⟩ := dstar_joint_cost_at_divisor n P N R hsq h2 hR
  rw [he]
  exact Finset.inf'_le _ hu

lemma dstar_joint_selberg_envelope_attained (n P N : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n) :
    ∃ R ∈ P.divisors, dstarJointSelbergEnvelope n P N hsq h2 = dstarJointSelbergCost n P N R hsq h2 :=
  Finset.exists_mem_eq_inf' _ _

private lemma dstar_coprime_wheel_of_active (n a t P m : ℕ) (hm : m ∈ dstarSwitchCofactors n a)
    (ht : t < a) (hP : ∀ r : ℕ, r.Prime → r ∣ P → r ≤ t) : P.Coprime m := by
  obtain ⟨_, _, hfac⟩ := Finset.mem_filter.mp hm
  rcases hfac with rfl | hfac
  · exact Nat.coprime_one_right P
  · by_contra h
    have hg : P.gcd m ≠ 1 := h
    let p := (P.gcd m).minFac
    have hp : p.Prime := Nat.minFac_prime hg
    have hd : p ∣ P.gcd m := Nat.minFac_dvd _
    have hpd := hd.trans (Nat.gcd_dvd_left P m)
    have hmd := hd.trans (Nat.gcd_dvd_right P m)
    exact (not_le_of_gt (ht.trans_le (hfac.trans (Nat.minFac_le_of_dvd hp.two_le hmd)))) (hP p hp hpd)

/-- The total switched upper bound with individually optimal cutoff levels. -/
noncomputable def dstarOptimizedJointLoss (n a b t P : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n) : ℝ :=
  ((t.primesLE.filter (fun p => ¬p ∣ n)).card : ℝ) +
    ∑ m ∈ dstarSwitchCofactors n a,
      dstarJointSelbergEnvelope n P (dstarJointWheelEnd n m a b - a) hsq h2

lemma dstar_loss_in_le_joint_envelope (n a b t P : ℕ) (ha : 41 ≤ a) (ht : t < a)
    (hsq : Squarefree P) (h2 : 2 ∣ n) (hP : ∀ r : ℕ, r.Prime → r ∣ P → r ≤ t) :
    (dstarLossIn n a b : ℝ) ≤ dstarOptimizedJointLoss n a b t P hsq h2 := by
  classical
  choose R hR hbest using fun N : ℕ => dstar_joint_selberg_envelope_attained n P N hsq h2
  let width := fun m => dstarJointWheelEnd n m a b - a
  refine (dstar_loss_in_le_optimized_joint_selberg n a b t P (fun m => R (width m)) ha ht h2 hsq hP
    (fun m _ => Nat.pos_of_mem_divisors (hR (width m)))).trans ?_
  unfold dstarOptimizedJointLoss
  rw [← Finset.sum_attach (dstarSwitchCofactors n a) (fun m => dstarJointSelbergEnvelope n P (width m) hsq h2)]
  refine add_le_add le_rfl (Finset.sum_le_sum (fun m _ => ?_))
  rw [dstar_joint_bound_eq_cost n m.val P a (dstarJointWheelEnd n m.val a b) (R (width m.val)) hsq h2
    ((Finset.mem_filter.mp m.property).2.1.symm)
    (dstar_coprime_wheel_of_active n a t P m.val m.property ht hP) (le_max_left _ _)]
  exact (hbest (width m.val)).symm.le

lemma dstar_joint_envelope_grouped_by_width (n a b t P : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n) :
    let M := dstarSwitchCofactors n a
    let width := fun m => dstarJointWheelEnd n m a b - a
    dstarOptimizedJointLoss n a b t P hsq h2 =
      ((t.primesLE.filter (fun p => ¬p ∣ n)).card : ℝ) +
        ∑ N ∈ M.image width, ((M.filter (fun m => width m = N)).card : ℝ) *
          dstarJointSelbergEnvelope n P N hsq h2 := by
  let M := dstarSwitchCofactors n a
  let width := fun m => dstarJointWheelEnd n m a b - a
  change _ = _ + ∑ N ∈ M.image width, _
  unfold dstarOptimizedJointLoss
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem width hm)]
  refine Finset.sum_congr rfl (fun N _ => ?_)
  calc
    _ = ∑ m ∈ M.filter (fun m => width m = N), dstarJointSelbergEnvelope n P N hsq h2 :=
      Finset.sum_congr rfl (fun m hm => by
        change dstarJointSelbergEnvelope n P (width m) hsq h2 = _
        rw [(Finset.mem_filter.mp hm).2])
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma dstar_sub_mul_natAbs (n q m : ℕ) (h : q*m ≤ n) :
    (dstarJointPoly n q m).natAbs = m * (n - q*m) := by
  rw [← Int.natAbs_natCast (m * (n - q*m)), dstarJointPoly, Nat.cast_mul,
    Int.natCast_sub h, Nat.cast_mul]

private lemma dstar_buchstab_large_p_le_cofactor_envelope (n q t P : ℕ)
    (hqp : q.Prime) (hqn : ¬q ∣ n) (ht : t < q) (hsq : Squarefree P) (h2 : 2 ∣ n)
    (hP : ∀ r : ℕ, r.Prime → r ∣ P → r ≤ t) :
    (((dstarSifted n q).filter (fun p => q ∣ n-p ∧ t < p)).card : ℝ) ≤
      dstarJointSelbergEnvelope n P ((n-2)/q) hsq h2 := by
  let C := (dstarSifted n q).filter (fun p => q ∣ n-p ∧ t < p)
  let J := (Finset.Ico 1 ((n-2)/q+1)).filter (fun m => P.Coprime (dstarJointPoly n q m).natAbs)
  let f := fun p => (n-p)/q
  have hdata (p : ℕ) (hp : p ∈ C) : q*f p = n-p ∧ p ≤ n ∧ p.Prime ∧ ¬p ∣ n ∧
      2 ≤ n-p ∧ q ≤ (n-p).minFac ∧ t < p := by
    obtain ⟨hp, hdiv, hpt⟩ := Finset.mem_filter.mp hp
    rw [dstar_sifted_eq_filter_minFac] at hp
    obtain ⟨hbase, hfac⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hpn⟩ := Finset.mem_filter.mp hbase
    obtain ⟨hle, hpp⟩ := Nat.mem_primesLE.mp hpr
    have htwo := hpp.two_le
    exact ⟨Nat.mul_div_cancel' hdiv, hle.trans (Nat.sub_le _ _), hpp, hpn, by omega, hfac, hpt⟩
  have hmap (p : ℕ) (hp : p ∈ C) : f p ∈ J := by
    obtain ⟨he, hpn, hpp, hpnd, hp2, hfac, hpt⟩ := hdata p hp
    have htwo := hpp.two_le
    have hm : 0 < f p := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, mul_zero] at he
      omega
    have hprod : q * f p ≤ n-2 := by omega
    have hmle : f p ≤ (n-2)/q := (Nat.le_div_iff_mul_le hqp.pos).mpr
      (by simpa only [Nat.mul_comm (f p) q] using hprod)
    have hp' : n - q*f p = p := by rw [he, Nat.sub_sub_self hpn]
    have hcop : n.Coprime (f p) := dstar_cofactor_coprime (hprod.trans (Nat.sub_le _ _))
      (hp'.symm ▸ hpp) (hp'.symm ▸ hpnd)
    have hf : f p = 1 ∨ q ≤ (f p).minFac :=
      (dstar_minFac_mul_iff hqp hm).mp (he.symm ▸ hfac)
    have hactive : f p ∈ dstarSwitchCofactors n q :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmle⟩, hcop, hf⟩
    have hpm := dstar_coprime_wheel_of_active n q t P (f p) hactive ht hP
    have hpc : P.Coprime p := (hpp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hpt) (hP p hpp h))).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_of_le hmle⟩, by
      rw [dstar_sub_mul_natAbs n q (f p) (hprod.trans (Nat.sub_le _ _)), hp']
      exact hpm.mul_right hpc⟩
  have hinj : Set.InjOn f (↑C : Set ℕ) := by
    intro p hp p' hp' h
    obtain ⟨he, hpn, _⟩ := hdata p hp
    obtain ⟨he', hp'n, _⟩ := hdata p' hp'
    rw [h, he'] at he
    omega
  have hcard : (C.card : ℝ) ≤ (J.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_of_injOn f hmap hinj)
  obtain ⟨R, hR, he⟩ := dstar_joint_selberg_envelope_attained n P ((n-2)/q) hsq h2
  rw [he]
  refine hcard.trans ?_
  have hqP : P.Coprime q := (hqp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt ht) (hP q hqp h))).symm
  have hI : 1 ≤ (n-2)/q+1 := Nat.succ_le_succ (Nat.zero_le _)
  have hnq' := hqp.coprime_iff_not_dvd.mpr hqn
  have hb := dstar_joint_sieve_card_le_optimal n q P 1 ((n-2)/q+1) R hsq h2 hnq' hI
    (Nat.pos_of_mem_divisors hR)
  rw [dstar_joint_bound_eq_cost n q P 1 ((n-2)/q+1) R hsq h2 hnq' hqP hI, Nat.add_sub_cancel] at hb
  exact hb

private lemma dstar_buchstab_small_p_sum_le (n a b t : ℕ) :
    (∑ q ∈ dstarActiveLossPrimes n a b,
      ((dstarSifted n q).filter (fun p => q ∣ n-p ∧ p ≤ t)).card) ≤
        (t.primesLE.filter (fun p => ¬p ∣ n)).card := by
  let Q := dstarActiveLossPrimes n a b
  let C := fun q => (dstarSifted n q).filter (fun p => q ∣ n-p ∧ p ≤ t)
  let T := t.primesLE.filter (fun p => ¬p ∣ n)
  have hdata (x : Σ _ : ℕ, ℕ) (hx : x ∈ Q.sigma C) : x.2 ∈ T ∧ x.1 = (n-x.2).minFac := by
    obtain ⟨hq, hp⟩ := Finset.mem_sigma.mp hx
    obtain ⟨_, _, hqp, _⟩ := dstar_mem_active_loss_primes hq
    obtain ⟨hp, hdiv, hpt⟩ := Finset.mem_filter.mp hp
    rw [dstar_sifted_eq_filter_minFac] at hp
    obtain ⟨hbase, hfac⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hpn⟩ := Finset.mem_filter.mp hbase
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpt, (Nat.mem_primesLE.mp hpr).2⟩, hpn⟩,
      le_antisymm hfac (Nat.minFac_le_of_dvd hqp.two_le hdiv)⟩
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => x.2)
    (fun x hx => (hdata x hx).1) ?_
  rintro ⟨q,p⟩ h ⟨q',p'⟩ h' he
  change p = p' at he
  subst p'
  have eq : q = q' := (hdata ⟨q,p⟩ h).2.trans (hdata ⟨q',p⟩ h').2.symm
  subst q'
  rfl

/-- Fix the least prime factor `q` and sieve the longer cofactor interval. -/
noncomputable def dstarOptimizedCofactorLoss (n a b t P : ℕ) (hsq : Squarefree P) (h2 : 2 ∣ n) : ℝ :=
  ((t.primesLE.filter (fun p => ¬p ∣ n)).card : ℝ) +
    ∑ q ∈ dstarActiveLossPrimes n a b, dstarJointSelbergEnvelope n P ((n-2)/q) hsq h2

lemma dstar_loss_in_le_cofactor_envelope (n a b t P : ℕ) (ht : t < a)
    (hsq : Squarefree P) (h2 : 2 ∣ n) (hP : ∀ r : ℕ, r.Prime → r ∣ P → r ≤ t) :
    (dstarLossIn n a b : ℝ) ≤ dstarOptimizedCofactorLoss n a b t P hsq h2 := by
  let Q := dstarActiveLossPrimes n a b
  let S := fun q => (dstarSifted n q).filter (fun p => q ∣ n-p)
  have he (q : ℕ) : (dstarBuchstabCount n q : ℝ) =
      (((dstarSifted n q).filter (fun p => q ∣ n-p ∧ p ≤ t)).card : ℝ) +
        (((dstarSifted n q).filter (fun p => q ∣ n-p ∧ t < p)).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S q) (fun p => p ≤ t)
    simp only [S, Finset.filter_filter, not_le] at h
    exact_mod_cast h.symm
  rw [dstar_loss_in_eq_sum_active, Nat.cast_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ (Finset.sum_le_sum (fun q hq => ?_))
  · exact_mod_cast dstar_buchstab_small_p_sum_le n a b t
  · obtain ⟨hqa, _, hqp, hqn⟩ := dstar_mem_active_loss_primes hq
    exact dstar_buchstab_large_p_le_cofactor_envelope n q t P hqp hqn (ht.trans_le hqa) hsq h2 hP

/-- A wheel whose prime factors are all below the first possible least prime factor. -/
structure DstarJointWheel (a : ℕ) where
  cutoff : ℕ
  modulus : ℕ
  squarefree : Squarefree modulus
  cutoff_lt : cutoff < a
  prime_le : ∀ p : ℕ, p.Prime → p ∣ modulus → p ≤ cutoff

/-- Take the better of the two orientations on one interval. -/
noncomputable def dstarOptimizedLossIn (n a b : ℕ) (h2 : 2 ∣ n) (wheel : DstarJointWheel a) : ℝ :=
  min (dstarOptimizedJointLoss n a b wheel.cutoff wheel.modulus wheel.squarefree h2)
    (dstarOptimizedCofactorLoss n a b wheel.cutoff wheel.modulus wheel.squarefree h2)

lemma dstar_loss_in_le_optimized (n a b : ℕ) (ha : 41 ≤ a) (h2 : 2 ∣ n) (wheel : DstarJointWheel a) :
    (dstarLossIn n a b : ℝ) ≤ dstarOptimizedLossIn n a b h2 wheel :=
  le_min (dstar_loss_in_le_joint_envelope n a b _ _ ha wheel.cutoff_lt wheel.squarefree h2 wheel.prime_le)
    (dstar_loss_in_le_cofactor_envelope n a b _ _ wheel.cutoff_lt wheel.squarefree h2 wheel.prime_le)

/-- All options are compared against one common margin. The prefix can also
use the existing BMOR progression estimate. -/
noncomputable def dstarLargeLossOptimized (n : ℕ) (h30 : 30 ∣ n)
    (prefixWheel : DstarJointWheel 41) (tailWheel : DstarJointWheel 1200) : ℝ :=
  let h2 : 2 ∣ n := (by decide : (2 : ℕ) ∣ 30).trans h30
  let X := ((dstarSieveBase n).card : ℝ)
  let prefixAP := (681/1000 : ℝ) * (X * dstarSieveDensity16 n h30) +
    (5/4 : ℝ) * dstarLogScale (n-2) + 40000
  min (dstarOptimizedLossIn n 41 3000000 h2 prefixWheel)
    (min prefixAP (dstarOptimizedLossIn n 41 1200 h2 prefixWheel) +
      dstarOptimizedLossIn n 1200 3000000 h2 tailWheel)

lemma dstar_large_loss_le_optimized (n : ℕ) (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n)
    (hAP : dstarBMORInputSmall (n-2)) (prefixWheel : DstarJointWheel 41) (tailWheel : DstarJointWheel 1200) :
    (dstarLossLarge n : ℝ) ≤ dstarLargeLossOptimized n h30 prefixWheel tailWheel := by
  have h2 : 2 ∣ n := (by decide : (2 : ℕ) ∣ 30).trans h30
  rw [dstar_loss_large_eq_range]
  apply le_min (dstar_loss_in_le_optimized n 41 3000000 le_rfl h2 prefixWheel)
  rw [dstar_loss_in_split n (a := 41) (c := 1200) (b := 3000000) (by decide) (by decide), Nat.cast_add]
  exact add_le_add (le_min (dstar_loss_41_1200_le_presieved n hn hhi h30 hAP)
    (dstar_loss_in_le_optimized n 41 1200 le_rfl h2 prefixWheel))
    (dstar_loss_in_le_optimized n 1200 3000000 (by decide) h2 tailWheel)

set_option linter.constructorNameAsVariable false in
lemma dstar_target_nonempty_of_large_loss_le_optimized (n : ℕ) (hn : 0 < n) (hhi : n < 2^65)
    (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n-2))
    (prefixWheel : DstarJointWheel 41) (tailWheel : DstarJointWheel 1200)
    (hmargin : dstarSmallLossBoundActive n h30 + dstarLargeLossOptimized n h30 prefixWheel tailWheel <
      ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n) :
    ((A n 3000000).filter (fun p => 2 ≤ n-p)).Nonempty := by
  have hlarge := dstar_large_loss_le_optimized n hn hhi h30 hAP prefixWheel tailWheel
  generalize dstarLargeLossOptimized n h30 prefixWheel tailWheel = U at hlarge hmargin
  exact dstar_target_nonempty_of_large_loss_le_density n hn hhi h30 hAP U hlarge hmargin

private lemma dstar_joint_sifted_le_signed (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    let w := BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R)
    s.siftedSum ≤ s.totalMass / dstarSelbergDenominator s R +
      ∑ d ∈ s.prodPrimes.divisors, w d * s.rem d := by
  let w := BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R)
  change s.siftedSum ≤ _ + ∑ d ∈ s.prodPrimes.divisors, w d * s.rem d
  have h := s.siftedSum_le_sum_of_upperMoebius w
    (BoundingSieve.upperMoebius_lambdaSquared _ (dstar_optimal_selberg_weight_one s R hR))
  simp_rw [BoundingSieve.multSum_eq_main_err, mul_add] at h
  rw [Finset.sum_add_distrib] at h
  rw [div_eq_mul_inv, ← dstar_optimal_selberg_main s R hR]
  refine h.trans (le_of_eq ?_)
  change (_ + _) = s.totalMass * (∑ d ∈ s.prodPrimes.divisors, w d * s.nu d) + _
  rw [Finset.mul_sum]
  refine congrArg (fun z : ℝ => z + _) (Finset.sum_congr rfl (fun d _ => ?_))
  ring

/-- Retain the signed remainder after switching, and sum it first over the cofactors
at each modulus. This can be used with a separate estimate for the signed sum. -/
lemma dstar_loss_in_le_joint_signed (n a b t P : ℕ) (R : ℕ → ℕ)
    (ha : 41 ≤ a) (ht : t < a) (h2 : 2 ∣ n) (hsq : Squarefree P)
    (hP : ∀ r : ℕ, r.Prime → r ∣ P → r ≤ t)
    (hR : ∀ m ∈ dstarSwitchCofactors n a, 1 ≤ R m) :
    let M := dstarSwitchCofactors n a
    let s := fun m : ↥M => dstarJointBoundingSieve n m.val P a (dstarJointWheelEnd n m.val a b)
      hsq h2 ((Finset.mem_filter.mp m.property).2.1.symm)
    let w := fun (m : ↥M) => BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight (s m) (R m.val))
    (dstarLossIn n a b : ℝ) ≤ ((t.primesLE.filter (fun p => ¬p ∣ n)).card : ℝ) +
      ((∑ m ∈ M.attach, (s m).totalMass / dstarSelbergDenominator (s m) (R m.val)) +
        ∑ d ∈ P.divisors, ∑ m ∈ M.attach, w m d * (s m).rem d) := by
  let M := dstarSwitchCofactors n a
  let J := fun m => dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m
  let s := fun m : ↥M => dstarJointBoundingSieve n m.val P a (dstarJointWheelEnd n m.val a b)
    hsq h2 ((Finset.mem_filter.mp m.property).2.1.symm)
  let w := fun (m : ↥M) => BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight (s m) (R m.val))
  have hsplit (m : ℕ) : (J m).card =
      ((J m).filter (fun q => n-q*m ≤ t)).card + ((J m).filter (fun q => t < n-q*m)).card := by
    simpa only [not_le] using (Finset.card_filter_add_card_filter_not (s := J m) (fun q => n-q*m ≤ t)).symm
  change _ ≤ _ + ((∑ m ∈ M.attach, (s m).totalMass / dstarSelbergDenominator (s m) (R m.val)) +
    ∑ d ∈ P.divisors, ∑ m ∈ M.attach, w m d * (s m).rem d)
  rw [dstar_loss_in_eq_active_switch n a b ha, Nat.cast_sum]
  simp_rw [show dstarSwitchedBucketOn (dstarLossPrimesIn a b) n = J from rfl, hsplit, Nat.cast_add]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · exact_mod_cast dstar_switched_exception_count_le_primesLE n a b t
  · rw [← Finset.sum_attach M (fun m => (((J m).filter (fun q => t < n-q*m)).card : ℝ)),
      ← Finset.sum_comm (s := M.attach) (t := P.divisors), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun m _ => ?_)
    have hm : 0 < m.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp m.property).1).1
    have hsub := dstar_switched_nonexceptional_subset_joint n m.val a b t P ht hm hP
    have hcard : (((J m.val).filter (fun q => t < n-q*m.val)).card : ℝ) ≤ (s m).siftedSum := by
      rw [show (s m).siftedSum = _ from dstar_joint_sieve_siftedSum n m.val P a
        (dstarJointWheelEnd n m.val a b) hsq h2 ((Finset.mem_filter.mp m.property).2.1.symm)]
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (dstar_joint_sifted_le_signed (s m) (R m.val) (hR m.val m.property))

/-- Lower bound for the joint residual density when the wheel primes are at most `t`. -/
noncomputable def dstarJointDensityFloor (t : ℕ) : ℝ :=
  ∏ p ∈ t.primesLE, (1 - (if p ∣ (30 : ℕ) then 1 else 2) / (p : ℝ))

private lemma dstar_joint_density_floor_nonneg (t : ℕ) : 0 ≤ dstarJointDensityFloor t := by
  refine Finset.prod_nonneg (fun p hp => sub_nonneg.mpr ?_)
  have h := (Nat.mem_primesLE.mp hp).2.two_le
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast h
  have hp' : (0 : ℝ) < p := by linarith only [h₂]
  apply (div_le_one hp').mpr
  split <;> linarith only [h₂]

private lemma dstar_joint_cost_ge_density (n P N R t : ℕ) (hsq : Squarefree P) (h30 : 30 ∣ n)
    (h2 : 2 ∣ n) (hR : 1 ≤ R) (hP : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ t) :
    (N : ℝ) * dstarJointDensityFloor t ≤ dstarJointSelbergCost n P N R hsq h2 := by
  let s := dstarJointBoundingSieve n 1 P 0 N hsq h2 (Nat.coprime_one_left n)
  let V := ∏ p ∈ P.primeFactors, (1 - s.nu p)
  have hV : 0 < V := Finset.prod_pos (fun p hp =>
    sub_pos.mpr (s.nu_lt_one_of_dvd_prodPrimes (Nat.dvd_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hp).ne_one))
  have hν := s.nu_ne_zero (dvd_refl P)
  have hall : (∑ d ∈ P.divisors, s.selbergTerms d) = V⁻¹ := by
    have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (dvd_refl s.prodPrimes)
    change (∑ d ∈ P.divisors, if d ∣ P then s.selbergTerms d else 0) = s.selbergTerms P * (s.nu P)⁻¹ at h
    have hs : (∑ d ∈ P.divisors, if d ∣ P then s.selbergTerms d else 0) = ∑ d ∈ P.divisors, s.selbergTerms d :=
      Finset.sum_congr rfl (fun d hd => ite_eq_left (Nat.dvd_of_mem_divisors hd))
    rw [hs] at h
    rw [h, BoundingSieve.selbergTerms_apply, Finset.prod_inv_distrib]
    change s.nu P * V⁻¹ * (s.nu P)⁻¹ = V⁻¹
    rw [mul_right_comm, mul_inv_cancel₀ hν, one_mul]
  have hG : dstarSelbergDenominator s R ≤ V⁻¹ := by
    rw [← hall]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d hd _ => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le)
  have hmain : V ≤ (dstarSelbergDenominator s R)⁻¹ := by
    have h := (inv_le_inv₀ (inv_pos.mpr hV) (dstar_selberg_denominator_pos s R hR)).mpr hG
    simpa only [inv_inv] using h
  let v := fun p : ℕ => (1 - (if p ∣ (30 : ℕ) then 1 else 2) / (p : ℝ))
  have hsub : P.primeFactors ⊆ t.primesLE := by
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨hP p hp' hd, hp'⟩
  have hv (p : ℕ) (hp : p ∈ t.primesLE) : 0 ≤ v p ∧ v p ≤ 1 := by
    have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp' : (0 : ℝ) < p := by linarith only [h₂]
    dsimp only [v]
    split <;> exact ⟨sub_nonneg.mpr ((div_le_one hp').mpr (by linarith only [h₂])),
      sub_le_self _ (div_nonneg (by norm_num) hp'.le)⟩
  have hfloor : dstarJointDensityFloor t ≤ V := calc
    _ ≤ ∏ p ∈ P.primeFactors, v p := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun p hp => (hv p hp).1) (fun p hp _ => (hv p hp).2)
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun p hp => (hv p (hsub hp)).1) (fun p hp => ?_)
      obtain ⟨hpp, _, _⟩ := Nat.mem_primeFactors.mp hp
      change v p ≤ 1 - dstarJointNu n 1 p
      rw [dstar_joint_nu_eq_root_density n 1 p hpp.squarefree,
        dstar_joint_residues_prime_card n 1 p hpp (Nat.coprime_one_left n)]
      simp only [hpp.not_dvd_one, or_false]
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_right _ (by positivity)
      by_cases h : p ∣ (30 : ℕ)
      · simp only [h, h.trans h30, ite_eq_left, Nat.cast_one, le_refl]
      · simp only [h]
        split <;> norm_num
  have hval : (N : ℝ) * (dstarSelbergDenominator s R)⁻¹ ≤ dstarJointSelbergCost n P N R hsq h2 := by
    change _ ≤ ((N : ℝ) - 0) / dstarSelbergDenominator s R +
      ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight s R) d| *
        (dstarJointRounding n 1 0 N d : ℝ)
    rw [sub_zero, div_eq_mul_inv]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun d _ => by positivity))
  exact (mul_le_mul_of_nonneg_left (hfloor.trans hmain) (by positivity)).trans hval

lemma dstar_joint_envelope_ge_density (n P N t : ℕ) (hsq : Squarefree P) (h30 : 30 ∣ n)
    (h2 : 2 ∣ n) (hP : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ t) :
    (N : ℝ) * dstarJointDensityFloor t ≤ dstarJointSelbergEnvelope n P N hsq h2 :=
  Finset.le_inf' _ _ (fun R hR => dstar_joint_cost_ge_density n P N R t hsq h30 h2
    (Nat.pos_of_mem_divisors hR) hP)

/-- Prime cofactors alone give a lower bound on the mass of the switched intervals. -/
def dstarPrimeCofactorsIn (n q : ℕ) : Finset ℕ :=
  (((n-2)/q).primesLE).filter (fun m => q ≤ m ∧ ¬m ∣ n)

private lemma dstar_prime_cofactor_mem_switched (n a b q m : ℕ) (ha : 0 < a)
    (hq : q ∈ Finset.Ico a b) (hm : m ∈ dstarPrimeCofactorsIn n q) :
    m ∈ dstarSwitchCofactors n a ∧ q ∈ Finset.Ico a (dstarJointWheelEnd n m a b) := by
  obtain ⟨haq, hqb⟩ := Finset.mem_Ico.mp hq
  obtain ⟨hm', hqm, hnd⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmu, hmp⟩ := Nat.mem_primesLE.mp hm'
  have hmq := (Nat.le_div_iff_mul_le (ha.trans_le haq)).mp hmu
  have hma := (Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_le_mul_left m haq).trans hmq)
  have hfac : q ≤ m.minFac := by rw [hmp.minFac_eq]; exact hqm
  have hqbound : q ≤ min (b-1) ((n-2)/m) :=
    le_min (by omega) ((Nat.le_div_iff_mul_le hmp.pos).mpr (by simpa only [Nat.mul_comm q m] using hmq))
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmp.pos, hma⟩,
    (hmp.coprime_iff_not_dvd.mpr hnd).symm, Or.inr (haq.trans hfac)⟩, Finset.mem_Ico.mpr ⟨haq, ?_⟩⟩
  change q < max a ((if m = 1 then min (b-1) ((n-2)/m) else min (min (b-1) ((n-2)/m)) m.minFac) + 1)
  rw [ite_eq_right hmp.ne_one]
  exact (Nat.lt_succ_of_le (le_min hqbound hfac)).trans_le (le_max_right _ _)

lemma dstar_switched_mass_ge_prime_cofactors (n a b : ℕ) (ha : 0 < a) :
    (∑ q ∈ Finset.Ico a b, (dstarPrimeCofactorsIn n q).card) ≤
      ∑ m ∈ dstarSwitchCofactors n a, (dstarJointWheelEnd n m a b - a) := by
  let M := dstarSwitchCofactors n a
  let I := Finset.Ico a b
  let J := fun m => Finset.Ico a (dstarJointWheelEnd n m a b)
  calc
    _ ≤ ∑ q ∈ I, (M.filter (fun m => q ∈ J m)).card := by
      refine Finset.sum_le_sum (fun q hq => Finset.card_le_card (fun m hm => ?_))
      exact Finset.mem_filter.mpr (dstar_prime_cofactor_mem_switched n a b q m ha hq hm)
    _ = ∑ m ∈ M, (I.filter (fun q => q ∈ J m)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun m _ => ?_)
      rw [← Nat.card_Ico a (dstarJointWheelEnd n m a b)]
      exact Finset.card_le_card (fun q hq => (Finset.mem_filter.mp hq).2)

private lemma dstar_joint_loss_ge_density_of_prime_cofactors (n a b : ℕ) (ha : 0 < a) (t : ℕ)
    (h30 : 30 ∣ n) (h2 : 2 ∣ n) (wheel : DstarJointWheel a) (ht : wheel.cutoff ≤ t) :
    ((∑ q ∈ Finset.Ico a b, (dstarPrimeCofactorsIn n q).card : ℕ) : ℝ) * dstarJointDensityFloor t ≤
      dstarOptimizedJointLoss n a b wheel.cutoff wheel.modulus wheel.squarefree h2 := by
  have hm : (((∑ q ∈ Finset.Ico a b, (dstarPrimeCofactorsIn n q).card : ℕ) : ℝ)) ≤
      ∑ m ∈ dstarSwitchCofactors n a, ((dstarJointWheelEnd n m a b - a : ℕ) : ℝ) := by
    exact_mod_cast (dstar_switched_mass_ge_prime_cofactors n a b ha)
  refine (mul_le_mul_of_nonneg_right hm (dstar_joint_density_floor_nonneg t)).trans ?_
  rw [Finset.sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum (fun m _ => ?_))
  exact dstar_joint_envelope_ge_density n wheel.modulus _ t wheel.squarefree h30 h2
    (fun p hp hd => (wheel.prime_le p hp hd).trans ht)

private lemma dstar_cofactor_loss_ge_density (n a b t : ℕ) (h30 : 30 ∣ n) (h2 : 2 ∣ n)
    (wheel : DstarJointWheel a) (ht : wheel.cutoff ≤ t) :
    ((∑ q ∈ dstarActiveLossPrimes n a b, (n-2)/q : ℕ) : ℝ) * dstarJointDensityFloor t ≤
      dstarOptimizedCofactorLoss n a b wheel.cutoff wheel.modulus wheel.squarefree h2 := by
  rw [Nat.cast_sum, Finset.sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum (fun q _ => ?_))
  exact dstar_joint_envelope_ge_density n wheel.modulus _ t wheel.squarefree h30 h2
    (fun p hp hd => (wheel.prime_le p hp hd).trans ht)

private lemma dstar_joint_density_floor_ge_of_nat (t u v : ℕ) (hv : 0 < v)
    (h : u * (∏ p ∈ t.primesLE, p) ≤ v * (∏ p ∈ t.primesLE, (p - if p ∣ (30 : ℕ) then 1 else 2))) :
    (u : ℝ) / v ≤ dstarJointDensityFloor t := by
  let ρ := fun p : ℕ => if p ∣ (30 : ℕ) then 1 else 2
  have hV : dstarJointDensityFloor t = ((∏ p ∈ t.primesLE, (p - ρ p) : ℕ) : ℝ) /
      ((∏ p ∈ t.primesLE, p : ℕ) : ℝ) := by
    unfold dstarJointDensityFloor
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hp₂ := hpp.two_le
    have hplen : ρ p ≤ p := by dsimp only [ρ]; split <;> omega
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    have hρcast : (ρ p : ℝ) = if p ∣ (30 : ℕ) then 1 else 2 := by
      dsimp only [ρ]; split <;> norm_num
    rw [Nat.cast_sub hplen, hρcast, sub_div, div_self hp0]
  have hpos : 0 < ((∏ p ∈ t.primesLE, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => (Nat.mem_primesLE.mp hp).2.pos)
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [hV]
  apply (div_le_div_iff₀ hv' hpos).mpr
  rw [mul_comm _ (v : ℝ)]
  exact_mod_cast h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private lemma dstar_joint_density_floor_numeric : (783/10000 : ℝ) ≤ dstarJointDensityFloor 40 ∧ (219/10000 : ℝ) ≤ dstarJointDensityFloor 1199 := by
  exact ⟨dstar_joint_density_floor_ge_of_nat 40 783 10000 (by decide) (by decide +kernel),
    dstar_joint_density_floor_ge_of_nat 1199 219 10000 (by decide) (by decide +kernel)⟩

/-- Rational comparisons used after applying ordinary prime-counting bounds
and integrating `u / (v * (u - log v))` over the two ranges. -/
lemma dstar_joint_mass_numeric :
    let D : ℚ := 1 + 1/42 + (315/100)/42^2 + (1285/100)/42^3 +
      (713/10)/42^4 + (4632275/10000)/42^5 + 4585/42^6
    let logLower := fun s : ℚ => s - s^2/2 + s^3/3 - s^4/4
    let rounding : ℚ := (45*3000000*(3000000+64))/3999999999999999998
    42/(42-D) ≤ 513/500 ∧
      (373/100)*(513/500) < 45*logLower ((45-3714/1000)/(45-7090/1000)-1) - rounding ∧
      (101/10)*(513/500) < 45*logLower ((45-7091/1000)/(45-14914/1000)-1) - rounding := by
  norm_num

/-- The four mass bounds only involve ordinary prime counts. They are independent of the sieve weights. -/
def dstarJointMassInput (n : ℕ) : Prop :=
  let X := ((dstarSieveBase n).card : ℝ)
  (373/100 : ℝ) * X ≤ ((∑ q ∈ Finset.Ico 41 1200, (dstarPrimeCofactorsIn n q).card : ℕ) : ℝ) ∧
  (101/10 : ℝ) * X ≤ ((∑ q ∈ Finset.Ico 1200 3000000, (dstarPrimeCofactorsIn n q).card : ℕ) : ℝ) ∧
  (373/100 : ℝ) * X ≤ ((∑ q ∈ dstarActiveLossPrimes n 41 1200, (n-2)/q : ℕ) : ℝ) ∧
  (101/10 : ℝ) * X ≤ ((∑ q ∈ dstarActiveLossPrimes n 1200 3000000, (n-2)/q : ℕ) : ℝ)

private lemma dstar_optimized_loss_ge_of_mass (n a b t : ℕ) (ha : 0 < a) (h30 : 30 ∣ n) (h2 : 2 ∣ n)
    (wheel : DstarJointWheel a) (ht : wheel.cutoff ≤ t) (M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hd : D ≤ dstarJointDensityFloor t)
    (hs : M ≤ ((∑ q ∈ Finset.Ico a b, (dstarPrimeCofactorsIn n q).card : ℕ) : ℝ))
    (hc : M ≤ ((∑ q ∈ dstarActiveLossPrimes n a b, (n-2)/q : ℕ) : ℝ)) :
    M * D ≤ dstarOptimizedLossIn n a b h2 wheel := by
  refine le_min ?_ ?_
  · exact (mul_le_mul hs hd hD (hM.trans hs)).trans
      (dstar_joint_loss_ge_density_of_prime_cofactors n a b ha t h30 h2 wheel ht)
  · exact (mul_le_mul hc hd hD (hM.trans hc)).trans
      (dstar_cofactor_loss_ge_density n a b t h30 h2 wheel ht)

/-- The main terms alone already force this lower bound for the optimized upper bound. -/
lemma dstar_large_loss_optimized_ge_of_mass (n : ℕ) (h30 : 30 ∣ n) (hmass : dstarJointMassInput n)
    (prefixWheel : DstarJointWheel 41) (tailWheel : DstarJointWheel 1200) :
    (513249/1000000 : ℝ) * ((dstarSieveBase n).card : ℝ) ≤
      dstarLargeLossOptimized n h30 prefixWheel tailWheel := by
  let X := ((dstarSieveBase n).card : ℝ)
  let h2 : 2 ∣ n := (by decide : (2 : ℕ) ∣ 30).trans h30
  have hX : 0 ≤ X := by positivity
  obtain ⟨hs₁, hs₂, hc₁, hc₂⟩ := hmass
  have h40 := dstar_joint_density_floor_numeric.1
  have h1199 := dstar_joint_density_floor_numeric.2
  have ht₁ : prefixWheel.cutoff ≤ 40 := Nat.le_of_lt_succ prefixWheel.cutoff_lt
  have ht₂ : tailWheel.cutoff ≤ 1199 := Nat.le_of_lt_succ tailWheel.cutoff_lt
  have hp := dstar_optimized_loss_ge_of_mass n 41 1200 40 (by decide) h30 h2 prefixWheel ht₁ ((373/100)*X) (783/10000)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 373/100) hX) (by norm_num) h40 hs₁ hc₁
  have ht := dstar_optimized_loss_ge_of_mass n 1200 3000000 1199 (by decide) h30 h2 tailWheel ht₂ ((101/10)*X) (219/10000)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 101/10) hX) (by norm_num) h1199 hs₂ hc₂
  have hI : Finset.Ico 41 1200 ∪ Finset.Ico 1200 3000000 = Finset.Ico (41 : ℕ) 3000000 := by
    ext q; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hsall : (373/100 + 101/10 : ℝ) * X ≤
      ((∑ q ∈ Finset.Ico 41 3000000, (dstarPrimeCofactorsIn n q).card : ℕ) : ℝ) := by
    have hdis : Disjoint (Finset.Ico 41 1200) (Finset.Ico (1200 : ℕ) 3000000) := by
      refine Finset.disjoint_left.mpr (fun q h₁ h₂ => ?_)
      exact (not_le_of_gt (Finset.mem_Ico.mp h₁).2) (Finset.mem_Ico.mp h₂).1
    rw [← hI, Finset.sum_union hdis, Nat.cast_add, add_mul]
    exact add_le_add hs₁ hs₂
  have hcall : (373/100 + 101/10 : ℝ) * X ≤
      ((∑ q ∈ dstarActiveLossPrimes n 41 3000000, (n-2)/q : ℕ) : ℝ) := by
    have hsub : dstarActiveLossPrimes n 41 1200 ∪ dstarActiveLossPrimes n 1200 3000000 =
        dstarActiveLossPrimes n 41 3000000 := by
      unfold dstarActiveLossPrimes dstarLossPrimesIn
      rw [← Finset.filter_union, ← Finset.filter_union, hI]
    have hdis : Disjoint (dstarActiveLossPrimes n 41 1200) (dstarActiveLossPrimes n 1200 3000000) := by
      refine Finset.disjoint_left.mpr (fun q h₁ h₂ => ?_)
      exact (not_le_of_gt (dstar_mem_active_loss_primes h₁).2.1) (dstar_mem_active_loss_primes h₂).1
    rw [← hsub, Finset.sum_union hdis, Nat.cast_add, add_mul]
    exact add_le_add hc₁ hc₂
  have hall := dstar_optimized_loss_ge_of_mass n 41 3000000 40 (by decide) h30 h2 prefixWheel ht₁
    ((373/100 + 101/10)*X) (783/10000)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 373/100 + 101/10) hX) (by norm_num) h40 hsall hcall
  have hV := mul_le_mul_of_nonneg_left (dstar_sieveDensity16_ge n h30) hX
  have hH : 0 ≤ dstarLogScale (n-2) := by unfold dstarLogScale; positivity
  change _ ≤ min (dstarOptimizedLossIn n 41 3000000 h2 prefixWheel)
    (min ((681/1000 : ℝ)*(X*dstarSieveDensity16 n h30) + (5/4 : ℝ)*dstarLogScale (n-2) + 40000)
      (dstarOptimizedLossIn n 41 1200 h2 prefixWheel) + dstarOptimizedLossIn n 1200 3000000 h2 tailWheel)
  refine le_min (by linarith only [hall, hX]) ?_
  refine (add_le_add (le_min ?_ hp) ht).trans' ?_
  · linarith only [hV, hH, hX]
  · linarith only [hX]

/-- On the branch with every prime from seven to thirty-seven active, the
one- and two-interval bounds both exceed the remaining budget. -/
lemma dstar_no_optimized_large_loss_margin (n : ℕ) (h30 : 30 ∣ n)
    (hcop : (247357937827 : ℕ).Coprime n) (hmass : dstarJointMassInput n)
    (prefixWheel : DstarJointWheel 41) (tailWheel : DstarJointWheel 1200) :
    ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 - dstarError16 n ≤
      dstarSmallLossBoundActive n h30 + dstarLargeLossOptimized n h30 prefixWheel tailWheel := by
  let X := ((dstarSieveBase n).card : ℝ)
  have hX : 0 ≤ X := by positivity
  have hV := dstar_sieveDensity16_eq_min_of_coprime n h30
    (Nat.Coprime.coprime_dvd_left (by decide : (1001 : ℕ) ∣ 247357937827) hcop)
  have hH : 0 ≤ dstarLogScale (n-2) := by unfold dstarLogScale; positivity
  have hupper : X * dstarSieveDensity16 n h30 - dstarError16 n - dstarSmallLossBoundActive n h30 ≤
      (13669/26880 : ℝ) * X := by
    rw [dstar_small_loss_bound_active_eq_full n h30 hcop, dstarSmallLossBound, hV, dstarError16]
    linarith only [hH, hX]
  have hbound := dstar_large_loss_optimized_ge_of_mass n h30 hmass prefixWheel tailWheel
  linarith only [hupper, hbound, hX]

-- END Dstar optimized global loss

-- BEGIN Dstar exact wheel obstruction

/-- The product of all the primes below the left endpoint of a sieve band. -/
def dstarPrimorialBefore (a : ℕ) : ℕ :=
  ∏ p ∈ (a-1).primesLE, p

private lemma dstar_primorialBefore_dvd {a b : ℕ} (hab : a ≤ b) :
    dstarPrimorialBefore a ∣ dstarPrimorialBefore b := by
  apply Finset.prod_dvd_prod_of_subset _ _ id
  intro p hp
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.sub_le_sub_right hab 1), hprime⟩

private lemma dstar_joint_wheel_dvd_primorialBefore (a : ℕ) (wheel : DstarJointWheel a) :
    wheel.modulus ∣ dstarPrimorialBefore a := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree wheel.squarefree]
  apply Finset.prod_dvd_prod_of_subset _ _ id
  intro p hp
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨by have h := (wheel.prime_le p hprime hdiv).trans_lt wheel.cutoff_lt; omega,
    hprime⟩

/-- Retain prime cofactors when the complementary value passes every wheel
prime below the band. The complementary value need not itself be prime. -/
def dstarWheelSemiprimeCofactors (n a q : ℕ) : Finset ℕ :=
  (dstarPrimeCofactorsIn n q).filter (fun m => (dstarPrimorialBefore a).Coprime (n-q*m))

def dstarWheelSemiprimeCount (n a b : ℕ) : ℕ :=
  ∑ q ∈ dstarActiveLossPrimes n a b, (dstarWheelSemiprimeCofactors n a q).card

/-- Count the relaxed switched candidates without an estimate of their
distribution over residue classes. -/
def dstarExactSwitchedCount (n a b P : ℕ) : ℕ :=
  ∑ m ∈ dstarSwitchCofactors n a,
    ((Finset.Ico a (dstarJointWheelEnd n m a b)).filter
      (fun q => P.Coprime (dstarJointPoly n m q).natAbs)).card

def dstarExactCofactorCount (n a b P : ℕ) : ℕ :=
  ∑ q ∈ dstarActiveLossPrimes n a b,
    ((Finset.Ico 1 ((n-2)/q+1)).filter (fun m => P.Coprime (dstarJointPoly n q m).natAbs)).card

lemma dstar_wheel_semiprime_le_exact_switched (n a b : ℕ) (ha : 0 < a) (wheel : DstarJointWheel a) :
    dstarWheelSemiprimeCount n a b ≤ dstarExactSwitchedCount n a b wheel.modulus := by
  let Q := dstarActiveLossPrimes n a b
  let M := dstarSwitchCofactors n a
  let J := fun m => (Finset.Ico a (dstarJointWheelEnd n m a b)).filter
    (fun q => wheel.modulus.Coprime (dstarJointPoly n m q).natAbs)
  have hP := dstar_joint_wheel_dvd_primorialBefore a wheel
  change (∑ q ∈ Q, (dstarWheelSemiprimeCofactors n a q).card) ≤ ∑ m ∈ M, (J m).card
  calc
    _ ≤ ∑ q ∈ Q, (M.filter (fun m => q ∈ J m)).card := by
      refine Finset.sum_le_sum (fun q hq => Finset.card_le_card (fun m hm => ?_))
      obtain ⟨hqa, hqb, hqp, _⟩ := dstar_mem_active_loss_primes hq
      obtain ⟨hm₀, hcp⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmM, hqJ⟩ := dstar_prime_cofactor_mem_switched n a b q m ha (Finset.mem_Ico.mpr ⟨hqa,hqb⟩) hm₀
      obtain ⟨hmle, _⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hm₀).1
      have hle := (Nat.le_div_iff_mul_le hqp.pos).mp hmle
      have hpoly : (dstarJointPoly n m q).natAbs = q * (n-q*m) := by
        rw [dstar_sub_mul_natAbs n m q (hle.trans (Nat.sub_le _ _)), Nat.mul_comm m q]
      have hqP : wheel.modulus.Coprime q := (hqp.coprime_iff_not_dvd.mpr
        (fun h => (not_le_of_gt (wheel.cutoff_lt.trans_le hqa)) (wheel.prime_le q hqp h))).symm
      exact Finset.mem_filter.mpr ⟨hmM, Finset.mem_filter.mpr ⟨hqJ, by
        rw [hpoly]
        exact hqP.mul_right (Nat.Coprime.coprime_dvd_left hP hcp)⟩⟩
    _ = ∑ m ∈ M, (Q.filter (fun q => q ∈ J m)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun m _ => Finset.card_le_card (fun q hq => (Finset.mem_filter.mp hq).2))

lemma dstar_wheel_semiprime_le_exact_cofactor (n a b : ℕ) (wheel : DstarJointWheel a) :
    dstarWheelSemiprimeCount n a b ≤ dstarExactCofactorCount n a b wheel.modulus := by
  have hP := dstar_joint_wheel_dvd_primorialBefore a wheel
  refine Finset.sum_le_sum (fun q hq => Finset.card_le_card (fun m hm => ?_))
  obtain ⟨_, _, hqp, _⟩ := dstar_mem_active_loss_primes hq
  obtain ⟨hm₀, hcp⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmP, hqm, _⟩ := Finset.mem_filter.mp hm₀
  obtain ⟨hmle, hmp⟩ := Nat.mem_primesLE.mp hmP
  have hle := (Nat.le_div_iff_mul_le hqp.pos).mp hmle
  have hmW : wheel.modulus.Coprime m := (hmp.coprime_iff_not_dvd.mpr (fun h =>
    (not_le_of_gt (wheel.cutoff_lt.trans_le ((dstar_mem_active_loss_primes hq).1.trans hqm)))
      (wheel.prime_le m hmp h))).symm
  have hmn : m*q ≤ n := hle.trans (Nat.sub_le _ _)
  have hpoly : (dstarJointPoly n q m).natAbs = m * (n-q*m) :=
    dstar_sub_mul_natAbs n q m (by simpa only [Nat.mul_comm m q] using hmn)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmp.pos, Nat.lt_succ_of_le hmle⟩, by
    rw [hpoly]
    exact hmW.mul_right (Nat.Coprime.coprime_dvd_left hP hcp)⟩

lemma dstar_wheel_semiprime_split_le (n a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) :
    dstarWheelSemiprimeCount n a c + dstarWheelSemiprimeCount n c b ≤ dstarWheelSemiprimeCount n a b := by
  have hI : Finset.Ico a c ∪ Finset.Ico c b = Finset.Ico a b := by
    ext q; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hu : dstarActiveLossPrimes n a c ∪ dstarActiveLossPrimes n c b = dstarActiveLossPrimes n a b := by
    unfold dstarActiveLossPrimes dstarLossPrimesIn
    rw [← Finset.filter_union, ← Finset.filter_union, hI]
  have hd : Disjoint (dstarActiveLossPrimes n a c) (dstarActiveLossPrimes n c b) :=
    Finset.disjoint_left.mpr (fun _ hq hr =>
      (not_le_of_gt (dstar_mem_active_loss_primes hq).2.1) (dstar_mem_active_loss_primes hr).1)
  unfold dstarWheelSemiprimeCount
  rw [← hu, Finset.sum_union hd]
  apply Nat.add_le_add_left
  refine Finset.sum_le_sum (fun q _ => Finset.card_le_card (fun m hm => ?_))
  obtain ⟨hm₀, hcp⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hm₀, Nat.Coprime.coprime_dvd_left (dstar_primorialBefore_dvd hac) hcp⟩

/-- The signed sieve expression from `dstar_loss_in_le_joint_signed` before
charging for small-prime exceptions. -/
noncomputable def dstarJointSignedTotal (n a b : ℕ) (h2 : 2 ∣ n)
    (wheel : DstarJointWheel a) (R : ℕ → ℕ) : ℝ :=
  let M := dstarSwitchCofactors n a
  let s := fun m : ↥M => dstarJointBoundingSieve n m.val wheel.modulus a (dstarJointWheelEnd n m.val a b)
    wheel.squarefree h2 ((Finset.mem_filter.mp m.property).2.1.symm)
  let w := fun m : ↥M => BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight (s m) (R m.val))
  (∑ m ∈ M.attach, (s m).totalMass / dstarSelbergDenominator (s m) (R m.val)) +
    ∑ d ∈ wheel.modulus.divisors, ∑ m ∈ M.attach, w m d * (s m).rem d

lemma dstar_exact_switched_le_signed_total (n a b : ℕ) (h2 : 2 ∣ n)
    (wheel : DstarJointWheel a) (R : ℕ → ℕ) (hR : ∀ m ∈ dstarSwitchCofactors n a, 1 ≤ R m) :
    (dstarExactSwitchedCount n a b wheel.modulus : ℝ) ≤ dstarJointSignedTotal n a b h2 wheel R := by
  let M := dstarSwitchCofactors n a
  let s := fun m : ↥M => dstarJointBoundingSieve n m.val wheel.modulus a (dstarJointWheelEnd n m.val a b)
    wheel.squarefree h2 ((Finset.mem_filter.mp m.property).2.1.symm)
  let w := fun m : ↥M => BoundingSieve.lambdaSquared (dstarOptimalSelbergWeight (s m) (R m.val))
  let J := fun m => (Finset.Ico a (dstarJointWheelEnd n m a b)).filter
    (fun q => wheel.modulus.Coprime (dstarJointPoly n m q).natAbs)
  change ((∑ m ∈ M, (J m).card : ℕ) : ℝ) ≤
    (∑ m ∈ M.attach, (s m).totalMass / dstarSelbergDenominator (s m) (R m.val)) +
      ∑ d ∈ wheel.modulus.divisors, ∑ m ∈ M.attach, w m d * (s m).rem d
  rw [Nat.cast_sum, ← Finset.sum_attach M (fun m => ((J m).card : ℝ)),
    ← Finset.sum_comm (s := M.attach) (t := wheel.modulus.divisors), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun m _ => ?_)
  have he : (s m).siftedSum = ((J m.val).card : ℝ) :=
    dstar_joint_sieve_siftedSum n m.val wheel.modulus a (dstarJointWheelEnd n m.val a b)
      wheel.squarefree h2 ((Finset.mem_filter.mp m.property).2.1.symm)
  rw [← he]
  exact dstar_joint_sifted_le_signed (s m) (R m.val) (hR m.val m.property)

lemma dstar_wheel_semiprime_le_signed_total (n a b : ℕ) (ha : 0 < a) (h2 : 2 ∣ n)
    (wheel : DstarJointWheel a) (R : ℕ → ℕ) (hR : ∀ m ∈ dstarSwitchCofactors n a, 1 ≤ R m) :
    (dstarWheelSemiprimeCount n a b : ℝ) ≤ dstarJointSignedTotal n a b h2 wheel R := by
  refine le_trans ?_ (dstar_exact_switched_le_signed_total n a b h2 wheel R hR)
  exact_mod_cast dstar_wheel_semiprime_le_exact_switched n a b ha wheel

/-- The amount left for the large Buchstab loss after paying for the
small-prime loss and the lower-sieve error. -/
noncomputable def dstarRemainingLargeBudget (n : ℕ) (h30 : 30 ∣ n) : ℝ :=
  ((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30 -
    dstarError16 n - dstarSmallLossBoundActive n h30

noncomputable def dstarBmorPrefixCost (n : ℕ) (h30 : 30 ∣ n) : ℝ :=
  (681/1000 : ℝ) * (((dstarSieveBase n).card : ℝ) * dstarSieveDensity16 n h30) +
    (5/4 : ℝ) * dstarLogScale (n-2) + 40000

set_option maxRecDepth 2400 in
/-- A finite-average obstruction that also permits taking the smaller BMOR
prefix bound. The counting inputs can be supplied by explicit prime-counting bounds. -/
lemma dstar_no_uniform_exact_wheel_margin_of_average (N : Finset ℕ)
    (h30 : ∀ n ∈ N, 30 ∣ n) (hcop : ∀ n ∈ N, (1001 : ℕ).Coprime n)
    (T : ℝ) (hT : 0 < T)
    (hcap : ∀ n ∈ N, (dstarWheelSemiprimeCount n 41 1200 : ℝ) ≤
      (53/100 : ℝ) * ((dstarSieveBase n).card : ℝ))
    (hfront : (34/100 : ℝ) * T < ∑ n ∈ N.attach, (dstarWheelSemiprimeCount n.val 41 1200 : ℝ))
    (htail : (22/100 : ℝ) * T < ∑ n ∈ N.attach, (dstarWheelSemiprimeCount n.val 1200 3000000 : ℝ))
    (hbudget : (∑ n ∈ N.attach, dstarRemainingLargeBudget n.val (h30 n.val n.property)) < (517/1000 : ℝ) * T) :
    ∃ n : ↥N, ∀ Uwhole Ufront Utail : ℝ,
      (dstarWheelSemiprimeCount n.val 41 3000000 : ℝ) ≤ Uwhole →
      (dstarWheelSemiprimeCount n.val 41 1200 : ℝ) ≤ Ufront →
      (dstarWheelSemiprimeCount n.val 1200 3000000 : ℝ) ≤ Utail →
      dstarRemainingLargeBudget n.val (h30 n.val n.property) ≤
        min Uwhole (min (dstarBmorPrefixCost n.val (h30 n.val n.property)) Ufront + Utail) := by
  let F := fun n : ↥N => (dstarWheelSemiprimeCount n.val 41 1200 : ℝ)
  let G := fun n : ↥N => (dstarWheelSemiprimeCount n.val 1200 3000000 : ℝ)
  let B := fun n : ↥N => dstarRemainingLargeBudget n.val (h30 n.val n.property)
  let prefixScale : ℝ := 7491/8480
  have hscale : 0 ≤ prefixScale ∧ prefixScale ≤ 1 := by dsimp only [prefixScale]; norm_num
  have hsum : (∑ n ∈ N.attach, B n) < ∑ n ∈ N.attach, (prefixScale * F n + G n) := by
    change (34/100 : ℝ) * T < ∑ n ∈ N.attach, F n at hfront
    change (22/100 : ℝ) * T < ∑ n ∈ N.attach, G n at htail
    change (∑ n ∈ N.attach, B n) < (517/1000 : ℝ) * T at hbudget
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [prefixScale]
    linarith only [hbudget, hfront, htail, hT]
  have hex : ∃ n : ↥N, B n ≤ prefixScale * F n + G n := by
    by_contra! h
    exact (not_le_of_gt hsum) (Finset.sum_le_sum (fun n _ => (h n).le))
  obtain ⟨n, hn⟩ := hex
  have hF : 0 ≤ F n := by positivity
  have hscaled : prefixScale * F n ≤ F n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale.2 hF
  refine ⟨n, ?_⟩
  intro Uwhole Ufront Utail hwhole hf hg
  change F n ≤ Ufront at hf
  change G n ≤ Utail at hg
  refine hn.trans (le_min ?_ ?_)
  · have hsplit : F n + G n ≤ (dstarWheelSemiprimeCount n.val 41 3000000 : ℝ) := by
      dsimp only [F, G]
      exact_mod_cast dstar_wheel_semiprime_split_le n.val 41 1200 3000000 (by decide) (by decide)
    generalize (dstarWheelSemiprimeCount n.val 41 3000000 : ℝ) = exactCount at hsplit hwhole
    change prefixScale * F n + G n ≤ Uwhole
    exact le_trans (add_le_add hscaled (le_refl (G n))) (le_trans hsplit hwhole)
  · refine add_le_add (le_min ?_ (hscaled.trans hf)) hg
    have hV := dstar_sieveDensity16_eq_min_of_coprime n.val (h30 n.val n.property) (hcop n.val n.property)
    have hH : 0 ≤ dstarLogScale (n.val-2) := by unfold dstarLogScale; positivity
    have hfcap := hcap n.val n.property
    change F n ≤ _ at hfcap
    unfold dstarBmorPrefixCost
    rw [hV]
    dsimp only [prefixScale]
    linarith only [hfcap, hH]

private def dstarSignedAverageWeight (d : ℚ) : ℚ :=
  let A := (4000000000000033000 : ℚ)
  let B := (25000000000000000000 : ℚ)
  (513/(500*42)) * ((720/(30030*d))*(B^2-A^2)/2 + 2*B*(30030*d))

private def dstarSignedAverageLower (K classes a b logBound H : ℚ) : ℚ :=
  let A := (4000000000000033000 : ℚ)
  let B := (25000000000000000000 : ℚ)
  let M := (100000000 : ℚ)
  let density := (495/30030)*K
  let rounding := 990*classes + (B-A)/M + 1
  let C := density*(B-A)*(A+B-4)/(2*logBound) - rounding*(B/29)*(1+5/58)
  C*H - density*(B-A)*M*(b-a)

/-- Rounded rational comparisons for the two prime-cofactor lower bounds and
the mean remaining budget. The prime harmonic sums and Bonferroni coefficients
used as input are computed over the finite wheel bands. -/
lemma dstar_exact_wheel_average_numeric :
    0 < dstarSignedAverageWeight 1 ∧
    (34/100 : ℚ)*dstarSignedAverageWeight 1 < dstarSignedAverageLower (775/1000) 42 41 1200 40 (6256/10000) ∧
    (22/100 : ℚ)*dstarSignedAverageWeight 1 < dstarSignedAverageLower (392/1000) 1143326 1200 3000000 37 (7398/10000) ∧
    (13669/26880 : ℚ)*dstarSignedAverageWeight 1 + (11/16 : ℚ)*
      (dstarSignedAverageWeight 17/16 + dstarSignedAverageWeight 19/18 + dstarSignedAverageWeight 23/22 +
        dstarSignedAverageWeight 29/28 + dstarSignedAverageWeight 31/30 + dstarSignedAverageWeight 37/36) <
      (517/1000 : ℚ)*dstarSignedAverageWeight 1 := by
  norm_num [dstarSignedAverageWeight, dstarSignedAverageLower]

/-- Numerical upper comparison used to retain the BMOR prefix option. -/
lemma dstar_exact_wheel_prefix_cap_numeric :
    let L : ℚ := 34
    let D := 1 + 1/L + (315/100)/L^2 + (1285/100)/L^3 + (713/10)/L^4 + (4632275/10000)/L^5 + 4585/L^6
    let H := (42 : ℚ) * (121133175/10^9 / (42-6*694/1000) + 143813579/10^9 / (42-7*694/1000) +
      125968605/10^9 / (42-8*694/1000) + 117023082/10^9 / (42-9*694/1000) +
      101356935/10^9 / (42-10*694/1000) + 21744114/10^9 / (42-7091/1000))
    L*D/(L-D) < 107/100 ∧ H < 73/100 ∧
      ((11/16 : ℚ) + (107/100 + 7/840)/34)*(73/100) ≤
        (53/100)*(1-64*45/3999999999999999998) := by
  norm_num

-- END Dstar exact wheel obstruction

/-- The smallest upper cutoff compatible with `z < y` and `n ≤ z * y ^ 2`,
    for positive `n` and `z`. -/
def minSieveUpperCutoff (n z : ℕ) : ℕ :=
  max (z + 1) (Nat.sqrt ((n - 1) / z) + 1)

private theorem minSieveUpperCutoff_spec (n z : ℕ) (hn : 0 < n) (hz : 0 < z) :
    z < minSieveUpperCutoff n z ∧ n ≤ z * (minSieveUpperCutoff n z) ^ 2 := by
  have hroot : Nat.sqrt ((n - 1) / z) + 1 ≤ minSieveUpperCutoff n z :=
    le_max_right _ _
  have hfloor : (n - 1) / z < (Nat.sqrt ((n - 1) / z) + 1) ^ 2 := by
    simpa only [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt ((n - 1) / z)
  have hdiv : (n - 1) / z < (minSieveUpperCutoff n z) ^ 2 :=
    hfloor.trans_le (Nat.pow_le_pow_left hroot 2)
  have hmul : n - 1 < z * (minSieveUpperCutoff n z) ^ 2 := by
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hz).mp hdiv
  exact ⟨(Nat.lt_succ_self z).trans_le (le_max_left _ _), by omega⟩

private theorem minSieveUpperCutoff_le (n z y : ℕ) (hn : 0 < n) (hz : 0 < z)
    (hzy : z < y) (hny : n ≤ z * y ^ 2) : minSieveUpperCutoff n z ≤ y := by
  have hmul : n - 1 < y ^ 2 * z := by
    rw [Nat.mul_comm]
    omega
  have hdiv : (n - 1) / z < y ^ 2 := (Nat.div_lt_iff_lt_mul hz).mpr hmul
  have hroot : Nat.sqrt ((n - 1) / z) < y := by
    exact Nat.sqrt_lt.mpr (by simpa only [pow_two] using hdiv)
  exact max_le (by omega) (by omega)

private theorem weight_antitone_upper (z y₀ y s : ℕ) (hy : y₀ ≤ y) :
    W z y s ≤ W z y₀ s := by
  let P₀ := (Finset.Ico z y₀).filter Nat.Prime
  let P := (Finset.Ico z y).filter Nat.Prime
  have hsubset : P₀ ⊆ P := by
    intro q hq
    obtain ⟨hqr, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hzq, hqy⟩ := Finset.mem_Ico.mp hqr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hzq, hqy.trans_le hy⟩, hqp⟩
  have hcard (f : ℕ → Prop) [DecidablePred f] :
      ((P₀.filter f).card : ℤ) ≤ ((P.filter f).card : ℤ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter f hsubset)
  have hfirst := hcard (fun q => q ∣ s)
  have hsecond := hcard (fun q => q ^ 2 ∣ s)
  change (2 : ℤ) - ((P.filter (fun q => q ∣ s)).card : ℤ)
    - ((P.filter (fun q => q ^ 2 ∣ s)).card : ℤ) ≤
    (2 : ℤ) - ((P₀.filter (fun q => q ∣ s)).card : ℤ)
    - ((P₀.filter (fun q => q ^ 2 ∣ s)).card : ℤ)
  omega

theorem finite_weighted_sieve_pos_iff_count_margin (n z y : ℕ) :
    let S := (A n z).filter (fun p => 2 ≤ n - p)
    let P := (Finset.Ico z y).filter Nat.Prime
    (0 < ∑ p ∈ S, W z y (n - p)) ↔
      (∑ q ∈ P, ((S.filter (fun p => q ∣ n - p)).card : ℤ)) +
        (∑ q ∈ P, ((S.filter (fun p => q ^ 2 ∣ n - p)).card : ℤ)) <
          2 * (S.card : ℤ) := by
  intro S P
  change (0 < ∑ p ∈ S, ((2 : ℤ)
    - ((P.filter (fun q => q ∣ n - p)).card : ℤ)
    - ((P.filter (fun q => q ^ 2 ∣ n - p)).card : ℤ))) ↔ _
  have hswap (f : ℕ → ℕ) :
      (∑ p ∈ S, ((P.filter (fun q => f q ∣ n - p)).card : ℤ)) =
        ∑ q ∈ P, ((S.filter (fun p => f q ∣ n - p)).card : ℤ) := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_comm
  have htwo : (∑ _p ∈ S, (2 : ℤ)) = 2 * (S.card : ℤ) := by
    rw [mul_comm 2]
    simp [Finset.sum_const]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htwo,
    hswap (fun q => q), hswap (fun q => q ^ 2)]
  omega

theorem finite_weighted_sieve_two_factor_iff_count_margin (n : ℕ) (hn : 0 < n) :
    (∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y ^ 3 ∧ n ≤ z * y ^ 2 ∧
      0 < ∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y (n - p)) ↔
    (∃ z : ℕ, 2 < z ∧
      let y := minSieveUpperCutoff n z
      let S := (A n z).filter (fun p => 2 ≤ n - p)
      let P := (Finset.Ico z y).filter Nat.Prime
      (∑ q ∈ P, ((S.filter (fun p => q ∣ n - p)).card : ℤ)) +
        (∑ q ∈ P, ((S.filter (fun p => q ^ 2 ∣ n - p)).card : ℤ)) <
          2 * (S.card : ℤ)) := by
  constructor
  · rintro ⟨z, y, hz, hzy, _, hny, hsum⟩
    let y₀ := minSieveUpperCutoff n z
    have hy₀ : y₀ ≤ y := minSieveUpperCutoff_le n z y hn (by omega) hzy hny
    have hsum_le :
        (∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y (n - p)) ≤
          ∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y₀ (n - p) :=
      Finset.sum_le_sum (fun p _ => weight_antitone_upper z y₀ y (n - p) hy₀)
    exact ⟨z, hz, (finite_weighted_sieve_pos_iff_count_margin n z y₀).mp
      (hsum.trans_le hsum_le)⟩
  · rintro ⟨z, hz, hmargin⟩
    let y := minSieveUpperCutoff n z
    obtain ⟨hzy, hny⟩ := minSieveUpperCutoff_spec n z hn (by omega)
    have hcube : n ≤ y ^ 3 := by
      calc
        n ≤ z * y ^ 2 := hny
        _ ≤ y * y ^ 2 := Nat.mul_le_mul_right _ hzy.le
        _ = y ^ 3 := by ring
    exact ⟨z, y, hz, hzy, hcube, hny,
      (finite_weighted_sieve_pos_iff_count_margin n z y).mpr hmargin⟩

/-- Count the positive multiples of `q ^ 2` accessible to the sieve candidates. -/
private theorem sieve_square_count_le (n z q : ℕ) :
    let S := (A n z).filter (fun p => 2 ≤ n - p)
    (S.filter (fun p => q ^ 2 ∣ n - p)).card ≤ (n - 2) / q ^ 2 := by
  intro S
  let B := S.filter (fun p => q ^ 2 ∣ n - p)
  have hcount : B.card ≤ (Finset.Icc 1 ((n - 2) / q ^ 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (n - p) / q ^ 2) ?_ ?_
    · intro p hp
      obtain ⟨hpS, hdiv⟩ := Finset.mem_filter.mp (show p ∈ B from hp)
      have hrem := (Finset.mem_filter.mp hpS).2
      have hpA : p ∈ A n z := (Finset.mem_filter.mp hpS).1
      have hp2 : 2 ≤ p := (Finset.mem_filter.mp hpA).2.1.two_le
      have hmul := Nat.div_mul_cancel hdiv
      have hquot : 1 ≤ (n - p) / q ^ 2 := by
        apply Nat.pos_of_ne_zero
        intro hzero
        rw [hzero, zero_mul] at hmul
        omega
      exact Finset.mem_Icc.mpr
        ⟨hquot, Nat.div_le_div_right (Nat.sub_le_sub_left hp2 n)⟩
    · intro a ha b hb hab
      have da := Nat.div_mul_cancel (Finset.mem_filter.mp (show a ∈ B from ha)).2
      have db := Nat.div_mul_cancel (Finset.mem_filter.mp (show b ∈ B from hb)).2
      have hra := (Finset.mem_filter.mp (Finset.mem_filter.mp (show a ∈ B from ha)).1).2
      have hrb := (Finset.mem_filter.mp (Finset.mem_filter.mp (show b ∈ B from hb)).1).2
      change (n - a) / q ^ 2 = (n - b) / q ^ 2 at hab
      rw [hab, db] at da
      omega
  simpa using hcount

private theorem div_square_le_div_difference (m q : ℕ) (hq : 2 ≤ q) :
    ((m / q ^ 2 : ℕ) : ℤ) ≤ ((m / (q - 1) : ℕ) : ℤ) - ((m / q : ℕ) : ℤ) := by
  let a := m / q
  let b := m / q ^ 2
  have hb : b * q ≤ a := by
    dsimp only [b, a]
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have hq_pos : 0 < q - 1 := by omega
  have hq_eq : q - 1 + 1 = q := by omega
  have hab : a + b ≤ m / (q - 1) := by
    apply (Nat.le_div_iff_mul_le hq_pos).2
    have hb' : b * (q - 1) ≤ a :=
      (Nat.mul_le_mul_left b (Nat.sub_le q 1)).trans hb
    calc
      (a + b) * (q - 1) = a * (q - 1) + b * (q - 1) := Nat.add_mul _ _ _
      _ ≤ a * (q - 1) + a := Nat.add_le_add_left hb' _
      _ = a * (q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = a * q := by rw [hq_eq]
      _ ≤ m := Nat.div_mul_le_self _ _
  have hint : (a : ℤ) + (b : ℤ) ≤ ((m / (q - 1) : ℕ) : ℤ) := by
    exact_mod_cast hab
  change (b : ℤ) ≤ ((m / (q - 1) : ℕ) : ℤ) - (a : ℤ)
  omega

private theorem dstar_sum_div_square_tail_le (m y T : ℕ) (Q : Finset ℕ)
    (hT : 2 ≤ T) (hTy : T ≤ y) (hQ : Q ⊆ Finset.Ico T y) :
    (∑ q ∈ Q, ((m / q ^ 2 : ℕ) : ℤ)) ≤
      ((m / (T - 1) : ℕ) : ℤ) - ((m / (y - 1) : ℕ) : ℤ) := by
  calc
    _ ≤ ∑ q ∈ Finset.Ico T y, ((m / q ^ 2 : ℕ) : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => Int.natCast_nonneg _)
    _ ≤ ∑ q ∈ Finset.Ico T y, (((m / (q - 1) : ℕ) : ℤ) - ((m / q : ℕ) : ℤ)) :=
      Finset.sum_le_sum (fun _ hq =>
        div_square_le_div_difference m _ (hT.trans (Finset.mem_Ico.mp hq).1))
    _ = _ := by
      simpa only [Nat.add_sub_cancel, neg_sub_neg] using
        Finset.sum_Ico_sub (fun q => -((m / (q - 1) : ℕ) : ℤ)) hTy

/-- Bound the square divisibility loss from primes `q ≥ T` in the prime interval. -/
theorem finite_weighted_sieve_square_tail_le (n z y T : ℕ) (hT : 2 ≤ T) (hTy : T ≤ y) :
    let S := (A n z).filter (fun p => 2 ≤ n - p)
    let P := (Finset.Ico z y).filter Nat.Prime
    (∑ q ∈ P.filter (fun q => T ≤ q), ((S.filter (fun p => q ^ 2 ∣ n - p)).card : ℤ)) ≤
      (((n - 2) / (T - 1) : ℕ) : ℤ) - (((n - 2) / (y - 1) : ℕ) : ℤ) := by
  intro S P
  let m := n - 2
  let D (q : ℕ) : ℤ := (S.filter (fun p => q ^ 2 ∣ n - p)).card
  have hsubset : P.filter (fun q => T ≤ q) ⊆ Finset.Ico T y := by
    intro q hq
    obtain ⟨hqP, hqT⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Ico.mpr ⟨hqT, (Finset.mem_Ico.mp (Finset.mem_filter.mp hqP).1).2⟩
  exact (Finset.sum_le_sum (fun q _ =>
    show D q ≤ ((m / q ^ 2 : ℕ) : ℤ) from
      Int.ofNat_le.mpr (sieve_square_count_le n z q))).trans
    (dstar_sum_div_square_tail_le m y T _ hT hTy hsubset)

/-- Split the square loss at `T`. Taking `T = y` recovers the exact estimate. -/
theorem finite_weighted_sieve_count_margin_iff_square_budget (n z y : ℕ) (hy : 2 ≤ y) :
    let S := (A n z).filter (fun p => 2 ≤ n - p)
    let P := (Finset.Ico z y).filter Nat.Prime
    let D₁ := ∑ q ∈ P, ((S.filter (fun p => q ∣ n - p)).card : ℤ)
    let D₂ (q : ℕ) : ℤ := (S.filter (fun p => q ^ 2 ∣ n - p)).card
    (D₁ + (∑ q ∈ P, D₂ q) < 2 * (S.card : ℤ)) ↔
      (∃ T : ℕ, 2 ≤ T ∧ T ≤ y ∧
        D₁ + (∑ q ∈ P.filter (fun q => q < T), D₂ q) +
            (((n - 2) / (T - 1) : ℕ) : ℤ) - (((n - 2) / (y - 1) : ℕ) : ℤ) <
          2 * (S.card : ℤ)) := by
  intro S P D₁ D₂
  constructor
  · intro h
    have hfilter : P.filter (fun q => q < y) = P := by
      apply Finset.filter_true_of_mem
      intro q hq
      exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
    refine ⟨y, hy, le_rfl, ?_⟩
    simpa only [hfilter, add_sub_cancel_right] using h
  · rintro ⟨T, hT, hTy, hb⟩
    have htail :
        (∑ q ∈ P.filter (fun q => T ≤ q), D₂ q) ≤
          (((n - 2) / (T - 1) : ℕ) : ℤ) - (((n - 2) / (y - 1) : ℕ) : ℤ) :=
      finite_weighted_sieve_square_tail_le n z y T hT hTy
    have hsplit := Finset.sum_filter_add_sum_filter_not P (fun q => q < T) D₂
    simp only [not_lt] at hsplit
    omega


private theorem dstar_remainder_coprime {n z p : ℕ} (hp : p ∈ A n z) :
    n.Coprime (n - p) := by
  obtain ⟨hp_range, hp_prime, hp_not, _⟩ := Finset.mem_filter.mp hp
  have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_range)
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_one_iff]
  intro d hdn hds
  have hdp := (Nat.dvd_sub_iff_right hp_le hdn).mp hds
  rcases (Nat.dvd_prime hp_prime).mp hdp with heq | heq
  · exact heq
  · exact (hp_not (heq ▸ hdn)).elim

private def dstarWheelRank (a : ℕ) : ℕ :=
  (4 * a + 14) / 15

private def dstarWheelResidues : List ℕ :=
  [1, 7, 11, 13, 17, 19, 23, 29]

private theorem dstar_wheel_residue_rank {r : ℕ} (hr : r < 30) (hc : (30 : ℕ).Coprime r) :
    1 ≤ dstarWheelRank r ∧ dstarWheelRank r ≤ 8 ∧
      dstarWheelResidues.getD (dstarWheelRank r - 1) 0 = r := by
  have table :
      ∀ a : Fin 30, (30 : ℕ).Coprime a.val →
        1 ≤ dstarWheelRank a.val ∧ dstarWheelRank a.val ≤ 8 ∧
          dstarWheelResidues.getD (dstarWheelRank a.val - 1) 0 = a.val := by
    decide +kernel
  exact table ⟨r, hr⟩ hc

private theorem dstar_wheel_rank_inj {a b : ℕ}
    (ha : (30 : ℕ).Coprime a) (hb : (30 : ℕ).Coprime b)
    (heq : dstarWheelRank a = dstarWheelRank b) : a = b := by
  have hmod (x : ℕ) (hx : (30 : ℕ).Coprime x) : (30 : ℕ).Coprime (x % 30) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm 30 (x % 30), ← Nat.gcd_rec 30 x]
    exact hx.gcd_eq_one
  obtain ⟨ha_lo, ha_hi, ha_residue⟩ :=
    dstar_wheel_residue_rank (Nat.mod_lt a (by decide)) (hmod a ha)
  obtain ⟨hb_lo, hb_hi, hb_residue⟩ :=
    dstar_wheel_residue_rank (Nat.mod_lt b (by decide)) (hmod b hb)
  have hshift (x : ℕ) :
      dstarWheelRank x = 8 * (x / 30) + dstarWheelRank (x % 30) := by
    unfold dstarWheelRank
    omega
  rw [hshift a, hshift b] at heq
  have hblock : a / 30 = b / 30 := by omega
  have hrank : dstarWheelRank (a % 30) = dstarWheelRank (b % 30) := by omega
  have hresidue : a % 30 = b % 30 := by
    calc
      a % 30 = dstarWheelResidues.getD (dstarWheelRank (a % 30) - 1) 0 := ha_residue.symm
      _ = dstarWheelResidues.getD (dstarWheelRank (b % 30) - 1) 0 := by rw [hrank]
      _ = b % 30 := hb_residue
  omega

/-- Count the allowable quotients using the residue classes coprime to thirty. -/
private theorem dstar_divisor_count_wheel_le (n z d : ℕ) (h30 : 30 ∣ n) :
    let S := (A n z).filter (fun p => 2 ≤ n - p)
    (S.filter (fun p => d ∣ n - p)).card ≤ dstarWheelRank ((n - 2) / d) := by
  intro S
  let B := S.filter (fun p => d ∣ n - p)
  have hquotient (p : ℕ) (hp : p ∈ B) :
      1 ≤ (n - p) / d ∧ (n - p) / d ≤ (n - 2) / d ∧
        (30 : ℕ).Coprime ((n - p) / d) := by
    obtain ⟨hpS, hdiv⟩ := Finset.mem_filter.mp (show p ∈ B from hp)
    obtain ⟨hpA, hrem⟩ := Finset.mem_filter.mp hpS
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hpA).2.1.two_le
    have hpos : 1 ≤ (n - p) / d := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have hmul := Nat.div_mul_cancel hdiv
      rw [hzero, zero_mul] at hmul
      omega
    exact ⟨hpos, Nat.div_le_div_right (Nat.sub_le_sub_left hp2 n),
      ((dstar_remainder_coprime hpA).coprime_dvd_left h30).coprime_dvd_right
        (Nat.div_dvd_of_dvd hdiv)⟩
  have hcard : B.card ≤ (Finset.Icc 1 (dstarWheelRank ((n - 2) / d))).card := by
    refine Finset.card_le_card_of_injOn (fun p => dstarWheelRank ((n - p) / d)) ?_ ?_
    · intro p hp
      obtain ⟨hp_lo, hp_hi, _⟩ := hquotient p hp
      apply Finset.mem_Icc.mpr
      change 1 ≤ dstarWheelRank ((n - p) / d) ∧
        dstarWheelRank ((n - p) / d) ≤ dstarWheelRank ((n - 2) / d)
      unfold dstarWheelRank
      constructor <;> omega
    · intro a ha b hb heq
      have hquot := dstar_wheel_rank_inj (hquotient a ha).2.2 (hquotient b hb).2.2 heq
      obtain ⟨haS, haD⟩ := Finset.mem_filter.mp (show a ∈ B from ha)
      obtain ⟨hbS, hbD⟩ := Finset.mem_filter.mp (show b ∈ B from hb)
      have ha_rem := (Finset.mem_filter.mp haS).2
      have hb_rem := (Finset.mem_filter.mp hbS).2
      have ha_mul := Nat.div_mul_cancel haD
      have hb_mul := Nat.div_mul_cancel hbD
      rw [hquot, hb_mul] at ha_mul
      omega
  simpa using hcard

private theorem dstar_sum_remove_divisors (n z : ℕ) (P : Finset ℕ) (f : ℕ → ℕ)
    (hprime : ∀ q ∈ P, q.Prime) (hdiv : ∀ q, q ∣ f q) :
    let S := (A n z).filter (fun p => 2 ≤ n - p)
    (∑ q ∈ P, ((S.filter (fun p => f q ∣ n - p)).card : ℤ)) =
      ∑ q ∈ P.filter (fun q => ¬ q ∣ n), ((S.filter (fun p => f q ∣ n - p)).card : ℤ) := by
  intro S
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hnot
  have hqn : q ∣ n := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨hq, h⟩)
  have hempty : S.filter (fun p => f q ∣ n - p) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpS, hpf⟩ := Finset.mem_filter.mp hp
    have hpA := (Finset.mem_filter.mp hpS).1
    have hc := dstar_remainder_coprime hpA
    have hqone := Nat.eq_one_of_dvd_coprimes hc hqn ((hdiv q).trans hpf)
    exact (hprime q hq).ne_one hqone
  simp [hempty]

/-- Use the smaller of the unrestricted tail bound and the bound from residues modulo thirty. -/
private def dstarSquareTailBudget (n y T : ℕ) (Q : Finset ℕ) : ℤ :=
  let B := (((n - 2) / (T - 1) : ℕ) : ℤ) - (((n - 2) / (y - 1) : ℕ) : ℤ)
  min B ((4 * B + 14 * (Q.card : ℤ)) / 15)

private theorem dstar_square_tail_wheel_le (n z y T : ℕ) (Q : Finset ℕ)
    (h30 : 30 ∣ n) (hT : 2 ≤ T) (hTy : T ≤ y) (hQ : Q ⊆ Finset.Ico T y) :
    let S := (A n z).filter (fun p => 2 ≤ n - p)
    (∑ q ∈ Q, ((S.filter (fun p => q ^ 2 ∣ n - p)).card : ℤ)) ≤
      dstarSquareTailBudget n y T Q := by
  intro S
  let D (q : ℕ) : ℤ := (S.filter (fun p => q ^ 2 ∣ n - p)).card
  let F (q : ℕ) : ℤ := (↑((n - 2) / q ^ 2 : ℕ) : ℤ)
  let B : ℤ := (((n - 2) / (T - 1) : ℕ) : ℤ) - (((n - 2) / (y - 1) : ℕ) : ℤ)
  have hf : (∑ q ∈ Q, F q) ≤ B := dstar_sum_div_square_tail_le (n - 2) y T Q hT hTy hQ
  have hcount (q : ℕ) : 15 * D q ≤ 4 * F q + 14 := by
    have h : (S.filter (fun p => q ^ 2 ∣ n - p)).card ≤
        dstarWheelRank ((n - 2) / q ^ 2) :=
      dstar_divisor_count_wheel_le n z (q ^ 2) h30
    unfold dstarWheelRank at h
    have hh : 15 * (S.filter (fun p => q ^ 2 ∣ n - p)).card ≤ 4 * ((n - 2) / q ^ 2) + 14 := by
      omega
    dsimp only [D, F]
    exact_mod_cast hh
  change (∑ q ∈ Q, D q) ≤ min B ((4 * B + 14 * (Q.card : ℤ)) / 15)
  apply le_min
  · exact (Finset.sum_le_sum (fun q _ => Int.ofNat_le.mpr (sieve_square_count_le n z q))).trans hf
  · apply (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 15)).mpr
    have hsum : 15 * (∑ q ∈ Q, D q) ≤ 4 * (∑ q ∈ Q, F q) + 14 * (Q.card : ℤ) := by
      calc
        _ = ∑ q ∈ Q, 15 * D q := Finset.mul_sum _ _ _
        _ ≤ ∑ q ∈ Q, (4 * F q + 14) := Finset.sum_le_sum (fun q _ => hcount q)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
    omega

/-- Split the square budget after discarding primes that divide the target. -/
theorem finite_weighted_sieve_count_margin_iff_wheel_budget (n z y : ℕ) (h30 : 30 ∣ n)
    (hy : 2 ≤ y) :
    let S := (A n z).filter (fun p => 2 ≤ n - p)
    let P := (Finset.Ico z y).filter Nat.Prime
    let Q := P.filter (fun q => ¬ q ∣ n)
    let D₁ (q : ℕ) : ℤ := (S.filter (fun p => q ∣ n - p)).card
    let D₂ (q : ℕ) : ℤ := (S.filter (fun p => q ^ 2 ∣ n - p)).card
    ((∑ q ∈ P, D₁ q) + (∑ q ∈ P, D₂ q) < 2 * (S.card : ℤ)) ↔
      (∃ T : ℕ, 2 ≤ T ∧ T ≤ y ∧
        (∑ q ∈ Q, D₁ q) + (∑ q ∈ Q.filter (fun q => q < T), D₂ q) +
            dstarSquareTailBudget n y T (Q.filter (fun q => T ≤ q)) <
          2 * (S.card : ℤ)) := by
  intro S P Q D₁ D₂
  have hprime (q : ℕ) (hq : q ∈ P) := (Finset.mem_filter.mp hq).2
  have hfirst : ∑ q ∈ P, D₁ q = ∑ q ∈ Q, D₁ q :=
    dstar_sum_remove_divisors n z P (fun q => q) hprime dvd_refl
  have hsecond : ∑ q ∈ P, D₂ q = ∑ q ∈ Q, D₂ q :=
    dstar_sum_remove_divisors n z P (fun q => q ^ 2) hprime (fun q => by rw [pow_two]; exact dvd_mul_right q q)
  have hlt (q : ℕ) (hq : q ∈ Q) : q < y :=
    (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
  rw [hfirst, hsecond]
  constructor
  · intro h
    have hsmall : Q.filter (fun q => q < y) = Q := Finset.filter_true_of_mem hlt
    have hempty : Q.filter (fun q => y ≤ q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact (not_le_of_gt (hlt q (Finset.mem_filter.mp hq).1)) (Finset.mem_filter.mp hq).2
    refine ⟨y, hy, le_rfl, ?_⟩
    simpa [hsmall, hempty, dstarSquareTailBudget] using h
  · rintro ⟨T, hT, hTy, h⟩
    have hsubset : Q.filter (fun q => T ≤ q) ⊆ Finset.Ico T y := by
      intro q hq
      obtain ⟨hqQ, hqT⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Ico.mpr ⟨hqT, hlt q hqQ⟩
    have htail : ∑ q ∈ Q.filter (fun q => T ≤ q), D₂ q ≤
        dstarSquareTailBudget n y T (Q.filter (fun q => T ≤ q)) :=
      dstar_square_tail_wheel_le n z y T _ h30 hT hTy hsubset
    have hsplit := Finset.sum_filter_add_sum_filter_not Q (fun q => q < T) D₂
    simp only [not_lt] at hsplit
    omega

/-- If the cutoff is composite and the interval `[z,z+1)` satisfies the size
condition, every member of the sifted set contributes exactly two. -/
theorem finite_weighted_sieve_of_composite_cutoff_nonempty {n z : ℕ}
    (hz : 2 < z) (hzcomp : ¬z.Prime) (hbound : n ≤ z * (z + 1)^2)
    (hS : (dstarSifted n z).Nonempty) :
    ∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y^3 ∧ n ≤ z * y^2 ∧
      0 < ∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y (n - p) := by
  have hP : ((Finset.Ico z (z + 1)).filter Nat.Prime) = ∅ := by
    rw [Nat.Ico_succ_singleton]
    simp [hzcomp]
  have hw (s : ℕ) : W z (z + 1) s = 2 := by
    unfold W
    simp only [hP, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, sub_zero]
  have hpos : 0 < ∑ p ∈ dstarSifted n z, W z (z + 1) (n-p) := by
    have hcard : (0 : ℤ) < ((dstarSifted n z).card : ℤ) := by exact_mod_cast Finset.card_pos.mpr hS
    simpa only [hw, Finset.sum_const, nsmul_eq_mul] using
      (mul_pos hcard (by norm_num : (0 : ℤ) < 2))
  have hcube : n ≤ (z + 1)^3 := by
    calc
      n ≤ z * (z + 1)^2 := hbound
      _ ≤ (z + 1) * (z + 1)^2 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = (z + 1)^3 := by ring
  exact ⟨z, z + 1, hz, Nat.lt_succ_self _, hcube, hbound, hpos⟩

private theorem dstar_even_cutoff_exists (n : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ n ≤ (2*k)*(2*k+1)^2 := by
  let k := max 2 n
  have hk : n ≤ k := le_max_right _ _
  refine ⟨k, le_max_left _ _, (show n ≤ 2*k by omega).trans ?_⟩
  exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)

/-- The smallest even cutoff at least four for which `y = z + 1` works. -/
def dstarEvenCutoff (n : ℕ) : ℕ :=
  2 * Nat.find (dstar_even_cutoff_exists n)

lemma dstar_even_cutoff_spec (n : ℕ) :
    2 < dstarEvenCutoff n ∧ ¬(dstarEvenCutoff n).Prime ∧
      n ≤ dstarEvenCutoff n * (dstarEvenCutoff n + 1)^2 := by
  let k := Nat.find (dstar_even_cutoff_exists n)
  have hk : 2 ≤ k ∧ n ≤ (2*k)*(2*k+1)^2 := Nat.find_spec (dstar_even_cutoff_exists n)
  change 2 < 2*k ∧ ¬(2*k).Prime ∧ n ≤ (2*k)*(2*k+1)^2
  have hz : 2 < 2*k := by omega
  refine ⟨hz, fun hp => ?_, hk.2⟩
  rcases (Nat.dvd_prime hp).mp (dvd_mul_right 2 k) with h | h <;> omega

lemma dstar_even_cutoff_le (n k : ℕ) (hk : 2 ≤ k) (hbound : n ≤ (2*k)*(2*k+1)^2) :
    dstarEvenCutoff n ≤ 2*k :=
  Nat.mul_le_mul_left _ (Nat.find_min' (dstar_even_cutoff_exists n) ⟨hk, hbound⟩)

lemma dstar_even_cutoff_le_3000000 (n : ℕ) (hup : n < 27000000000000000000) :
    dstarEvenCutoff n ≤ 3000000 :=
  dstar_even_cutoff_le n 1500000 (by decide) (hup.le.trans (by decide))

theorem finite_weighted_sieve_of_adaptive_cutoff_nonempty (n : ℕ)
    (hS : (dstarSifted n (dstarEvenCutoff n)).Nonempty) :
    ∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y^3 ∧ n ≤ z * y^2 ∧
      0 < ∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y (n - p) := by
  obtain ⟨hz, hcomp, hgeom⟩ := dstar_even_cutoff_spec n
  exact finite_weighted_sieve_of_composite_cutoff_nonempty hz hcomp hgeom hS

/-- A prime pair with a large second summand gives positive weight at a composite cutoff. -/
private theorem finite_weighted_sieve_of_prime_pair {n z p q : ℕ}
    (hsum : n = p + q) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hz : 2 < z) (hzcomp : ¬ z.Prime) (hzq : z ≤ q) (hbound : n ≤ z * (z + 1) ^ 2) :
    ∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y^3 ∧ n ≤ z * y^2 ∧
      0 < ∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y (n - p) := by
  have hrem : n - p = q := by omega
  have hpn : ¬ p ∣ n := by
    intro hd
    have hdq : p ∣ q := hrem ▸ Nat.dvd_sub hd (dvd_refl p)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdq)
  have hrough : ((Finset.Ico 2 z).filter (fun r => Nat.Prime r ∧ r ∣ n - p)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hrI, hrP, hrD⟩ := Finset.mem_filter.mp hr
    have hrz := (Finset.mem_Ico.mp hrI).2
    have heq : r = q := (Nat.prime_dvd_prime_iff_eq hrP hq).mp (hrem ▸ hrD)
    omega
  let S := (A n z).filter (fun p => 2 ≤ n - p)
  have hpS : p ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpn, hrough⟩
    · simpa only [hrem] using hq.two_le
  exact finite_weighted_sieve_of_composite_cutoff_nonempty hz hzcomp hbound ⟨p, hpS⟩

/-- Check the prime certificate by Lucas's criterion and kernel reduction of modular powers. -/
private theorem dstar_prime_of_lucas {p a : ℕ} {factors : List ℕ}
    (hp : 1 < p) (hprod : factors.prod = p - 1)
    (hprime : ∀ r ∈ factors, Nat.Prime r)
    (hfull : Nat.powMod a (p - 1) p = 1)
    (hproper : ∀ r ∈ factors, Nat.powMod a ((p - 1) / r) p ≠ 1) : Nat.Prime p := by
  have castPow (k : ℕ) : ((Nat.powMod a k p : ℕ) : ZMod p) = (a : ZMod p)^k := by
    rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · simpa only [castPow, Nat.cast_one] using congrArg (fun x : ℕ => (x : ZMod p)) hfull
  · intro r hr hdiv heq
    have hmem : r ∈ factors := by
      apply mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hr)
      · exact fun t ht => Nat.prime_iff.mp (hprime t ht)
      · rwa [hprod]
    have hcast : ((Nat.powMod a ((p - 1) / r) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa only [castPow, Nat.cast_one] using heq
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : Nat.powMod a ((p - 1) / r) p < p := by
      rw [Nat.powMod_def]
      exact Nat.mod_lt _ (by omega)
    exact hproper r hmem (Nat.ModEq.eq_of_lt_of_lt hm hlt hp)

section
set_option maxRecDepth 10000

private theorem dstar_prime_55229 : Nat.Prime 55229 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 2, 13807]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_prime_162011 : Nat.Prime 162011 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 5, 17, 953]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_5624461 : Nat.Prime 5624461 := by
  refine dstar_prime_of_lucas (a := 7)
    (factors := [2, 2, 3, 3, 5, 31247]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_15924371 : Nat.Prime 15924371 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 5, 7, 11, 20681]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_17026637 : Nat.Prime 17026637 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 2, 11, 11, 127, 277]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_42393521 : Nat.Prime 42393521 := by
  refine dstar_prime_of_lucas (a := 3)
    (factors := [2, 2, 2, 2, 5, 13, 40763]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_56535509 : Nat.Prime 56535509 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 2, 1327, 10651]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_157479667 : Nat.Prime 157479667 := by
  refine dstar_prime_of_lucas (a := 5)
    (factors := [2, 3, 23, 263, 4339]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_2731697863 : Nat.Prime 2731697863 := by
  refine dstar_prime_of_lucas (a := 3)
    (factors := [2, 3, 29, 977, 16069]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_5312954681 : Nat.Prime 5312954681 := by
  refine dstar_prime_of_lucas (a := 3)
    (factors := [2, 2, 2, 5, 11, 89, 211, 643]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_4090975104371 : Nat.Prime 4090975104371 := by
  refine dstar_prime_of_lucas (a := 10)
    (factors := [2, 5, 7, 11, 5312954681]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_5312954681 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_1692047377326563 : Nat.Prime 1692047377326563 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 521, 9437, 10399, 16547]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_117647058823529329 : Nat.Prime 117647058823529329 := by
  refine dstar_prime_of_lucas (a := 7)
    (factors := [2, 2, 2, 2, 3, 3, 61, 5393, 15329, 162011]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_162011 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999994027 : Nat.Prime 3999999999999994027 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 3, 89, 2399, 55229, 56535509]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_55229 | exact dstar_prime_56535509 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999994933 : Nat.Prime 3999999999999994933 := by
  refine dstar_prime_of_lucas (a := 5)
    (factors := [2, 2, 3, 197, 1692047377326563]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_1692047377326563 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999997153 : Nat.Prime 3999999999999997153 := by
  refine dstar_prime_of_lucas (a := 7)
    (factors := [2, 2, 2, 2, 2, 3, 3, 17, 61, 5393, 15329, 162011]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_162011 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999997187 : Nat.Prime 3999999999999997187 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 17, 117647058823529329]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
      <;> first | exact dstar_prime_117647058823529329 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999997703 : Nat.Prime 3999999999999997703 := by
  refine dstar_prime_of_lucas (a := 5)
    (factors := [2, 37, 73, 181, 4090975104371]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_4090975104371 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999998171 : Nat.Prime 3999999999999998171 := by
  refine dstar_prime_of_lucas (a := 6)
    (factors := [2, 5, 11, 23, 31, 31, 31, 337, 157479667]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_157479667 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999998369 : Nat.Prime 3999999999999998369 := by
  refine dstar_prime_of_lucas (a := 3)
    (factors := [2, 2, 2, 2, 2, 11, 11, 37, 277, 17921, 5624461]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_5624461 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999998803 : Nat.Prime 3999999999999998803 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 3, 229, 8147, 8429, 42393521]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_42393521 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999998867 : Nat.Prime 3999999999999998867 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 43, 17026637, 2731697863]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_17026637 | exact dstar_prime_2731697863 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_prime_3999999999999999883 : Nat.Prime 3999999999999999883 := by
  refine dstar_prime_of_lucas (a := 2)
    (factors := [2, 3, 19, 157, 547, 25657, 15924371]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> first | exact dstar_prime_15924371 | norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end

/-- For a boundary input `4000000000000000020 + 30 * j`, each offset `b` yields the
same large summand `4000000000000000020 - b` and a small summand `b + 30 * j`. -/
private def dstarBoundaryOffsets : List ℕ :=
  [137, 1217, 1849, 2867, 2833, 5993, 5087, 1153, 2317, 1651]

private theorem dstar_boundary_large_prime {b : ℕ} (hb : b ∈ dstarBoundaryOffsets) :
    b ≤ 6000 ∧ Nat.Prime (4000000000000000020 - b) := by
  simp only [dstarBoundaryOffsets, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, dstar_prime_3999999999999999883⟩
  · exact ⟨by decide, dstar_prime_3999999999999998803⟩
  · exact ⟨by decide, dstar_prime_3999999999999998171⟩
  · exact ⟨by decide, dstar_prime_3999999999999997153⟩
  · exact ⟨by decide, dstar_prime_3999999999999997187⟩
  · exact ⟨by decide, dstar_prime_3999999999999994027⟩
  · exact ⟨by decide, dstar_prime_3999999999999994933⟩
  · exact ⟨by decide, dstar_prime_3999999999999998867⟩
  · exact ⟨by decide, dstar_prime_3999999999999997703⟩
  · exact ⟨by decide, dstar_prime_3999999999999998369⟩

private def dstarTrialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

private def dstarTrialPrimeProduct : ℕ :=
  7799922041683461553249199106329813876687996789903550945093032474868511536164700810

private theorem dstar_trial_prime_product_eq :
    dstarTrialPrimes.prod = dstarTrialPrimeProduct := by
  decide +kernel

private def dstarSmallPrimeTest (p : ℕ) : Bool :=
  if p < 200 then decide p.Prime else decide (p.Coprime dstarTrialPrimeProduct)

set_option maxRecDepth 35000 in
private theorem dstar_trial_primes_complete :
    (List.range 200).all
      (fun q => !(decide q.Prime) || decide (q ∈ dstarTrialPrimes)) = true := by
  decide +kernel

private theorem dstar_small_prime_of_check {p : ℕ} (hp : p < 40000)
    (htest : dstarSmallPrimeTest p = true) : p.Prime := by
  by_cases hsmall : p < 200
  · exact of_decide_eq_true (by simpa only [dstarSmallPrimeTest, ite_eq_left hsmall] using htest)
  have hcop : p.Coprime dstarTrialPrimeProduct :=
    of_decide_eq_true (by simpa only [dstarSmallPrimeTest, ite_eq_right hsmall] using htest)
  rw [Nat.prime_def_le_sqrt]
  refine ⟨(by decide : 2 ≤ (200 : ℕ)).trans (le_of_not_gt hsmall), ?_⟩
  intro d hd hds hdvd
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Nat.lt_of_succ_le hd))
  have hqle := Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hd) hqd
  have hsqrt : Nat.sqrt p < 200 := Nat.sqrt_lt.mpr hp
  have hqlt := (hqle.trans hds).trans_lt hsqrt
  have hqmem : q ∈ dstarTrialPrimes := by
    have hqcheck := List.all_eq_true.mp dstar_trial_primes_complete q (List.mem_range.mpr hqlt)
    have hqdec : decide q.Prime = true := decide_eq_true hq
    simpa [hqdec] using hqcheck
  have hqprod : q ∣ dstarTrialPrimeProduct := by
    rw [← dstar_trial_prime_product_eq]
    exact List.dvd_prod hqmem
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hcop (hqd.trans hdvd) hqprod)

private def dstarBoundaryCheck (j : ℕ) : Bool :=
  dstarBoundaryOffsets.any (fun b => dstarSmallPrimeTest (b + 30 * j))

private def dstarBoundaryGroupCheck (g : ℕ) : Bool :=
  (List.range 84).all (fun i => dstarBoundaryCheck (84 * g + i))

section
set_option maxRecDepth 35000

private theorem dstar_boundary_group_0 : dstarBoundaryGroupCheck 0 = true := by
  decide +kernel

private theorem dstar_boundary_group_1 : dstarBoundaryGroupCheck 1 = true := by
  decide +kernel

private theorem dstar_boundary_group_2 : dstarBoundaryGroupCheck 2 = true := by
  decide +kernel

private theorem dstar_boundary_group_3 : dstarBoundaryGroupCheck 3 = true := by
  decide +kernel

private theorem dstar_boundary_group_4 : dstarBoundaryGroupCheck 4 = true := by
  decide +kernel

private theorem dstar_boundary_group_5 : dstarBoundaryGroupCheck 5 = true := by
  decide +kernel

private theorem dstar_boundary_group_6 : dstarBoundaryGroupCheck 6 = true := by
  decide +kernel

private theorem dstar_boundary_group_7 : dstarBoundaryGroupCheck 7 = true := by
  decide +kernel

private theorem dstar_boundary_group_8 : dstarBoundaryGroupCheck 8 = true := by
  decide +kernel

private theorem dstar_boundary_group_9 : dstarBoundaryGroupCheck 9 = true := by
  decide +kernel

private theorem dstar_boundary_group_10 : dstarBoundaryGroupCheck 10 = true := by
  decide +kernel

private theorem dstar_boundary_group_11 : dstarBoundaryGroupCheck 11 = true := by
  decide +kernel

private theorem dstar_boundary_group_12 : dstarBoundaryGroupCheck 12 = true := by
  decide +kernel

end

private theorem dstar_boundary_group_checks (g : ℕ) (hg : g < 13) :
    dstarBoundaryGroupCheck g = true := by
  interval_cases g
  · exact dstar_boundary_group_0
  · exact dstar_boundary_group_1
  · exact dstar_boundary_group_2
  · exact dstar_boundary_group_3
  · exact dstar_boundary_group_4
  · exact dstar_boundary_group_5
  · exact dstar_boundary_group_6
  · exact dstar_boundary_group_7
  · exact dstar_boundary_group_8
  · exact dstar_boundary_group_9
  · exact dstar_boundary_group_10
  · exact dstar_boundary_group_11
  · exact dstar_boundary_group_12

private theorem dstar_boundary_small_prime (j : ℕ) (hj : j < 1092) :
    ∃ b ∈ dstarBoundaryOffsets, Nat.Prime (b + 30 * j) := by
  let group := j / 84
  let index := j % 84
  have hg : group < 13 := (Nat.div_lt_iff_lt_mul (by decide : 0 < (84 : ℕ))).2 hj
  have hi : index < 84 := Nat.mod_lt _ (by decide)
  have hgroup : (List.range 84).all (fun i => dstarBoundaryCheck (84 * group + i)) = true :=
    dstar_boundary_group_checks group hg
  have hcheck := List.all_eq_true.mp hgroup index (List.mem_range.mpr hi)
  have hj_eq : 84 * group + index = j := Nat.div_add_mod j 84
  rw [hj_eq] at hcheck
  obtain ⟨b, hb, hp⟩ := List.any_eq_true.mp hcheck
  have hb_le := (dstar_boundary_large_prime hb).1
  exact ⟨b, hb, dstar_small_prime_of_check (by omega) hp⟩

-- BEGIN Dstar certificates for the multiples of 47#

section
set_option maxRecDepth 20000

private theorem dstar_primorial47_lucas_56843 : Nat.Prime 56843 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 97, 293]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_59443 : Nat.Prime 59443 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 9907]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_83267 : Nat.Prime 83267 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 17, 31, 79]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_103217 : Nat.Prime 103217 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 2, 6451]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_136333 : Nat.Prime 136333 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 3, 7, 541]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_142871 : Nat.Prime 142871 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 5, 7, 13, 157]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_144169 : Nat.Prime 144169 := by
  refine dstar_prime_of_lucas (a := 23) (factors := [2, 2, 2, 3, 6007]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_153929 : Nat.Prime 153929 := by
  refine dstar_prime_of_lucas (a := 6) (factors := [2, 2, 2, 71, 271]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_158329 : Nat.Prime 158329 := by
  refine dstar_prime_of_lucas (a := 13) (factors := [2, 2, 2, 3, 3, 3, 733]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_158551 : Nat.Prime 158551 := by
  refine dstar_prime_of_lucas (a := 7) (factors := [2, 3, 5, 5, 7, 151]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_171583 : Nat.Prime 171583 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 3, 28597]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_185539 : Nat.Prime 185539 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 17, 17, 107]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_190889 : Nat.Prime 190889 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 107, 223]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_205063 : Nat.Prime 205063 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 11, 13, 239]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_212827 : Nat.Prime 212827 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 3, 79, 449]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_216289 : Nat.Prime 216289 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2, 2, 2, 2, 3, 3, 751]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_245339 : Nat.Prime 245339 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 241, 509]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_246511 : Nat.Prime 246511 := by
  refine dstar_prime_of_lucas (a := 6) (factors := [2, 3, 3, 3, 5, 11, 83]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_254537 : Nat.Prime 254537 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 31817]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_481939 : Nat.Prime 481939 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 47, 1709]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_610891 : Nat.Prime 610891 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 5, 7, 2909]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_619303 : Nat.Prime 619303 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 103217]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_103217
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_633317 : Nat.Prime 633317 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 158329]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_158329
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_725357 : Nat.Prime 725357 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 17, 10667]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_754181 : Nat.Prime 754181 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 5, 7, 5387]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_882517 : Nat.Prime 882517 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 251, 293]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1200527 : Nat.Prime 1200527 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 109, 5507]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1336393 : Nat.Prime 1336393 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 2, 3, 3, 3, 23, 269]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1413089 : Nat.Prime 1413089 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 2, 2, 44159]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1477361 : Nat.Prime 1477361 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 2, 5, 59, 313]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1491979 : Nat.Prime 1491979 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 167, 1489]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_2001539 : Nat.Prime 2001539 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 7, 11, 41, 317]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_2155007 : Nat.Prime 2155007 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 7, 153929]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_153929
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_2312641 : Nat.Prime 2312641 := by
  refine dstar_prime_of_lucas (a := 17) (factors := [2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 73]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_2477213 : Nat.Prime 2477213 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 619303]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_619303
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_2826179 : Nat.Prime 2826179 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 1413089]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1413089
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_2901403 : Nat.Prime 2901403 := by
  refine dstar_prime_of_lucas (a := 7) (factors := [2, 3, 3, 7, 23027]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_3271993 : Nat.Prime 3271993 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 2, 3, 136333]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_136333
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_4003079 : Nat.Prime 4003079 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2001539]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_2001539
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_4930553 : Nat.Prime 4930553 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 11, 43, 1303]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_5089943 : Nat.Prime 5089943 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 11, 13, 13, 37, 37]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_5090741 : Nat.Prime 5090741 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 5, 254537]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_254537
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_7330693 : Nat.Prime 7330693 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 610891]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_610891
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_7638149 : Nat.Prime 7638149 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 7, 53, 5147]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_8866439 : Nat.Prime 8866439 := by
  refine dstar_prime_of_lucas (a := 21) (factors := [2, 7, 633317]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_633317
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_10179887 : Nat.Prime 10179887 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 5089943]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_5089943
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_14919791 : Nat.Prime 14919791 := by
  refine dstar_prime_of_lucas (a := 23) (factors := [2, 5, 1491979]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1491979
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_15095287 : Nat.Prime 15095287 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 3, 17, 49331]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_15938737 : Nat.Prime 15938737 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 2, 2, 3, 11, 30187]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_18486473 : Nat.Prime 18486473 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 337, 6857]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_20087813 : Nat.Prime 20087813 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 17, 17, 17377]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_24364787 : Nat.Prime 24364787 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 71, 171583]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_171583
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_24669863 : Nat.Prime 24669863 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 7, 31, 56843]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_56843
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_38059369 : Nat.Prime 38059369 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2, 2, 3, 29, 149, 367]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_49339727 : Nat.Prime 49339727 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 24669863]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_24669863
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_73306931 : Nat.Prime 73306931 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 5, 7330693]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_7330693
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_76253171 : Nat.Prime 76253171 := by
  refine dstar_prime_of_lucas (a := 6) (factors := [2, 5, 7, 79, 13789]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_80183581 : Nat.Prime 80183581 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 5, 1336393]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1336393
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_132359267 : Nat.Prime 132359267 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 13, 5090741]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_5090741
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_144913051 : Nat.Prime 144913051 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 3, 3, 3, 3, 5, 5, 11927]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_221837677 : Nat.Prime 221837677 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 3, 18486473]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_18486473
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_257234413 : Nat.Prime 257234413 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 17, 523, 2411]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_317751809 : Nat.Prime 317751809 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 23, 223]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_343140569 : Nat.Prime 343140569 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 89, 481939]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_481939
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_345438661 : Nat.Prime 345438661 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 5, 7, 37, 22229]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_358933859 : Nat.Prime 358933859 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 7621, 23549]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_835754687 : Nat.Prime 835754687 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 13, 13, 431, 5737]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_844968251 : Nat.Prime 844968251 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 5, 5, 5, 7, 7, 23, 2999]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1058874137 : Nat.Prime 1058874137 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 132359267]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_132359267
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1595959021 : Nat.Prime 1595959021 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 3, 5, 8866439]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_8866439
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1689936503 : Nat.Prime 1689936503 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 844968251]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_844968251
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1709276971 : Nat.Prime 1709276971 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 5, 23, 2477213]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_2477213
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1776918391 : Nat.Prime 1776918391 := by
  refine dstar_prime_of_lucas (a := 6) (factors := [2, 3, 5, 13, 13, 67, 5231]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_5770634627 : Nat.Prime 5770634627 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 37, 41, 131, 14519]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_6686037497 : Nat.Prime 6686037497 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 835754687]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_835754687
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_8427748403 : Nat.Prime 8427748403 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 17, 233, 419, 2539]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_10385305783 : Nat.Prime 10385305783 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 23, 23, 3271993]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_3271993
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_15793089797 : Nat.Prime 15793089797 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 11, 358933859]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_358933859
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_20775980011 : Nat.Prime 20775980011 := by
  refine dstar_prime_of_lucas (a := 10) (factors := [2, 3, 5, 173, 4003079]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_4003079
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_39661070047 : Nat.Prime 39661070047 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 13, 701, 725357]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_725357
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_41541223133 : Nat.Prime 41541223133 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 10385305783]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_10385305783
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_63899236549 : Nat.Prime 63899236549 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 3, 7, 7, 23, 61, 25819]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_87015430267 : Nat.Prime 87015430267 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 3, 6271, 2312641]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_2312641
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_171116335603 : Nat.Prime 171116335603 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 3, 49801, 190889]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_190889
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_287367240119 : Nat.Prime 287367240119 := by
  refine dstar_prime_of_lucas (a := 7) (factors := [2, 7, 83267, 246511]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_83267
    · exact dstar_primorial47_lucas_246511
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_294185649869 : Nat.Prime 294185649869 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 11, 6686037497]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_6686037497
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_511807489201 : Nat.Prime 511807489201 := by
  refine dstar_prime_of_lucas (a := 19) (factors := [2, 2, 2, 2, 3, 3, 5, 5, 7, 7, 2901403]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_2901403
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_519321568607 : Nat.Prime 519321568607 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 216289, 1200527]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_216289
    · exact dstar_primorial47_lucas_1200527
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_575873745679 : Nat.Prime 575873745679 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 3, 7, 7, 11, 1579, 37591]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_857451863041 : Nat.Prime 857451863041 := by
  refine dstar_prime_of_lucas (a := 26) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 2069, 26981]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_948217565353 : Nat.Prime 948217565353 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 2, 3, 47, 569, 1477361]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1477361
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1044593257241 : Nat.Prime 1044593257241 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 5, 13, 263, 7638149]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_7638149
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1479632960093 : Nat.Prime 1479632960093 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 7, 199, 12049, 22039]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_4197899656771 : Nat.Prime 4197899656771 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 5, 185539, 754181]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_185539
    · exact dstar_primorial47_lucas_754181
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_5414556555613 : Nat.Prime 5414556555613 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 3, 3, 89, 1689936503]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1689936503
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_67243642837999 : Nat.Prime 67243642837999 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 3, 11, 11, 563, 773, 212827]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_212827
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_86632904889809 : Nat.Prime 86632904889809 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 2, 5414556555613]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_5414556555613
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_160804006711937 : Nat.Prime 160804006711937 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 2, 2, 2, 2, 7, 101, 1776918391]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1776918391
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_507334804115917 : Nat.Prime 507334804115917 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2, 3, 7, 29, 2459, 9203, 9203]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_605129627309309 : Nat.Prime 605129627309309 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 142871, 1058874137]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_142871
    · exact dstar_primorial47_lucas_1058874137
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1308102183408571 : Nat.Prime 1308102183408571 := by
  refine dstar_prime_of_lucas (a := 13) (factors := [2, 3, 5, 11, 113, 39749, 882517]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_882517
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_1518246376761707 : Nat.Prime 1518246376761707 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 61, 97, 8599, 14919791]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_14919791
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_3379378917600349 : Nat.Prime 3379378917600349 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 13, 349, 12589, 4930553]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_4930553
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_8957811608989469 : Nat.Prime 8957811608989469 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 7793, 287367240119]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_287367240119
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_9109478260570243 : Nat.Prime 9109478260570243 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 1518246376761707]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1518246376761707
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_14269594110703387 : Nat.Prime 14269594110703387 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 7, 13, 409, 63899236549]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_63899236549
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_32940524067240611 : Nat.Prime 32940524067240611 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 5, 158551, 20775980011]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_158551
    · exact dstar_primorial47_lucas_20775980011
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_63297477619403527 : Nat.Prime 63297477619403527 := by
  refine dstar_prime_of_lucas (a := 13) (factors := [2, 3, 3, 10179887, 345438661]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_10179887
    · exact dstar_primorial47_lucas_345438661
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_127077221734954891 : Nat.Prime 127077221734954891 := by
  refine dstar_prime_of_lucas (a := 12) (factors := [2, 3, 5, 7, 605129627309309]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_605129627309309
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_204963260862830467 : Nat.Prime 204963260862830467 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 3, 151, 769, 294185649869]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_294185649869
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_215211423905971993 : Nat.Prime 215211423905971993 := by
  refine dstar_prime_of_lucas (a := 7) (factors := [2, 2, 2, 3, 3, 53, 3571, 15793089797]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_15793089797
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_217019923266526379 : Nat.Prime 217019923266526379 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 17, 20087813, 317751809]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_20087813
    · exact dstar_primorial47_lucas_317751809
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_395286288806887333 : Nat.Prime 395286288806887333 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 32940524067240611]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_32940524067240611
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_409926521725660937 : Nat.Prime 409926521725660937 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 101, 507334804115917]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_507334804115917
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_4304228478119439773 : Nat.Prime 4304228478119439773 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 7, 7, 739, 205063, 144913051]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_205063
    · exact dstar_primorial47_lucas_144913051
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_4919118260707931221 : Nat.Prime 4919118260707931221 := by
  refine dstar_prime_of_lucas (a := 6) (factors := [2, 2, 3, 3, 3, 5, 9109478260570243]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_9109478260570243
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_5534008043296422581 : Nat.Prime 5534008043296422581 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 5, 11, 73306931, 343140569]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_73306931
    · exact dstar_primorial47_lucas_343140569
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_6148897825884914011 : Nat.Prime 6148897825884914011 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 5, 204963260862830467]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_204963260862830467
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_6763787608473405439 : Nat.Prime 6763787608473405439 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 79, 14269594110703387]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_14269594110703387
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_7378677391061896867 : Nat.Prime 7378677391061896867 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 3, 409926521725660937]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_409926521725660937
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_7993567173650388271 : Nat.Prime 7993567173650388271 := by
  refine dstar_prime_of_lucas (a := 7) (factors := [2, 3, 5, 1657, 160804006711937]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_160804006711937
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_8608456956238879673 : Nat.Prime 8608456956238879673 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 17, 63297477619403527]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_63297477619403527
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_9223346738827371037 : Nat.Prime 9223346738827371037 := by
  refine dstar_prime_of_lucas (a := 6) (factors := [2, 2, 3, 19, 641, 245339, 257234413]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_245339
    · exact dstar_primorial47_lucas_257234413
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_9838236521415862507 : Nat.Prime 9838236521415862507 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 1283, 15938737, 80183581]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_15938737
    · exact dstar_primorial47_lucas_80183581
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_10453126304004353881 : Nat.Prime 10453126304004353881 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2, 2, 3, 5, 15095287, 5770634627]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_15095287
    · exact dstar_primorial47_lucas_5770634627
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_11068016086592845313 : Nat.Prime 11068016086592845313 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 1483, 857451863041]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_857451863041
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_11682905869181336737 : Nat.Prime 11682905869181336737 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 2, 2, 2, 3, 76253171, 1595959021]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_76253171
    · exact dstar_primorial47_lucas_1595959021
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_12297795651769828147 : Nat.Prime 12297795651769828147 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 49339727, 41541223133]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_49339727
    · exact dstar_primorial47_lucas_41541223133
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_12912685434358319527 : Nat.Prime 12912685434358319527 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 7, 83, 21647, 171116335603]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_171116335603
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_13527575216946810961 : Nat.Prime 13527575216946810961 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2, 2, 2, 3, 5, 59443, 948217565353]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_59443
    · exact dstar_primorial47_lucas_948217565353
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_14142464999535302371 : Nat.Prime 14142464999535302371 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 3, 5, 61, 1741, 1479632960093]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1479632960093
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_14757354782123793773 : Nat.Prime 14757354782123793773 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 17, 217019923266526379]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_217019923266526379
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_15372244564712285197 : Nat.Prime 15372244564712285197 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 239, 10321, 519321568607]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_519321568607
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_15987134347300776599 : Nat.Prime 15987134347300776599 := by
  refine dstar_prime_of_lucas (a := 7) (factors := [2, 31, 71, 277, 457, 13313, 2155007]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_2155007
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_16602024129889267987 : Nat.Prime 16602024129889267987 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 7, 395286288806887333]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_395286288806887333
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_17216913912477759419 : Nat.Prime 17216913912477759419 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 31, 31, 8957811608989469]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_8957811608989469
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_17831803695066250819 : Nat.Prime 17831803695066250819 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 193, 229, 67243642837999]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_67243642837999
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_18446693477654742247 : Nat.Prime 18446693477654742247 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 3, 3, 179, 317, 2143, 8427748403]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_8427748403
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_19061583260243233651 : Nat.Prime 19061583260243233651 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 3, 5, 5, 127077221734954891]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_127077221734954891
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_19676473042831724983 : Nat.Prime 19676473042831724983 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 3, 23, 109, 1308102183408571]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1308102183408571
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_20291362825420216447 : Nat.Prime 20291362825420216447 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 3, 7, 521, 24364787, 38059369]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_24364787
    · exact dstar_primorial47_lucas_38059369
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_20906252608008707881 : Nat.Prime 20906252608008707881 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2, 2, 3, 5, 2011, 86632904889809]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_86632904889809
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_21521142390597199297 : Nat.Prime 21521142390597199297 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 2, 2, 2, 2, 3, 2826179, 39661070047]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_2826179
    · exact dstar_primorial47_lucas_39661070047
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_22136032173185690701 : Nat.Prime 22136032173185690701 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2, 3, 5, 5, 144169, 511807489201]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_144169
    · exact dstar_primorial47_lucas_511807489201
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_22750921955774182021 : Nat.Prime 22750921955774182021 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 2, 3, 5, 221837677, 1709276971]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_221837677
    · exact dstar_primorial47_lucas_1709276971
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_23365811738362673513 : Nat.Prime 23365811738362673513 := by
  refine dstar_prime_of_lucas (a := 3) (factors := [2, 2, 2, 17, 40927, 4197899656771]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_4197899656771
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_23980701520951164911 : Nat.Prime 23980701520951164911 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 5, 1213, 3433, 575873745679]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_575873745679
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_24595591303539656339 : Nat.Prime 24595591303539656339 := by
  refine dstar_prime_of_lucas (a := 2) (factors := [2, 31, 241, 18917, 87015430267]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_87015430267
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_25210481086128147697 : Nat.Prime 25210481086128147697 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 2, 2, 3, 3, 19, 8821, 1044593257241]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_1044593257241
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_25825370868716639161 : Nat.Prime 25825370868716639161 := by
  refine dstar_prime_of_lucas (a := 11) (factors := [2, 2, 2, 3, 5, 215211423905971993]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_215211423905971993
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_lucas_26440260651305130577 : Nat.Prime 26440260651305130577 := by
  refine dstar_prime_of_lucas (a := 5) (factors := [2, 2, 2, 2, 3, 163, 3379378917600349]) (by decide) (by decide) ?_ (by decide) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact dstar_primorial47_lucas_3379378917600349
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dstar_primorial47_prime_pair (k : ℕ) (hlo : 7 ≤ k) (hhi : k ≤ 43) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3000000 ≤ q ∧ 614889782588491410 * k = p + q := by
  interval_cases k
  · exact ⟨97, 4304228478119439773, by norm_num, dstar_primorial47_lucas_4304228478119439773, by decide, by decide, by decide⟩
  · exact ⟨59, 4919118260707931221, by norm_num, dstar_primorial47_lucas_4919118260707931221, by decide, by decide, by decide⟩
  · exact ⟨109, 5534008043296422581, by norm_num, dstar_primorial47_lucas_5534008043296422581, by decide, by decide, by decide⟩
  · exact ⟨89, 6148897825884914011, by norm_num, dstar_primorial47_lucas_6148897825884914011, by decide, by decide, by decide⟩
  · exact ⟨71, 6763787608473405439, by norm_num, dstar_primorial47_lucas_6763787608473405439, by decide, by decide, by decide⟩
  · exact ⟨53, 7378677391061896867, by norm_num, dstar_primorial47_lucas_7378677391061896867, by decide, by decide, by decide⟩
  · exact ⟨59, 7993567173650388271, by norm_num, dstar_primorial47_lucas_7993567173650388271, by decide, by decide, by decide⟩
  · exact ⟨67, 8608456956238879673, by norm_num, dstar_primorial47_lucas_8608456956238879673, by decide, by decide, by decide⟩
  · exact ⟨113, 9223346738827371037, by norm_num, dstar_primorial47_lucas_9223346738827371037, by decide, by decide, by decide⟩
  · exact ⟨53, 9838236521415862507, by norm_num, dstar_primorial47_lucas_9838236521415862507, by decide, by decide, by decide⟩
  · exact ⟨89, 10453126304004353881, by norm_num, dstar_primorial47_lucas_10453126304004353881, by decide, by decide, by decide⟩
  · exact ⟨67, 11068016086592845313, by norm_num, dstar_primorial47_lucas_11068016086592845313, by decide, by decide, by decide⟩
  · exact ⟨53, 11682905869181336737, by norm_num, dstar_primorial47_lucas_11682905869181336737, by decide, by decide, by decide⟩
  · exact ⟨53, 12297795651769828147, by norm_num, dstar_primorial47_lucas_12297795651769828147, by decide, by decide, by decide⟩
  · exact ⟨83, 12912685434358319527, by norm_num, dstar_primorial47_lucas_12912685434358319527, by decide, by decide, by decide⟩
  · exact ⟨59, 13527575216946810961, by norm_num, dstar_primorial47_lucas_13527575216946810961, by decide, by decide, by decide⟩
  · exact ⟨59, 14142464999535302371, by norm_num, dstar_primorial47_lucas_14142464999535302371, by decide, by decide, by decide⟩
  · exact ⟨67, 14757354782123793773, by norm_num, dstar_primorial47_lucas_14757354782123793773, by decide, by decide, by decide⟩
  · exact ⟨53, 15372244564712285197, by norm_num, dstar_primorial47_lucas_15372244564712285197, by decide, by decide, by decide⟩
  · exact ⟨61, 15987134347300776599, by norm_num, dstar_primorial47_lucas_15987134347300776599, by decide, by decide, by decide⟩
  · exact ⟨83, 16602024129889267987, by norm_num, dstar_primorial47_lucas_16602024129889267987, by decide, by decide, by decide⟩
  · exact ⟨61, 17216913912477759419, by norm_num, dstar_primorial47_lucas_17216913912477759419, by decide, by decide, by decide⟩
  · exact ⟨71, 17831803695066250819, by norm_num, dstar_primorial47_lucas_17831803695066250819, by decide, by decide, by decide⟩
  · exact ⟨53, 18446693477654742247, by norm_num, dstar_primorial47_lucas_18446693477654742247, by decide, by decide, by decide⟩
  · exact ⟨59, 19061583260243233651, by norm_num, dstar_primorial47_lucas_19061583260243233651, by decide, by decide, by decide⟩
  · exact ⟨137, 19676473042831724983, by norm_num, dstar_primorial47_lucas_19676473042831724983, by decide, by decide, by decide⟩
  · exact ⟨83, 20291362825420216447, by norm_num, dstar_primorial47_lucas_20291362825420216447, by decide, by decide, by decide⟩
  · exact ⟨59, 20906252608008707881, by norm_num, dstar_primorial47_lucas_20906252608008707881, by decide, by decide, by decide⟩
  · exact ⟨53, 21521142390597199297, by norm_num, dstar_primorial47_lucas_21521142390597199297, by decide, by decide, by decide⟩
  · exact ⟨59, 22136032173185690701, by norm_num, dstar_primorial47_lucas_22136032173185690701, by decide, by decide, by decide⟩
  · exact ⟨149, 22750921955774182021, by norm_num, dstar_primorial47_lucas_22750921955774182021, by decide, by decide, by decide⟩
  · exact ⟨67, 23365811738362673513, by norm_num, dstar_primorial47_lucas_23365811738362673513, by decide, by decide, by decide⟩
  · exact ⟨79, 23980701520951164911, by norm_num, dstar_primorial47_lucas_23980701520951164911, by decide, by decide, by decide⟩
  · exact ⟨61, 24595591303539656339, by norm_num, dstar_primorial47_lucas_24595591303539656339, by decide, by decide, by decide⟩
  · exact ⟨113, 25210481086128147697, by norm_num, dstar_primorial47_lucas_25210481086128147697, by decide, by decide, by decide⟩
  · exact ⟨59, 25825370868716639161, by norm_num, dstar_primorial47_lucas_25825370868716639161, by decide, by decide, by decide⟩
  · exact ⟨53, 26440260651305130577, by norm_num, dstar_primorial47_lucas_26440260651305130577, by decide, by decide, by decide⟩

/-- The D* weighted sieve statement for the multiples of `47#`. -/
theorem finite_weighted_sieve_of_primorial47_dvd (n : ℕ)
    (hn : 4000000000000000000 < n) (hupper : n < 27000000000000000000) (hdiv : 614889782588491410 ∣ n) :
    ∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y^3 ∧ n ≤ z * y^2 ∧
      0 < ∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y (n - p) := by
  obtain ⟨k, he⟩ := hdiv
  have hlo : 7 ≤ k := by omega
  have hhi : k ≤ 43 := by omega
  obtain ⟨p, q, hp, hq, hlt, hzq, hsum⟩ := dstar_primorial47_prime_pair k hlo hhi
  exact finite_weighted_sieve_of_prime_pair (z := 3000000) (he.trans hsum) hp hq hlt.ne
    (by decide) (by norm_num) hzq (hupper.le.trans (by decide))

end

-- END Dstar certificates for the multiples of 47#

/-- The weighted-sieve statement for the multiples of thirty up to the finite boundary. -/
theorem finite_weighted_sieve_boundary_through_32768
    (n : ℕ) (hn : 4000000000000000000 < n) (h30 : 30 ∣ n) (hstop : n ≤ 4000000000000032768) :
    ∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y^3 ∧ n ≤ z * y^2 ∧
      0 < ∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y (n - p) := by
  have hmod : n % 30 = 0 := Nat.mod_eq_zero_of_dvd h30
  let j := (n - 4000000000000000020) / 30
  have hj : j < 1092 := by dsimp only [j]; omega
  have hn_eq : n = 4000000000000000020 + 30 * j := by dsimp only [j]; omega
  obtain ⟨b, hb, hp⟩ := dstar_boundary_small_prime j hj
  obtain ⟨hb, hq⟩ := dstar_boundary_large_prime hb
  exact finite_weighted_sieve_of_prime_pair (z := 2000000)
    (by omega) hp hq (by omega) (by decide)
    (by norm_num) (by omega) (hstop.trans (by decide))

/-- Cover the first five multiples of thirty in the task's range. -/
theorem finite_weighted_sieve_first_five
    (n : ℕ) (hn : 4000000000000000000 < n) (h30 : 30 ∣ n)
    (hstop : n ≤ 4000000000000000140) :
    ∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y^3 ∧ n ≤ z * y^2 ∧
      0 < ∑ p ∈ (A n z).filter (fun p => 2 ≤ n - p), W z y (n - p) := by
  exact finite_weighted_sieve_boundary_through_32768 n hn h30 (hstop.trans (by decide))

private theorem dstar_exp_upper_bound :
    Real.exp (Real.exp (19 / 5)) < (27000000000000000000 : ℝ) := by
  have hsmall : Real.exp (19 / 20) < (25858 / 10000 : ℝ) := by
    refine lt_of_le_of_lt (Real.exp_bound' (x := (19 / 20 : ℝ)) (n := 10)
      (by norm_num) (by norm_num) (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hinner : Real.exp (19 / 5) < (4471 / 100 : ℝ) := by
    calc
      Real.exp (19 / 5) = (Real.exp (19 / 20)) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ (25858 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hsmall.le 4
      _ < _ := by norm_num
  have houter : Real.exp (4471 / 6400) < (20111 / 10000 : ℝ) := by
    refine lt_of_le_of_lt (Real.exp_bound' (x := (4471 / 6400 : ℝ)) (n := 10)
      (by norm_num) (by norm_num) (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  calc
    _ < Real.exp (4471 / 100) := Real.exp_lt_exp.mpr hinner
    _ = (Real.exp (4471 / 6400)) ^ 64 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (20111 / 10000 : ℝ) ^ 64 := pow_le_pow_left₀ (Real.exp_pos _).le houter.le 64
    _ < (27000000000000000000 : ℝ) := by norm_num

-- BEGIN Dstar exact prime loss

/-- Switched indices with the least-factor and interval conditions, before
testing the primality of `n - q*m`. The first coordinate is the cofactor. -/
def dstarPrimeLossIndices (n a b : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (dstarSwitchCofactors n a).sigma (fun m => (dstarLossPrimesIn a b).filter (fun q =>
    q*m ≤ n-2 ∧ ¬(n-q*m) ∣ n ∧ (m = 1 ∨ q ≤ m.minFac)))

private def dstarPrimeLossValue (n : ℕ) (j : Σ _ : ℕ, ℕ) : ℕ := n-j.2*j.1

/-- The indicator vanishes at composite prime powers as well as at all
other composite candidates. -/
noncomputable def dstarPrimeIndicator (p : ℕ) : ℝ := if p.Prime then 1 else 0

noncomputable def dstarPrimeLoss (n a b : ℕ) : ℝ :=
  ∑ j ∈ dstarPrimeLossIndices n a b, dstarPrimeIndicator (dstarPrimeLossValue n j)

lemma dstar_loss_in_eq_exact_prime_loss (n a b : ℕ) (ha : 41 ≤ a) :
    (dstarLossIn n a b : ℝ) = dstarPrimeLoss n a b := by
  rw [dstar_loss_in_eq_active_switch n a b ha, Nat.cast_sum, dstarPrimeLoss, dstarPrimeLossIndices]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  let J := (dstarLossPrimesIn a b).filter (fun q => q*m ≤ n-2 ∧ ¬(n-q*m) ∣ n ∧ (m = 1 ∨ q ≤ m.minFac))
  have hB : dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m = J.filter (fun q => (n-q*m).Prime) := by
    ext q
    simp only [J, dstarSwitchedBucketOn, Finset.mem_filter]
    exact ⟨fun ⟨hq,hprod,hp,hnd,hfac⟩ => ⟨⟨hq,hprod,hnd,hfac⟩,hp⟩,
      fun ⟨⟨hq,hprod,hnd,hfac⟩,hp⟩ => ⟨hq,hprod,hp,hnd,hfac⟩⟩
  rw [hB]
  change _ = ∑ q ∈ J, if (n-q*m).Prime then (1 : ℝ) else 0
  rw [← Finset.sum_filter]
  simp

lemma dstar_prime_loss_add (n a c b : ℕ) (ha : 41 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) :
    dstarPrimeLoss n a b = dstarPrimeLoss n a c + dstarPrimeLoss n c b := by
  rw [← dstar_loss_in_eq_exact_prime_loss n a b ha, ← dstar_loss_in_eq_exact_prime_loss n a c ha,
    ← dstar_loss_in_eq_exact_prime_loss n c b (ha.trans hac), dstar_loss_in_split n hac hcb, Nat.cast_add]

private lemma dstar_prime_loss_index_data (n a b : ℕ)
    {j : Σ _ : ℕ, ℕ} (hj : j ∈ dstarPrimeLossIndices n a b) :
    dstarPrimeLossValue n j ≤ n-2 ∧ j.2 = (n-dstarPrimeLossValue n j).minFac ∧
      j.2*j.1 = n-dstarPrimeLossValue n j ∧ 0 < j.2 := by
  obtain ⟨m,q⟩ := j
  obtain ⟨hm, hq⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hq, hprod, _, hfac⟩ := Finset.mem_filter.mp hq
  have hqp := (Finset.mem_filter.mp hq).2
  have hm0 : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hqm : 2 ≤ q*m := hqp.two_le.trans (Nat.le_mul_of_pos_right _ hm0)
  have he : n-(n-q*m) = q*m := Nat.sub_sub_self (hprod.trans (Nat.sub_le _ _))
  change n-q*m ≤ n-2 ∧ q = (n-(n-q*m)).minFac ∧ q*m = n-(n-q*m) ∧ 0 < q
  refine ⟨by omega, ?_, he.symm, hqp.pos⟩
  rw [he]
  exact le_antisymm ((dstar_minFac_mul_iff hqp hm0).mpr hfac)
    (Nat.minFac_le_of_dvd hqp.two_le (dvd_mul_right q m))

private lemma dstar_prime_loss_value_injective (n a b : ℕ) :
    Set.InjOn (dstarPrimeLossValue n) (dstarPrimeLossIndices n a b : Set (Σ _ : ℕ, ℕ)) := by
  rintro ⟨m,q⟩ hx ⟨m',q'⟩ hy hav
  obtain ⟨_, hq, hm, hq0⟩ := dstar_prime_loss_index_data n a b hx
  obtain ⟨_, hq', hm', _⟩ := dstar_prime_loss_index_data n a b hy
  rw [hav, ← hq'] at hq
  change q = q' at hq
  subst q'
  rw [hav, ← hm'] at hm
  have he : m = m' := Nat.eq_of_mul_eq_mul_left hq0 hm
  subst m'
  rfl

/-- Normalizing the von Mangoldt weight gives `1` at a prime and `1/k` at
a prime power of exponent `k`. -/
noncomputable def dstarNormalizedMangoldt (p : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt p / Real.log (p : ℝ)

lemma dstar_normalized_mangoldt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    dstarNormalizedMangoldt (p^k) = (k : ℝ)⁻¹ := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [dstarNormalizedMangoldt, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  field_simp [ne_of_gt hlog, hkR]

private lemma dstar_normalized_mangoldt_bounds (p : ℕ) :
    dstarPrimeIndicator p ≤ dstarNormalizedMangoldt p ∧
      dstarNormalizedMangoldt p ≤ dstarPrimeIndicator p +
        (if IsPrimePow p ∧ ¬p.Prime then (1/2 : ℝ) else 0) := by
  by_cases hp : p.Prime
  · have he : dstarNormalizedMangoldt p = 1 := by
      simpa only [pow_one, Nat.cast_one, inv_one] using dstar_normalized_mangoldt_prime_pow hp Nat.one_pos
    simp [dstarPrimeIndicator, hp, he]
  · by_cases hpow : IsPrimePow p
    · obtain ⟨r,k,hr,hk,he⟩ := (isPrimePow_nat_iff p).mp hpow
      have hk2 : 2 ≤ k := by
        by_contra! h
        have hk1 : k = 1 := by omega
        have he₁ := he
        rw [hk1, pow_one] at he₁
        exact hp (he₁ ▸ hr)
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have he' : dstarNormalizedMangoldt p = (k : ℝ)⁻¹ := he ▸ dstar_normalized_mangoldt_prime_pow hr hk
      rw [he']
      simp only [dstarPrimeIndicator, hp, hpow, not_false_eq_true, and_self, ite_true, ite_false, zero_add]
      exact ⟨by positivity, by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hkR⟩
    · have he : dstarNormalizedMangoldt p = 0 := by
        unfold dstarNormalizedMangoldt
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow, zero_div]
      simp [dstarPrimeIndicator, hp, hpow, he]

private lemma dstar_composite_prime_powers_card (x : ℕ) (hx : x < 2^65) :
    ((Finset.range (x+1)).filter (fun p => IsPrimePow p ∧ ¬p.Prime)).card ≤ 63 * x.sqrt := by
  let D := (Finset.Icc 2 x.sqrt) ×ˢ (Finset.Icc 2 64)
  let f := fun j : ℕ × ℕ => j.1^j.2
  calc
    _ ≤ (D.image f).card := by
      refine Finset.card_le_card (fun p hp => ?_)
      obtain ⟨hple, hpow, hnp⟩ := Finset.mem_filter.mp hp
      obtain ⟨r,k,hr,hk,he⟩ := (isPrimePow_nat_iff p).mp hpow
      have hple : r^k ≤ x := by rw [he]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hple)
      have hk2 : 2 ≤ k := by
        by_contra! h
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at he
        exact hnp (he ▸ hr)
      have hk65 : k ≤ 64 := by
        by_contra! h
        have hbig : (2 : ℕ)^65 ≤ r^k :=
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (Nat.pow_le_pow_left hr.two_le _)
        exact (not_le_of_gt hx) (hbig.trans hple)
      have hrsq := (Nat.pow_le_pow_right hr.pos hk2).trans hple
      have hrle : r ≤ x.sqrt := Nat.le_sqrt.mpr (by simpa only [pow_two] using hrsq)
      exact Finset.mem_image.mpr ⟨(r,k), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr.two_le,hrle⟩, Finset.mem_Icc.mpr ⟨hk2,hk65⟩⟩, he⟩
    _ ≤ D.card := Finset.card_image_le
    _ ≤ _ := by
      dsimp only [D]
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, show (64+1-2 : ℕ) = 63 by decide, Nat.mul_comm]
      omega

noncomputable def dstarMangoldtLoss (n a b : ℕ) : ℝ :=
  ∑ j ∈ dstarPrimeLossIndices n a b, dstarNormalizedMangoldt (dstarPrimeLossValue n j)

/-- No matter how many `q,m` pairs occur, a prime power can enter at most
once. This bounds the entire correction from normalizing von Mangoldt. -/
lemma dstar_mangoldt_loss_error (n a b : ℕ) (ha : 41 ≤ a) (hn : n < 2^65) :
    (dstarLossIn n a b : ℝ) ≤ dstarMangoldtLoss n a b ∧
      dstarMangoldtLoss n a b ≤ (dstarLossIn n a b : ℝ) + 32 * (Nat.sqrt (n-2) : ℝ) := by
  let J := dstarPrimeLossIndices n a b
  let f := dstarPrimeLossValue n
  let P := J.filter (fun j => IsPrimePow (f j) ∧ ¬(f j).Prime)
  have hP : P.card ≤ 63*(n-2).sqrt := by
    have hmap : Set.MapsTo f (P : Set (Σ _ : ℕ, ℕ))
        ((Finset.range (n-2+1)).filter (fun p => IsPrimePow p ∧ ¬p.Prime) : Set ℕ) := by
      intro j hj
      have hd := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
        (dstar_prime_loss_index_data n a b hd.1).1), hd.2⟩
    exact (Finset.card_le_card_of_injOn f hmap (fun j hj k hk => dstar_prime_loss_value_injective n a b
      (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1)).trans
      (dstar_composite_prime_powers_card _ ((Nat.sub_le _ _).trans_lt hn))
  rw [dstar_loss_in_eq_exact_prime_loss n a b ha]
  constructor
  · exact Finset.sum_le_sum (fun j _ => (dstar_normalized_mangoldt_bounds (f j)).1)
  · have hsum : (∑ j ∈ J, if IsPrimePow (f j) ∧ ¬(f j).Prime then (1/2 : ℝ) else 0) = (P.card : ℝ)/2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change (P.card : ℝ)*((1:ℝ)/2) = (P.card:ℝ)/2
      ring
    have hcast : (P.card : ℝ) ≤ 63 * ((n-2).sqrt : ℝ) := by exact_mod_cast hP
    calc
      _ ≤ ∑ j ∈ J, (dstarPrimeIndicator (f j) +
        if IsPrimePow (f j) ∧ ¬(f j).Prime then (1/2 : ℝ) else 0) :=
          Finset.sum_le_sum (fun j _ => (dstar_normalized_mangoldt_bounds (f j)).2)
      _ = dstarPrimeLoss n a b + (P.card : ℝ)/2 := by rw [Finset.sum_add_distrib, hsum]; rfl
      _ ≤ _ := by linarith only [hcast, show 0 ≤ ((n-2).sqrt : ℝ) by positivity]

/-- The correction for proper prime powers is at most one millionth of the base
on the intended interval, using the ordinary prime-count lower bound. -/
lemma dstar_mangoldt_loss_error_le_base (n a b : ℕ) (ha : 41 ≤ a)
    (hn : 4000000000000000000 < n) (hhi : n < 2^65)
    (hπ : ((n-2 : ℕ) : ℝ)/45 ≤ ((n-2).primesLE.card : ℝ)) :
    dstarMangoldtLoss n a b ≤ dstarPrimeLoss n a b + ((dstarSieveBase n).card : ℝ)/1000000 := by
  have hn0 : 0 < n := (by decide : 0 < (4000000000000000000 : ℕ)).trans hn
  have hbase := dstar_prime_count_le_base_add n hn0 hhi
  have hx : 3999999999999999999 ≤ n-2 := by omega
  have hs : 1999999999 ≤ (n-2).sqrt := Nat.le_sqrt.mpr ((by decide :
    (1999999999 : ℕ)*1999999999 ≤ 3999999999999999999).trans hx)
  have hmul : 1999999999 * (n-2).sqrt ≤ n-2 :=
    (Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le _)
  have hmulR : (1999999999 : ℝ) * ((n-2).sqrt : ℝ) ≤ ((n-2 : ℕ) : ℝ) := by exact_mod_cast hmul
  have hxR : (3999999999999999999 : ℝ) ≤ ((n-2 : ℕ) : ℝ) := by exact_mod_cast hx
  have herr := (dstar_mangoldt_loss_error n a b ha hhi).2
  rw [dstar_loss_in_eq_exact_prime_loss n a b ha] at herr
  linarith only [hbase, hπ, hmulR, hxR, herr]


/-- The budget comparison at minimum density. The hypotheses on `X` and the
log scale follow from lower bounds for ordinary prime counting in the D* range. -/
lemma dstar_large_budget_ge (n : ℕ) (h30 : 30 ∣ n) (hcop : (1001 : ℕ).Coprime n)
    (hX : (10000000 : ℝ) ≤ (dstarSieveBase n).card)
    (hH : dstarLogScale (n-2) ≤ ((dstarSieveBase n).card : ℝ)/41) :
    (505/1000 : ℝ) * ((dstarSieveBase n).card : ℝ) ≤ dstarRemainingLargeBudget n h30 := by
  have hsmall := dstar_small_loss_bound_active_le n h30
  have hV := dstar_sieveDensity16_eq_min_of_coprime n h30 hcop
  rw [dstarSmallLossBound, hV] at hsmall
  unfold dstarRemainingLargeBudget dstarError16
  rw [hV]
  linarith only [hsmall, hX, hH]

/-- A finite-average comparison for the true losses, with actual counting of
the final sifted candidates. The input `T` can be any upper bound on the total base. -/
lemma dstar_large_loss_average_lt (N : Finset ℕ) (T : ℝ) (z : ℕ) (hz : 41 ≤ z)
    (hbase : (∑ n ∈ N, ((dstarSieveBase n).card : ℝ)) ≤ T)
    (hupper : (∑ n ∈ N, ((dstarSifted n 41).card : ℝ)) ≤
      (534/1000 : ℝ)*(∑ n ∈ N, ((dstarSieveBase n).card : ℝ)))
    (hlower : (34/1000 : ℝ)*T < ∑ n ∈ N, ((dstarSifted n z).card : ℝ)) :
    (∑ n ∈ N, dstarPrimeLoss n 41 z) < (1/2 : ℝ)*(∑ n ∈ N, ((dstarSieveBase n).card : ℝ)) := by
  have hsum : (∑ n ∈ N, ((dstarSifted n 41).card : ℝ)) =
      (∑ n ∈ N, ((dstarSifted n z).card : ℝ)) + ∑ n ∈ N, dstarPrimeLoss n 41 z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← dstar_loss_in_eq_exact_prime_loss n 41 z le_rfl, ← Nat.cast_add]
    exact_mod_cast (dstar_buchstab_card n 41 z hz)
  linarith only [hsum, hbase, hupper, hlower]

/-- Positive base mass for which the pointwise large-loss margin holds. -/
lemma dstar_fixed_cutoff_positive_mass_of_prime_loss_average (N : Finset ℕ)
    (h30 : ∀ n ∈ N, 30 ∣ n) (hcop : ∀ n ∈ N, (1001 : ℕ).Coprime n)
    (hX : ∀ n ∈ N, (10000000 : ℝ) ≤ (dstarSieveBase n).card)
    (hH : ∀ n ∈ N, dstarLogScale (n-2) ≤ ((dstarSieveBase n).card : ℝ)/41)
    (hloss : (∑ n ∈ N, dstarPrimeLoss n 41 3000000) <
      (1/2 : ℝ)*(∑ n ∈ N, ((dstarSieveBase n).card : ℝ))) :
    (2/275 : ℝ)*(∑ n ∈ N, ((dstarSieveBase n).card : ℝ)) <
      ∑ n ∈ N.attach.filter (fun n => dstarPrimeLoss n.val 41 3000000 <
        dstarRemainingLargeBudget n.val (h30 n.val n.property)), ((dstarSieveBase n.val).card : ℝ) := by
  let X := fun n : ↥N => ((dstarSieveBase n.val).card : ℝ)
  let L := fun n : ↥N => dstarPrimeLoss n.val 41 3000000
  let B := fun n : ↥N => dstarRemainingLargeBudget n.val (h30 n.val n.property)
  have hlo : (505/1000 : ℝ)*(∑ n ∈ N.attach, X n) ≤ ∑ n ∈ N.attach, B n := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n _ => dstar_large_budget_ge n.val (h30 _ n.property)
      (hcop _ n.property) (hX _ n.property) (hH _ n.property))
  have htotal : (∑ n ∈ N.attach, L n) < (1/2 : ℝ)*(∑ n ∈ N.attach, X n) := by
    dsimp only [L, X]
    rw [Finset.sum_attach N (fun n => dstarPrimeLoss n 41 3000000),
      Finset.sum_attach N (fun n => ((dstarSieveBase n).card : ℝ))]
    exact hloss
  have hupper (n : ↥N) : B n - L n ≤ if L n < B n then (11/16 : ℝ)*X n else 0 := by
    by_cases h : L n < B n
    · have hV := dstar_sieveDensity16_eq_min_of_coprime n.val (h30 _ n.property) (hcop _ n.property)
      have h₁ : 0 ≤ dstarError16 n.val := by unfold dstarError16 dstarLogScale; positivity
      have h₂ : 0 ≤ dstarSmallLossBoundActive n.val (h30 _ n.property) := by
        unfold dstarSmallLossBoundActive
        refine Finset.sum_nonneg (fun q _ => ?_)
        rw [hV]
        unfold dstarLogScale
        positivity
      have h₃ : 0 ≤ L n := by
        change 0 ≤ dstarPrimeLoss n.val 41 3000000
        rw [← dstar_loss_in_eq_exact_prime_loss _ _ _ le_rfl]
        positivity
      rw [ite_eq_left h]
      dsimp only [B, X]
      rw [dstarRemainingLargeBudget, hV]
      linarith only [h₁, h₂, h₃]
    · rw [ite_eq_right h]
      exact sub_nonpos.mpr (not_lt.mp h)
  have hsum := Finset.sum_le_sum (s := N.attach) (fun n _ => hupper n)
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at hsum
  have hgoal : (2/275 : ℝ)*(∑ n ∈ N.attach, X n) <
      ∑ n ∈ N.attach.filter (fun n => L n < B n), X n := by
    linarith only [hsum, htotal, hlo]
  dsimp only [X] at hgoal
  rw [Finset.sum_attach N (fun n => ((dstarSieveBase n).card : ℝ))] at hgoal
  exact hgoal

/-- Exact rational comparisons for the CRT interval counts and the BMOR
prime-pair count in the finite averaging interval. -/
lemma dstar_prime_loss_average_numeric :
    let A : ℚ := 4000000000000033000
    let B : ℚ := 25000000000000000000
    let P : ℚ := 12000000000000000000
    let R : ℚ := 100000000000000000
    let δ : ℚ := 720/30030
    let T := (513/(500*42))*(δ*(B^2-A^2)/2 + 2*B*30030)
    let Xmin := (δ*(B-A)-30030)*((A-2)/45-64)
    let err := (7420738134810+30030)*(513/(500*42))*B + 101*B
    let rmin := (13/160)*(B-P-R)/45 - 8*B/(840*39^2) - 1
    0 < T ∧ 0 < Xmin ∧ 0 < rmin ∧
      err < ((534/1000 : ℚ)-131725440/247110827)*Xmin ∧
      (34/1000 : ℚ)*T < (P/45-37)*rmin := by
  norm_num


-- Use the numerical specifications only in arithmetic goals. Reducing these
-- endpoints inside a cardinality can start computing the whole interval.
irreducible_def dstarAverageStart : ℕ := 4000000000000033000
irreducible_def dstarAverageEnd : ℕ := 25000000000000000000
irreducible_def dstarAveragePrimeEnd : ℕ := 12000000000000000000
irreducible_def dstarAverageSecondStart : ℕ := 100000000000000000

/-- The progression family used for the finite prime-loss average. -/
def dstarPrimeAverageDomain : Finset ℕ :=
  (Finset.Ioc dstarAverageStart dstarAverageEnd).filter (fun n => 30 ∣ n ∧ (1001 : ℕ).Coprime n)

def dstarAverageFirstPrimes : Finset ℕ := dstarAveragePrimeEnd.primesLE.filter (fun p => 37 < p)

private def dstarPrimePairInterval (p : ℕ) : Finset ℕ :=
  Finset.Ioc (max dstarAverageSecondStart (dstarAverageStart-p)) (dstarAverageEnd-p)

/-- The prime progression count on the second summand, centered at `-p`. -/
def dstarPrimePairProgression (p d : ℕ) : Finset ℕ :=
  (dstarPrimePairInterval p).filter (fun r => r.Prime ∧ d ∣ p+r)

private def dstarPrimePairColumn (p : ℕ) : Finset ℕ :=
  (dstarPrimePairProgression p 30).filter (fun r => (1001 : ℕ).Coprime (p+r) ∧ p ≠ r)

noncomputable def dstarPrimePairAPError : ℝ :=
  2 * (dstarAverageEnd : ℝ) / (840*39^2)

/-- BMOR estimates in the four translated progressions, with a common
logarithmic-integral increment for each fixed first summand. -/
def dstarPrimePairAPInput : Prop :=
  ∀ p ∈ dstarAverageFirstPrimes, ∃ center : ℝ,
    ((dstarAverageEnd : ℝ)-dstarAveragePrimeEnd-dstarAverageSecondStart)/45 ≤ center ∧
    ∀ d ∈ ({30,210,330,390} : Finset ℕ),
      |((dstarPrimePairProgression p d).card : ℝ)-center/(d.totient : ℝ)| ≤ dstarPrimePairAPError

private lemma dstar_prime_pair_column_count (p : ℕ) :
    (dstarPrimePairProgression p 30).card ≤ (dstarPrimePairColumn p).card +
      (dstarPrimePairProgression p 210).card + (dstarPrimePairProgression p 330).card +
      (dstarPrimePairProgression p 390).card + 1 := by
  let G := dstarPrimePairColumn p
  let B₇ := dstarPrimePairProgression p 210
  let B₁₁ := dstarPrimePairProgression p 330
  let B₁₃ := dstarPrimePairProgression p 390
  let E : Finset ℕ := {p}
  have hsub : dstarPrimePairProgression p 30 ⊆ ((((G ∪ B₇) ∪ B₁₁) ∪ B₁₃) ∪ E) := by
    intro r hr
    obtain ⟨hI,hprime,h30⟩ := Finset.mem_filter.mp hr
    by_cases he : p = r
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he.symm)
    by_cases hc : (1001 : ℕ).Coprime (p+r)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hc,he⟩))))
    have hbad : (7 ∣ p+r) ∨ (11 ∣ p+r) ∨ (13 ∣ p+r) := by
      by_contra! h
      exact hc (by
        rw [show (1001 : ℕ) = (7*11)*13 by decide, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
        exact ⟨⟨(Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h.1,
          (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr h.2.1⟩,
          (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr h.2.2⟩)
    rcases hbad with h₇ | h₁₁ | h₁₃
    · have hD : 210 ∣ p+r := (by decide : (30 : ℕ).Coprime 7).mul_dvd_of_dvd_of_dvd h30 h₇
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,hprime,hD⟩))))
    · have hD : 330 ∣ p+r := (by decide : (30 : ℕ).Coprime 11).mul_dvd_of_dvd_of_dvd h30 h₁₁
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,hprime,hD⟩)))
    · have hD : 390 ∣ p+r := (by decide : (30 : ℕ).Coprime 13).mul_dvd_of_dvd_of_dvd h30 h₁₃
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,hprime,hD⟩))
  calc
    _ ≤ ((((G ∪ B₇) ∪ B₁₁) ∪ B₁₃) ∪ E).card := Finset.card_le_card hsub
    _ ≤ _ := by
      have h₀ := Finset.card_union_le G B₇
      have h₁ := Finset.card_union_le (G ∪ B₇) B₁₁
      have h₂ := Finset.card_union_le ((G ∪ B₇) ∪ B₁₁) B₁₃
      have h₃ := Finset.card_union_le (((G ∪ B₇) ∪ B₁₁) ∪ B₁₃) E
      have hE : E.card = 1 := Finset.card_singleton p
      linarith only [h₀,h₁,h₂,h₃,hE]

noncomputable def dstarPrimePairColumnLower : ℝ :=
  (13/160 : ℝ)*((dstarAverageEnd : ℝ)-dstarAveragePrimeEnd-dstarAverageSecondStart)/45 -
    4*dstarPrimePairAPError - 1

private lemma dstar_prime_pair_column_ge (p : ℕ) (hp : p ∈ dstarAverageFirstPrimes) (hAP : dstarPrimePairAPInput) :
    dstarPrimePairColumnLower ≤ ((dstarPrimePairColumn p).card : ℝ) := by
  obtain ⟨center, hcenter, h⟩ := hAP p hp
  have h₀ := (abs_le.mp (h 30 (by decide))).1
  have h₁ := (abs_le.mp (h 210 (by decide))).2
  have h₂ := (abs_le.mp (h 330 (by decide))).2
  have h₃ := (abs_le.mp (h 390 (by decide))).2
  have hC : ((dstarPrimePairProgression p 30).card : ℝ) ≤ (dstarPrimePairColumn p).card +
      (dstarPrimePairProgression p 210).card + (dstarPrimePairProgression p 330).card +
      (dstarPrimePairProgression p 390).card + 1 := by exact_mod_cast dstar_prime_pair_column_count p
  have hphi : (30 : ℕ).totient = 8 ∧ (210 : ℕ).totient = 48 ∧ (330 : ℕ).totient = 80 ∧
      (390 : ℕ).totient = 96 := by decide +kernel
  obtain ⟨h30,h210,h330,h390⟩ := hphi
  rw [h30] at h₀
  rw [h210] at h₁
  rw [h330] at h₂
  rw [h390] at h₃
  unfold dstarPrimePairColumnLower
  linarith only [hC,hcenter,h₀,h₁,h₂,h₃]

private lemma dstar_prime_pair_sum_le_sifted (z : ℕ) (F N : Finset ℕ) (C : ℕ → Finset ℕ)
    (hpairs : ∀ p ∈ F, ∀ r ∈ C p, p+r ∈ N ∧ p.Prime ∧ r.Prime ∧ z ≤ r ∧ p ≠ r) :
    (∑ p ∈ F, (C p).card) ≤ ∑ n ∈ N, (dstarSifted n z).card := by
  let f := fun j : Σ _ : ℕ, ℕ => (⟨j.1+j.2,j.1⟩ : Σ _ : ℕ, ℕ)
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · rintro ⟨p,r⟩ h
    change (⟨p,r⟩ : Σ _ : ℕ, ℕ) ∈ F.sigma C at h
    obtain ⟨hp,hr⟩ := Finset.mem_sigma.mp h
    obtain ⟨hN, hpp, hprime, hzr, hne⟩ := hpairs p hp r hr
    have hnp : ¬ p ∣ p+r := by
      intro hd
      have hdr : p ∣ r := Nat.add_sub_cancel_left p r ▸ Nat.dvd_sub hd (dvd_refl p)
      exact hne ((Nat.prime_dvd_prime_iff_eq hpp hprime).mp hdr)
    change f ⟨p,r⟩ ∈ N.sigma (fun n => dstarSifted n z)
    refine Finset.mem_sigma.mpr ⟨hN, ?_⟩
    change p ∈ dstarSifted (p+r) z
    rw [dstar_sifted_eq_filter_minFac]
    have hple : p ≤ p+r-2 := by have := hprime.two_le; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hple,hpp⟩, hnp⟩, ?_⟩
    rwa [Nat.add_sub_cancel_left, hprime.minFac_eq]
  · rintro ⟨p,r⟩ _ ⟨p',r'⟩ _ he
    have hp : p = p' := congrArg (fun j : Σ _ : ℕ, ℕ => j.2) he
    have hn : p+r = p'+r' := congrArg Sigma.fst he
    have hr : r = r' := Nat.add_left_cancel (by simpa only [hp] using hn)
    exact Sigma.ext hp (heq_of_eq hr)

private lemma dstar_prime_pair_columns_le_sifted_sum :
    (∑ p ∈ dstarAverageFirstPrimes, (dstarPrimePairColumn p).card) ≤
      ∑ n ∈ dstarPrimeAverageDomain, (dstarSifted n 3000000).card := by
  refine dstar_prime_pair_sum_le_sifted 3000000 dstarAverageFirstPrimes dstarPrimeAverageDomain
    dstarPrimePairColumn (fun p hp r hr => ?_)
  obtain ⟨hpr,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hple,hpp⟩ := Nat.mem_primesLE.mp hpr
  obtain ⟨hr,hcop,hne⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr,hprime,h30⟩ := Finset.mem_filter.mp hr
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hr
  have hmax : dstarAverageStart-p < r := (le_max_right _ _).trans_lt hlo
  have hmin : dstarAverageSecondStart < r := (le_max_left _ _).trans_lt hlo
  have hP : dstarAveragePrimeEnd ≤ dstarAverageEnd := by
    norm_num [dstarAveragePrimeEnd_def,dstarAverageEnd_def]
  have hI : p+r ∈ Finset.Ioc dstarAverageStart dstarAverageEnd :=
    Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hz : 3000000 ≤ dstarAverageSecondStart := by norm_num [dstarAverageSecondStart_def]
  exact ⟨Finset.mem_filter.mpr ⟨hI,h30,hcop⟩, hpp, hprime, hz.trans hmin.le, hne⟩

private lemma dstar_primesLE_card_le_filter_add (u k : ℕ) :
    u.primesLE.card ≤ (u.primesLE.filter (fun p => k < p)).card + k := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := u.primesLE) (fun p => k < p)
  rw [← hsplit]
  apply Nat.add_le_add_left
  calc
    _ ≤ (Finset.Icc 1 k).card := by
      refine Finset.card_le_card (fun p hp => ?_)
      obtain ⟨hp,hlo⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,Nat.le_of_not_gt hlo⟩
    _ = k := by rw [Nat.card_Icc, Nat.add_sub_cancel]

private lemma dstar_columns_lower (F N : Finset ℕ) (C S : ℕ → Finset ℕ) (P R : ℝ)
    (hP : P ≤ (F.card : ℝ)) (hR : 0 ≤ R)
    (hcol : ∀ p ∈ F, R ≤ ((C p).card : ℝ))
    (hsum : (∑ p ∈ F, (C p).card) ≤ ∑ n ∈ N, (S n).card) :
    P*R ≤ ∑ n ∈ N, ((S n).card : ℝ) := by
  calc
    _ ≤ (F.card : ℝ)*R := mul_le_mul_of_nonneg_right hP hR
    _ = ∑ _p ∈ F, R := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ F, ((C p).card : ℝ) := Finset.sum_le_sum hcol
    _ ≤ _ := by exact_mod_cast hsum

/-- A prime-pair contribution to the final sifted mass. The only distribution
inputs are the ordinary prime-count lower bound and the four BMOR progressions. -/
lemma dstar_prime_pair_average_lower
    (hπ : (dstarAveragePrimeEnd : ℝ)/45 ≤ (dstarAveragePrimeEnd.primesLE.card : ℝ))
    (hAP : dstarPrimePairAPInput) :
    ((dstarAveragePrimeEnd : ℝ)/45-37)*dstarPrimePairColumnLower ≤
      ∑ n ∈ dstarPrimeAverageDomain, ((dstarSifted n 3000000).card : ℝ) := by
  have hcard : dstarAveragePrimeEnd.primesLE.card ≤ dstarAverageFirstPrimes.card + 37 :=
    dstar_primesLE_card_le_filter_add dstarAveragePrimeEnd 37
  have hcardR : (dstarAveragePrimeEnd.primesLE.card : ℝ) ≤ (dstarAverageFirstPrimes.card : ℝ)+37 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le.mpr hcard :
      (dstarAveragePrimeEnd.primesLE.card : ℝ) ≤ ((dstarAverageFirstPrimes.card + 37 : ℕ) : ℝ))
  have hpos : 0 ≤ dstarPrimePairColumnLower := by
    norm_num [dstarPrimePairColumnLower,dstarAverageEnd_def,dstarAveragePrimeEnd_def,
      dstarAverageSecondStart_def,dstarPrimePairAPError]
  have hmass : (dstarAveragePrimeEnd : ℝ)/45-37 ≤ (dstarAverageFirstPrimes.card : ℝ) :=
    sub_le_iff_le_add.mpr (hπ.trans hcardR)
  exact dstar_columns_lower dstarAverageFirstPrimes dstarPrimeAverageDomain
    dstarPrimePairColumn (fun n => dstarSifted n 3000000)
    ((dstarAveragePrimeEnd : ℝ)/45-37) dstarPrimePairColumnLower hmass hpos
    (fun p hp => dstar_prime_pair_column_ge p hp hAP) dstar_prime_pair_columns_le_sifted_sum

noncomputable def dstarPrimeAverageScale : ℝ :=
  (513/(500*42) : ℝ)*((720/30030)*((dstarAverageEnd : ℝ)^2-(dstarAverageStart : ℝ)^2)/2 +
    2*(dstarAverageEnd : ℝ)*30030)

/-- The strict loss bound on the declared family, using the upper lattice
counts for the base and the cutoff at 41 and the explicit prime-pair input. -/
lemma dstar_true_prime_loss_average_lt
    (hπ : (dstarAveragePrimeEnd : ℝ)/45 ≤ (dstarAveragePrimeEnd.primesLE.card : ℝ))
    (hAP : dstarPrimePairAPInput)
    (hbase : (∑ n ∈ dstarPrimeAverageDomain, ((dstarSieveBase n).card : ℝ)) ≤ dstarPrimeAverageScale)
    (h41 : (∑ n ∈ dstarPrimeAverageDomain, ((dstarSifted n 41).card : ℝ)) ≤
      (534/1000 : ℝ)*(∑ n ∈ dstarPrimeAverageDomain, ((dstarSieveBase n).card : ℝ))) :
    (∑ n ∈ dstarPrimeAverageDomain, dstarPrimeLoss n 41 3000000) <
      (1/2 : ℝ)*(∑ n ∈ dstarPrimeAverageDomain, ((dstarSieveBase n).card : ℝ)) ∧
    (∑ n ∈ dstarPrimeAverageDomain, dstarPrimeLoss n 41 3000000) < (517/1000 : ℝ)*dstarPrimeAverageScale := by
  have hpairs := dstar_prime_pair_average_lower hπ hAP
  have hnum : (34/1000 : ℝ)*dstarPrimeAverageScale < ((dstarAveragePrimeEnd : ℝ)/45-37)*dstarPrimePairColumnLower := by
    norm_num [dstarPrimeAverageScale,dstarPrimePairColumnLower,dstarPrimePairAPError,
      dstarAverageStart_def,dstarAverageEnd_def,dstarAveragePrimeEnd_def,dstarAverageSecondStart_def]
  have h := dstar_large_loss_average_lt dstarPrimeAverageDomain dstarPrimeAverageScale 3000000
    (by decide) hbase h41 (hnum.trans_le hpairs)
  have hT : 0 ≤ dstarPrimeAverageScale := by
    norm_num [dstarPrimeAverageScale,dstarAverageStart_def,dstarAverageEnd_def]
  exact ⟨h, h.trans_le ((mul_le_mul_of_nonneg_left hbase (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hT))⟩

private lemma dstar_nonempty_card_of_sum (N : Finset ℕ) (S : ℕ → Finset ℕ) (K : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hsum : (K : ℝ)*M < ∑ n ∈ N, ((S n).card : ℝ))
    (hcap : ∀ n ∈ N, ((S n).card : ℝ) ≤ M) :
    K < (N.filter (fun n => (S n).Nonempty)).card := by
  let G := N.filter (fun n => (S n).Nonempty)
  have he : (∑ n ∈ G, ((S n).card : ℝ)) = ∑ n ∈ N, ((S n).card : ℝ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hnot => ?_)
    have hne : ¬(S n).Nonempty := fun h => hnot (Finset.mem_filter.mpr ⟨hn,h⟩)
    simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
  have hu : (∑ n ∈ G, ((S n).card : ℝ)) ≤ (G.card : ℝ)*M := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun n hn => hcap n (Finset.filter_subset _ _ hn))
  rw [← he] at hsum
  exact_mod_cast (lt_of_mul_lt_mul_right (hsum.trans_le hu) hM)

/-- Many distinct inputs have a survivor, from the same four-progression
estimate. No positivity hypothesis for individual losses is needed. -/
lemma dstar_prime_average_survivor_card_gt
    (hπlo : (dstarAveragePrimeEnd : ℝ)/45 ≤ (dstarAveragePrimeEnd.primesLE.card : ℝ))
    (hπhi : (dstarAverageEnd.primesLE.card : ℝ) ≤ (513/(500*42) : ℝ)*dstarAverageEnd)
    (hAP : dstarPrimePairAPInput) :
    10000000000000000 < (dstarPrimeAverageDomain.filter (fun n => (dstarSifted n 3000000).Nonempty)).card := by
  let M : ℝ := (513/(500*42) : ℝ)*dstarAverageEnd
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hnum : ((10000000000000000 : ℕ) : ℝ)*M <
      ((dstarAveragePrimeEnd : ℝ)/45-37)*dstarPrimePairColumnLower := by
    norm_num [M,dstarPrimePairColumnLower,dstarPrimePairAPError,dstarAverageEnd_def,
      dstarAveragePrimeEnd_def,dstarAverageSecondStart_def]
  refine dstar_nonempty_card_of_sum dstarPrimeAverageDomain (fun n => dstarSifted n 3000000)
    10000000000000000 M hM (hnum.trans_le (dstar_prime_pair_average_lower hπlo hAP)) (fun n hn => ?_)
  have hnB : n ≤ dstarAverageEnd := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
  have hsub : dstarSifted n 3000000 ⊆ dstarAverageEnd.primesLE := by
    intro p hp
    rw [dstar_sifted_eq_filter_minFac] at hp
    obtain ⟨hple,hpp⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact Nat.mem_primesLE.mpr ⟨hple.trans ((Nat.sub_le _ _).trans hnB),hpp⟩
  have hcard : ((dstarSifted n 3000000).card : ℝ) ≤ (dstarAverageEnd.primesLE.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact hcard.trans hπhi


/-- The exact large-loss margin at the same cutoff as the desired sieve set. -/
lemma dstar_sifted_nonempty_of_prime_loss (n z : ℕ) (hz : 41 ≤ z)
    (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n-2))
    (hmargin : dstarPrimeLoss n 41 z < dstarRemainingLargeBudget n h30) :
    (dstarSifted n z).Nonempty := by
  have hL := dstar_sifted16_card_ge_density n hn hhi h30 (dstar_bmor16_of_small hAP)
  have hs := dstar_loss_small_le_active n hn hhi h30 hAP
  have h₁ : (dstarSifted n 16).card = (dstarSifted n 40).card + dstarLossSmall n :=
    dstar_buchstab_card n 16 40 (by decide)
  have h₂ : (dstarSifted n 40).card = (dstarSifted n z).card + dstarLossIn n 41 z := by
    have h : (dstarSifted n 40).card = (dstarSifted n z).card + dstarLossIn n 40 z :=
      dstar_buchstab_card n 40 z ((by decide : 40 ≤ 41).trans hz)
    rwa [dstarLossIn, dstar_loss_primes_40_eq_41] at h
  have hsplit : ((dstarSifted n 16).card : ℝ) =
      ((dstarSifted n z).card : ℝ) + (dstarLossSmall n : ℝ) + dstarPrimeLoss n 41 z := by
    rw [← dstar_loss_in_eq_exact_prime_loss _ _ _ le_rfl, ← Nat.cast_add, ← Nat.cast_add]
    exact_mod_cast (show (dstarSifted n 16).card = _ by omega)
  unfold dstarRemainingLargeBudget at hmargin
  have hpos : (0 : ℝ) < (dstarSifted n z).card := by linarith only [hL, hs, hsplit, hmargin]
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

lemma dstar_sifted_nonempty_of_mangoldt_loss (n z : ℕ) (hz : 41 ≤ z)
    (hn : 0 < n) (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n-2))
    (hmargin : dstarMangoldtLoss n 41 z < dstarRemainingLargeBudget n h30) :
    (dstarSifted n z).Nonempty := by
  apply dstar_sifted_nonempty_of_prime_loss n z hz hn hhi h30 hAP
  rw [← dstar_loss_in_eq_exact_prime_loss _ _ _ le_rfl]
  exact (dstar_mangoldt_loss_error _ _ _ le_rfl hhi).1.trans_lt hmargin

private lemma dstar_even_cutoff_ge_41 (n : ℕ) (hn : 4000000000000000000 < n) :
    41 ≤ dstarEvenCutoff n := by
  by_contra! ht
  have hgeom := (dstar_even_cutoff_spec n).2.2
  have hle : dstarEvenCutoff n ≤ 40 := by omega
  have H : n ≤ 40*(40+1)^2 := hgeom.trans (Nat.mul_le_mul hle (Nat.pow_le_pow_left (Nat.succ_le_succ hle) 2))
  omega

lemma dstar_adaptive_nonempty_of_mangoldt_loss (n : ℕ) (hn : 4000000000000000000 < n)
    (hhi : n < 2^65) (h30 : 30 ∣ n) (hAP : dstarBMORInputSmall (n-2))
    (hmargin : dstarMangoldtLoss n 41 (dstarEvenCutoff n) < dstarRemainingLargeBudget n h30) :
    (dstarSifted n (dstarEvenCutoff n)).Nonempty := by
  exact dstar_sifted_nonempty_of_mangoldt_loss n _ (dstar_even_cutoff_ge_41 n hn)
    ((by decide : 0 < 4000000000000000000).trans hn) hhi h30 hAP hmargin

/-- The exact pointwise criterion before estimating the starting population. -/
lemma dstar_sifted_nonempty_iff_prime_loss_lt (n z : ℕ) (hz : 41 ≤ z) :
    (dstarSifted n z).Nonempty ↔ dstarPrimeLoss n 41 z < ((dstarSifted n 41).card : ℝ) := by
  rw [← dstar_loss_in_eq_exact_prime_loss n 41 z le_rfl, ← Finset.card_pos]
  have h : (dstarSifted n 41).card = (dstarSifted n z).card + dstarLossIn n 41 z :=
    dstar_buchstab_card n 41 z hz
  rw [h, Nat.cast_add, lt_add_iff_pos_left]
  exact_mod_cast (Iff.rfl : 0 < (dstarSifted n z).card ↔ 0 < (dstarSifted n z).card)

lemma dstar_prime_average_adaptive_survivor_card_gt
    (hπlo : (dstarAveragePrimeEnd : ℝ)/45 ≤ (dstarAveragePrimeEnd.primesLE.card : ℝ))
    (hπhi : (dstarAverageEnd.primesLE.card : ℝ) ≤ (513/(500*42) : ℝ)*dstarAverageEnd)
    (hAP : dstarPrimePairAPInput) :
    10000000000000000 < (dstarPrimeAverageDomain.filter
      (fun n => (dstarSifted n (dstarEvenCutoff n)).Nonempty)).card := by
  refine (dstar_prime_average_survivor_card_gt hπlo hπhi hAP).trans_le (Finset.card_le_card ?_)
  intro n hn
  obtain ⟨hN, hS⟩ := Finset.mem_filter.mp hn
  have hnB := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).2
  have hup : n < 27000000000000000000 := hnB.trans_lt (by norm_num [dstarAverageEnd_def])
  have hsub := dstar_sifted_antitone n (dstar_even_cutoff_le_3000000 n hup)
  exact Finset.mem_filter.mpr ⟨hN, hS.mono hsub⟩

/-- The same average loss bound holds when each input uses its own cutoff. -/
lemma dstar_true_adaptive_prime_loss_average_lt
    (hπ : (dstarAveragePrimeEnd : ℝ)/45 ≤ (dstarAveragePrimeEnd.primesLE.card : ℝ))
    (hAP : dstarPrimePairAPInput)
    (hbase : (∑ n ∈ dstarPrimeAverageDomain, ((dstarSieveBase n).card : ℝ)) ≤ dstarPrimeAverageScale)
    (h41 : (∑ n ∈ dstarPrimeAverageDomain, ((dstarSifted n 41).card : ℝ)) ≤
      (534/1000 : ℝ)*(∑ n ∈ dstarPrimeAverageDomain, ((dstarSieveBase n).card : ℝ))) :
    (∑ n ∈ dstarPrimeAverageDomain, dstarPrimeLoss n 41 (dstarEvenCutoff n)) <
      (1/2 : ℝ)*(∑ n ∈ dstarPrimeAverageDomain, ((dstarSieveBase n).card : ℝ)) ∧
    (∑ n ∈ dstarPrimeAverageDomain, dstarPrimeLoss n 41 (dstarEvenCutoff n)) <
      (517/1000 : ℝ)*dstarPrimeAverageScale := by
  have hle : (∑ n ∈ dstarPrimeAverageDomain, dstarPrimeLoss n 41 (dstarEvenCutoff n)) ≤
      ∑ n ∈ dstarPrimeAverageDomain, dstarPrimeLoss n 41 3000000 := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hlo : 4000000000000000000 < n := (by norm_num [dstarAverageStart_def] :
      4000000000000000000 ≤ dstarAverageStart).trans_lt ha
    have hhi : n < 27000000000000000000 := hb.trans_lt (by norm_num [dstarAverageEnd_def])
    have hz := dstar_even_cutoff_ge_41 n hlo
    rw [dstar_prime_loss_add n 41 (dstarEvenCutoff n) 3000000 le_rfl hz
      (dstar_even_cutoff_le_3000000 n hhi)]
    apply le_add_of_nonneg_right
    rw [← dstar_loss_in_eq_exact_prime_loss _ _ _ hz]
    positivity
  obtain ⟨hX,hT⟩ := dstar_true_prime_loss_average_lt hπ hAP hbase h41
  exact ⟨hle.trans_lt hX, hle.trans_lt hT⟩

-- END Dstar exact prime loss

theorem finite_weighted_sieve_two_factor_dstar :
  ∀ n : ℕ, 4000000000000000000 < n → 30 ∣ n → (n:ℝ) < Real.exp (Real.exp (19/5)) →
  ∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y^3 ∧ n ≤ z * y^2 ∧
  0 < ∑ p ∈ Finset.filter (fun p => 2 ≤ n - p) (A n z), W z y (n - p) := by
  intro n hn h30 hX
  by_cases hfirst : n ≤ 4000000000000032768
  · exact finite_weighted_sieve_boundary_through_32768 n hn h30 hfirst
  have hupper : n < 27000000000000000000 := by exact_mod_cast hX.trans dstar_exp_upper_bound
  by_cases hprimorial : 614889782588491410 ∣ n
  · exact finite_weighted_sieve_of_primorial47_dvd n hn hupper hprimorial
  have hS : (dstarSifted n (dstarEvenCutoff n)).Nonempty := by
    sorry
  exact finite_weighted_sieve_of_adaptive_cutoff_nonempty n hS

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

/-- Restrict the shifted sequence to multiples of q and retain the cutoff-sixteen sieve. -/
private noncomputable def dstarSmallBucketSieve (n q : ℕ) (h30 : 30 ∣ n) : BoundingSieve :=
  let s := dstarBoundingSieve n 16 h30
  { s with
    support := s.support.filter (fun m => q ∣ m)
    totalMass := s.totalMass / (q.totient : ℝ) }

private lemma dstar_small_bucket_siftedSum (n q : ℕ) (h30 : 30 ∣ n) :
    (dstarSmallBucketSieve n q h30).siftedSum =
      (((dstarSifted n 16).filter (fun p => q ∣ n - p)).card : ℝ) := by
  rw [dstar_sifted_eq_filter_coprime]
  change (∑ m ∈ ((dstarSieveBase n).image (fun p => n - p)).filter (fun m => q ∣ m),
    if (dstarSieveProduct n 16).Coprime m then (1 : ℝ) else 0) = _
  rw [Finset.sum_filter]
  simp_rw [← ite_and]
  rw [Finset.sum_image (dstar_sub_injOn n), Finset.sum_boole]
  simp only [Finset.filter_filter, and_comm]

private lemma dstar_small_bucket_rem (n q d : ℕ) (h30 : 30 ∣ n)
    (hcop : q.Coprime d) :
    (dstarSmallBucketSieve n q h30).rem d =
      (dstarBoundingSieve n 16 h30).rem (q*d) := by
  let s := dstarBoundingSieve n 16 h30
  have hmult : (dstarSmallBucketSieve n q h30).multSum d = s.multSum (q*d) := by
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
  unfold BoundingSieve.rem
  rw [hmult]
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
    (dstarSmallBucketSieve n q h30).errSum dstarSmallUpperWeight ≤
      (37/2400 : ℝ) * dstarLogScale (n - 2) + 512 := by
  let s := dstarSmallBucketSieve n q h30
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
          change |(dstarSmallBucketSieve n q h30).rem d| = _
          rw [dstar_small_bucket_rem n q d h30 hcop]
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
  · let s := dstarSmallBucketSieve n q h30
    have hcard : (dstarBuchstabCount n q : ℝ) ≤ s.siftedSum := by
      change (dstarBuchstabCount n q : ℝ) ≤ (dstarSmallBucketSieve n q h30).siftedSum
      rw [dstar_small_bucket_siftedSum]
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
      (dstarSmallBucketSieve n q h30).errSum dstarSmallUpperWeight ≤ _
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

private lemma dstar_switched_exception_count_le (n a b : ℕ) (h30 : 30 ∣ n) :
    (∑ m ∈ dstarSwitchCofactors n a,
      ((dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m).filter (fun q => n - q*m ≤ 13)).card) ≤ 3 := by
  let M := dstarSwitchCofactors n a
  let B := fun m => (dstarSwitchedBucketOn (dstarLossPrimesIn a b) n m).filter
    (fun q => n - q*m ≤ 13)
  let f := fun s : Σ _ : ℕ, ℕ => n - s.2*s.1
  let P : Finset ℕ := {7, 11, 13}
  have hdata (s : Σ _ : ℕ, ℕ) (hs : s ∈ M.sigma B) :
      (f s).Prime ∧ ¬f s ∣ n ∧ f s ≤ 13 ∧ s.2 = (n - f s).minFac ∧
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
    have htab : ∀ p ∈ (Finset.range 14).filter Nat.Prime, p ∣ 30 ∨ p ∈ P := by decide
    exact (htab (f s) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hple), hp⟩)).resolve_left
      (fun hd => hpn (hd.trans h30))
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
    _ = 3 := by decide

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
  have hP : ((Finset.Ico z (z + 1)).filter Nat.Prime) = ∅ := by
    rw [Nat.Ico_succ_singleton]
    simp [hzcomp]
  have hw (s : ℕ) : W z (z + 1) s = 2 := by
    change (2 : ℤ) - ((((Finset.Ico z (z + 1)).filter Nat.Prime).filter
      (fun r => r ∣ s)).card : ℤ) - ((((Finset.Ico z (z + 1)).filter Nat.Prime).filter
      (fun r => r ^ 2 ∣ s)).card : ℤ) = 2
    rw [hP]
    simp
  have hpos : 0 < ∑ r ∈ S, W z (z + 1) (n - r) := by
    have hcard : (0 : ℤ) < (S.card : ℤ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨p, hpS⟩
    simpa only [hw, Finset.sum_const, nsmul_eq_mul] using
      (mul_pos hcard (by norm_num : (0 : ℤ) < 2))
  have hcube : n ≤ (z + 1) ^ 3 := by
    calc
      n ≤ z * (z + 1) ^ 2 := hbound
      _ ≤ (z + 1) * (z + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = (z + 1) ^ 3 := by ring
  exact ⟨z, z + 1, hz, by omega, hcube, hbound, hpos⟩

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

private theorem dstar_goal_of_fixed_cutoff_nonempty (n : ℕ) (hn : 0 < n)
    (hX : (n : ℝ) < Real.exp (Real.exp (19 / 5)))
    (hS : ((A n 3000000).filter (fun p => 2 ≤ n - p)).Nonempty) :
    ∃ z : ℕ, 2 < z ∧
      let y := minSieveUpperCutoff n z
      let S := (A n z).filter (fun p => 2 ≤ n - p)
      let Q := ((Finset.Ico z y).filter Nat.Prime).filter (fun q => ¬ q ∣ n)
      ∃ T : ℕ, 2 ≤ T ∧ T ≤ y ∧
        (∑ q ∈ Q, ((S.filter (fun p => q ∣ n - p)).card : ℤ)) +
          (∑ q ∈ Q.filter (fun q => q < T), ((S.filter (fun p => q ^ 2 ∣ n - p)).card : ℤ)) +
          dstarSquareTailBudget n y T (Q.filter (fun q => T ≤ q)) <
        2 * (S.card : ℤ) := by
  have hnUpper : n < 27000000000000000000 := by
    exact_mod_cast hX.trans dstar_exp_upper_bound
  let y := minSieveUpperCutoff n 3000000
  have hy : y = 3000001 := by
    apply le_antisymm
    · exact minSieveUpperCutoff_le n 3000000 3000001 hn (by decide) (by decide)
        (hnUpper.le.trans (by decide))
    · unfold y minSieveUpperCutoff
      exact le_max_left _ _
  let S := (A n 3000000).filter (fun p => 2 ≤ n - p)
  let Q := ((Finset.Ico 3000000 y).filter Nat.Prime).filter (fun q => ¬ q ∣ n)
  have hP : (Finset.Ico 3000000 y).filter Nat.Prime = ∅ := by
    rw [hy, show (3000001 : ℕ) = 3000000 + 1 by decide, Nat.Ico_succ_singleton]
    have hcomp : ¬ Nat.Prime 3000000 := by
      intro hp
      have h2 : (2 : ℕ) ∣ 3000000 := ⟨1500000, by decide⟩
      rcases (Nat.dvd_prime hp).mp h2 with h | h <;> norm_num at h
    simp [hcomp]
  have hQ : Q = ∅ := by
    unfold Q
    rw [hP]
    simp
  have hSpos : (0 : ℤ) < (S.card : ℤ) := by
    exact_mod_cast (Finset.card_pos.mpr hS)
  have hy2 : 2 ≤ y := by rw [hy]; decide
  refine ⟨3000000, by decide, y, hy2, le_rfl, ?_⟩
  change (∑ q ∈ Q, ((S.filter (fun p => q ∣ n - p)).card : ℤ)) +
    (∑ q ∈ Q.filter (fun q => q < y), ((S.filter (fun p => q ^ 2 ∣ n - p)).card : ℤ)) +
    dstarSquareTailBudget n y y (Q.filter (fun q => y ≤ q)) <
      2 * (S.card : ℤ)
  simpa [hQ, dstarSquareTailBudget] using (mul_pos (by decide : (0 : ℤ) < 2) hSpos)

theorem finite_weighted_sieve_two_factor_dstar :
  ∀ n : ℕ, 4000000000000000000 < n → 30 ∣ n → (n:ℝ) < Real.exp (Real.exp (19/5)) →
  ∃ z y : ℕ, 2 < z ∧ z < y ∧ n ≤ y^3 ∧ n ≤ z * y^2 ∧
  0 < ∑ p ∈ Finset.filter (fun p => 2 ≤ n - p) (A n z), W z y (n - p) := by
  intro n hn h30 hX
  by_cases hfirst : n ≤ 4000000000000032768
  · exact finite_weighted_sieve_boundary_through_32768 n hn h30 hfirst
  have hnext : 4000000000000032780 ≤ n := by
    have hmod : n % 30 = 0 := Nat.mod_eq_zero_of_dvd h30
    omega
  have hn_pos : 0 < n := (by decide : 0 < (4000000000000000000 : ℕ)).trans hn
  have hS : ((A n 3000000).filter (fun p => 2 ≤ n - p)).Nonempty := by
    sorry
  obtain ⟨z, hz, hbudget⟩ := dstar_goal_of_fixed_cutoff_nonempty n hn_pos hX hS
  have hz_pos : 0 < z := (by decide : 0 < (2 : ℕ)).trans hz
  have hzy := (minSieveUpperCutoff_spec n z hn_pos hz_pos).1
  apply (finite_weighted_sieve_two_factor_iff_count_margin n hn_pos).2
  exact ⟨z, hz, (finite_weighted_sieve_count_margin_iff_wheel_budget n z
    (minSieveUpperCutoff n z) h30 (le_of_lt (hz.trans hzy))).2 hbudget⟩

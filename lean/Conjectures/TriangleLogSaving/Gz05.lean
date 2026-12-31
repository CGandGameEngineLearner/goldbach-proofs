import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

namespace SiftGZ
noncomputable section

def good (y d : ℕ) := y.primesLE.filter fun p => 3 < p ∧ ¬ p ∣ d

def rho (r p : ℕ) : ℝ := (if p ≤ r then (3:ℝ) else 2) / (p:ℝ)

def mass (y r d : ℕ) : ℝ := ∏ p ∈ good y d, (1 + rho r p / (1 - rho r p))

/- The polynomial and CRT counting adapt the finite Selberg construction from
   Conjectures.Goldbach.BinaryShiftShortMixedEnergy. A single integer coefficient
   activates the third linear factor only at the smaller sieving primes. -/

def poly {R : Type} [CommRing R] (a b : ℤ) (k : ℕ) (x : R) : R :=
  x * (x - a) * (k * (x - b) + (1 - (k : R)))

def value (a b : ℤ) (k x : ℕ) : ℕ := (poly a b k (x : ℤ)).natAbs

lemma value_dvd (a b : ℤ) (k j x : ℕ) :
    j ∣ value a b k x ↔ poly a b k (x : ZMod j) = 0 := by
  unfold value
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [poly]

def count (a b : ℤ) (k j : ℕ) :=
  Nat.card {x : ZMod j // poly a b k x = 0}

lemma count_mul (a b : ℤ) (k m n : ℕ) (h : m.Coprime n) :
    count a b k (m*n) = count a b k m * count a b k n := by
  unfold count
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e := ZMod.chineseRemainder h
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change poly a b k x = 0 ↔ poly a b k (e x).1 = 0 ∧ poly a b k (e x).2 = 0
  have hx := e.injective.eq_iff (a := poly a b k x) (b := 0)
  simpa only [poly, map_mul, map_add, map_sub, map_natCast, map_intCast, map_one,
    map_zero, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, Prod.fst_intCast,
    Prod.snd_intCast, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] using hx.symm

lemma count_one (a b : ℤ) (k : ℕ) : count a b k 1 = 1 := by
  let e : {x : ZMod 1 // poly a b k x = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  unfold count
  rw [Nat.card_congr e, Nat.card_zmod]

def density (a b : ℤ) (k : ℕ) : ArithmeticFunction ℝ where
  toFun j := (count a b k j : ℝ) / (j : ℝ)
  map_zero' := by simp

lemma density_eq (a b : ℤ) (k j : ℕ) :
    density a b k j = (count a b k j : ℝ) / (j : ℝ) := rfl

lemma density_mult (a b : ℤ) (k : ℕ) :
    (density a b k).IsMultiplicative := by
  constructor
  · simp only [density_eq, count_one, Nat.cast_one, div_one]
  · intro m n hmn
    simp only [density_eq, count_mul a b k m n hmn, Nat.cast_mul, mul_div_mul_comm]

def discr (a b : ℤ) : ℕ := a.natAbs * b.natAbs * (a-b).natAbs

lemma distinct {a b : ℤ} {p : ℕ} (h : ¬p ∣ discr a b) :
    (a : ZMod p) ≠ 0 ∧ (b : ZMod p) ≠ 0 ∧ (a : ZMod p) ≠ (b : ZMod p) := by
  have aux (c : ℤ) (hc : c.natAbs ∣ discr a b) : (c : ZMod p) ≠ 0 := by
    intro eq
    have hpc : p ∣ c.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact eq
    exact h (hpc.trans hc)
  refine ⟨aux a (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
          aux b (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), ?_⟩
  rw [← sub_ne_zero, ← Int.cast_sub]
  exact aux _ (dvd_mul_left _ _)

lemma roots_local {a b : ℤ} {k p r : ℕ} (hp : p.Prime)
    (hk : (k : ZMod p) = if p ≤ r then 1 else 0) (x : ZMod p) :
    poly a b k x = 0 ↔ x = 0 ∨ x = (a : ZMod p) ∨ (p ≤ r ∧ x = (b : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  unfold poly
  rw [hk]
  by_cases h : p ≤ r
  · simp [h, mul_eq_zero, sub_eq_zero, or_assoc]
  · simp [h, mul_eq_zero, sub_eq_zero]

lemma density_prime {a b : ℤ} {k p r : ℕ} (hp : p.Prime) (hd : ¬p ∣ discr a b)
    (hk : (k : ZMod p) = if p ≤ r then 1 else 0) :
    density a b k p = rho r p := by
  obtain ⟨h₁, h₂, h₃⟩ := distinct hd
  let : Fact p.Prime := ⟨hp⟩
  rw [density_eq, count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : p ≤ r
  · have e : (univ.filter fun x : ZMod p => poly a b k x = 0) = {0, (a : ZMod p), (b : ZMod p)} := by
      ext x
      simp [roots_local hp hk, h]
    rw [e]
    simp [rho, h, h₁.symm, h₂.symm, h₃]
  · have e : (univ.filter fun x : ZMod p => poly a b k x = 0) = {0, (a : ZMod p)} := by
      ext x
      simp [roots_local hp hk, h]
    rw [e]
    simp [rho, h, h₁.symm]

lemma goodPrime {p y d : ℕ} (h : p ∈ good y d) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp h).1).2

lemma goodSquarefree (y d : ℕ) : Squarefree (∏ p ∈ good y d, p) := by
  apply (squarefree_primorial y).squarefree_of_dvd
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

lemma goodMem {p y d : ℕ} (hp : p.Prime) (hd : p ∣ ∏ q ∈ good y d, q) :
    p ∈ good y d := by
  have eq := Nat.primeFactors_prod (s := good y d) (fun q hq => goodPrime hq)
  rw [← eq]
  exact Nat.mem_primeFactors.mpr ⟨hp, hd, (goodSquarefree y d).ne_zero⟩

lemma chooseK (y r d : ℕ) : ∃ k : ℕ, ∀ p ∈ good y d,
    (k : ZMod p) = if p ≤ r then 1 else 0 := by
  let a := fun p : ℕ => if p ≤ r then (1:ℕ) else 0
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset a id (good y d)
    (fun p hp => (goodPrime hp).ne_zero)
    (fun _ hp _ hq h => (Nat.coprime_primes (goodPrime hp) (goodPrime hq)).mpr h)
  refine ⟨k, fun p hp => ?_⟩
  have eq : (k : ZMod p) = (a p : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk p hp)
  simp only [eq, a, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

lemma local_discrepancy (a b : ℤ) (k n j : ℕ) [NeZero j] :
    |(((Ico 0 n).filter fun x => j ∣ value a b k x).card : ℝ) -
      density a b k j * ((Ico 0 n).card : ℝ)| ≤ (j : ℝ) := by
  let F := fun x : ZMod j => poly a b k x = 0
  have e : ((Ico 0 n).filter fun x => j ∣ value a b k x) =
      ((Ico 0 n).filter fun x : ℕ => F (x : ZMod j)) :=
    filter_congr fun x _ => value_dvd _ _ _ _ _
  have c : count a b k j = (univ.filter F).card := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have B : (univ.filter F).card ≤ j := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  rw [e, density_eq, c, Nat.card_Ico, Nat.sub_zero]
  refine le_trans ?_ (Nat.cast_le.mpr B)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy j F 0 n

def avoids (a b : ℤ) (y r x : ℕ) : Prop :=
  ∀ p ∈ good y (discr a b), ¬p ∣ x ∧ ¬(p:ℤ) ∣ (x:ℤ)-a ∧
    (p ≤ r → ¬(p:ℤ) ∣ (x:ℤ)-b)

lemma include_avoids {a b : ℤ} {y r x k : ℕ}
    (hk : ∀ p ∈ good y (discr a b), (k : ZMod p) = if p ≤ r then 1 else 0)
    (hx : avoids a b y r x) :
    (∏ p ∈ good y (discr a b), p).Coprime (value a b k x) := by
  apply Nat.Coprime.prod_left
  intro p hp
  have h := goodPrime hp
  rw [h.coprime_iff_not_dvd, value_dvd, roots_local h (hk p hp)]
  obtain ⟨hn, ha, hb⟩ := hx p hp
  rintro (hz | he | ⟨hle,he⟩)
  · exact hn ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · apply ha
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    exact he
  · apply hb hle
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    exact he

lemma buildSieve (a b : ℤ) (n y r : ℕ) :
    ∃ S : BoundingSieve, S.prodPrimes = ∏ p ∈ good y (discr a b), p ∧
      (∀ p ∈ good y (discr a b), S.nu p = rho r p) ∧
      (∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ)) ∧
      S.totalMass = n ∧
      ∀ T : Finset ℕ, (∀ x ∈ T, x < n ∧ avoids a b y r x) →
        (T.card : ℝ) ≤ S.siftedSum := by
  let d := discr a b
  let P := ∏ p ∈ good y d, p
  obtain ⟨k, hk⟩ := chooseK y r d
  have hP : Squarefree P := goodSquarefree y d
  have loc (p) (hp : p ∈ good y d) : density a b k p = rho r p :=
    density_prime (goodPrime hp) (mem_filter.mp hp).2.2 (hk p hp)
  have hpos (p) (h : p.Prime) (hp : p ∣ P) : 0 < density a b k p := by
    rw [loc p (goodMem h hp), rho]
    have hp' : (0:ℝ) < p := by exact_mod_cast h.pos
    split <;> positivity
  have hlt (p) (h : p.Prime) (hp : p ∣ P) : density a b k p < 1 := by
    have hm := goodMem h hp
    have h3 : (3:ℝ) < p := by exact_mod_cast (mem_filter.mp hm).2.1
    rw [loc p hm, rho, div_lt_one (by linarith : (0:ℝ) < p)]
    split <;> linarith
  refine ⟨PrimePairSieve.imageSieve (Ico 0 n) (value a b k) P hP (density a b k)
    (density_mult a b k) hpos hlt, rfl, loc, ?_, ?_, ?_⟩
  · intro j hj
    let : NeZero j := ⟨ne_zero_of_dvd_ne_zero hP.ne_zero hj⟩
    rw [PrimePairSieve.imageSieve_rem]
    exact local_discrepancy _ _ _ _ _
  · change (((Ico 0 n).card : ℝ)) = n
    rw [Nat.card_Ico, Nat.sub_zero]
  · intro T hT
    rw [PrimePairSieve.imageSieve_siftedSum, Nat.cast_le]
    refine card_le_card (fun x hx => mem_filter.mpr ?_)
    obtain ⟨hxn, hav⟩ := hT x hx
    exact ⟨mem_Ico.mpr ⟨Nat.zero_le _, hxn⟩, include_avoids hk hav⟩

/- This specializes the finite Selberg normalizer and first logarithmic
   moment argument of BinaryShiftShortMixedEnergy, CentralSelberg.retained,
   to two prime ranges and a varying set of excluded primes. -/
open SelbergOptimal in
private lemma weightedNormalizer (S : BoundingSieve) (y r d z : ℕ)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho r p) :
    normalizer S z = ∑ t ∈ (good y d).powerset,
      if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, rho r p / (1-rho r p) else 0 := by
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have prime (p : ℕ) (m : p ∈ good y d) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp m).1
  have fac (t : Finset ℕ) (m : t ∈ (good y d).powerset) : (idx t).primeFactors = t :=
    Nat.primeFactors_prod (fun p u => prime p ((mem_powerset.mp m) u))
  have all : S.prodPrimes.primeFactors = good y d := by
    rw [hp]
    exact Nat.primeFactors_prod prime
  have keys : S.prodPrimes.divisors = (good y d).powerset.image idx := by
    ext j
    constructor
    · intro m
      have dv := Nat.dvd_of_mem_divisors m
      have sub := Nat.primeFactors_mono dv S.prodPrimes_ne_zero
      rw [all] at sub
      exact mem_image.mpr ⟨j.primeFactors,mem_powerset.mpr sub,
        Nat.prod_primeFactors_of_squarefree (S.prodPrimes_squarefree.squarefree_of_dvd dv)⟩
    · intro m
      obtain ⟨t,mt,rfl⟩ := mem_image.mp m
      refine Nat.mem_divisors.mpr ⟨?_,S.prodPrimes_ne_zero⟩
      rw [hp]
      exact prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp mt)
  unfold normalizer
  rw [keys,sum_image (fun a ha b hb e =>
    (fac a ha).symm.trans ((congrArg Nat.primeFactors e).trans (fac b hb)))]
  refine sum_congr rfl fun t mt => ?_
  have primes : ∀ p ∈ t, Nat.Prime p := fun p u => prime p (mem_powerset.mp mt u)
  have id : S.selbergTerms (idx t) = ∏ p ∈ t, rho r p / (1-rho r p) := by
    rw [BoundingSieve.selbergTerms_apply,fac t mt]
    unfold idx
    rw [S.nu_mult.map_prod_of_prime t primes,← prod_mul_distrib]
    apply prod_congr rfl
    intro p u
    rw [hn p (mem_powerset.mp mt u),div_eq_mul_inv]
  rw [id]

private lemma wt_pos (y r d p : ℕ) (m : p ∈ good y d) :
    0 < rho r p ∧ rho r p < 1 := by
  have q : (3:ℝ) < p := by exact_mod_cast (mem_filter.mp m).2.1
  have pos : (0:ℝ) < p := by linarith
  unfold rho
  split <;> constructor
  · positivity
  · exact (div_lt_one pos).mpr q
  · positivity
  · exact (div_lt_one pos).mpr (by linarith)

private lemma wt_mass (y r d : ℕ) : 0 < mass y r d := by
  apply prod_pos
  intro p m
  obtain ⟨a,b⟩ := wt_pos y r d p m
  exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))

open SelbergOptimal in
private lemma retainHalf (S : BoundingSieve) (y r d : ℕ) (hy : 2 ≤ y)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho r p) :
    mass y r d ≤ 2 * normalizer S (y^12) := by
  let T := (good y d).powerset
  let W := fun p => rho r p / (1-rho r p)
  let V := fun t : Finset ℕ => ∏ p ∈ t, W p
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have ppos (p : ℕ) (m : p ∈ good y d) : 0 < W p := by
    obtain ⟨a,b⟩ := wt_pos y r d p m
    exact div_pos a (sub_pos.mpr b)
  have nonneg (t : Finset ℕ) (m : t ∈ T) : 0 ≤ V t :=
    prod_nonneg fun p u => (ppos p (mem_powerset.mp m u)).le
  have prime (t : Finset ℕ) (m : t ∈ T) (p : ℕ) (u : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp (mem_powerset.mp m u)).1
  have total : (∑ t ∈ T, V t) = mass y r d := (prod_one_add _).symm
  have heavy (t : Finset ℕ) (m : t ∈ T) :
      (if y^12 < idx t then V t else 0)*(12*Real.log y) ≤ V t * Real.log (idx t) := by
    have pos : 0 < idx t := prod_pos fun p u => (prime t m p u).pos
    split
    · rename_i gt
      apply mul_le_mul_of_nonneg_left _ (nonneg t m)
      have l := Real.log_le_log (show (0:ℝ) < ((y^12:ℕ):ℝ) by positivity)
        (show ((y^12:ℕ):ℝ) ≤ idx t by exact_mod_cast gt.le)
      simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using l
    · rw [zero_mul]
      exact mul_nonneg (nonneg t m) (Real.log_nonneg (by exact_mod_cast pos))
  have moment := CentralSelberg.powerset_moment (good y d) W (fun p => Real.log (p:ℝ))
    (fun p m => (ppos p m).le)
  have logIdx (t : Finset ℕ) (m : t ∈ T) :
      Real.log (idx t) = ∑ p ∈ t, Real.log (p:ℝ) := by
    unfold idx
    rw [Nat.cast_prod,Real.log_prod]
    intro p u
    exact_mod_cast (prime t m p u).ne_zero
  have bound : (∑ p ∈ good y d, W p / (1+W p) * Real.log p) ≤ 6 * Real.log y := by
    calc
      _ ≤ ∑ p ∈ good y d, 3*(Real.log p / p) := by
        apply sum_le_sum
        intro p m
        have a := (wt_pos y r d p m).2
        have b := ppos p m
        have one : (1:ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp m).1).one_le
        have ratio : W p / (1+W p) = rho r p := by
          unfold W at b ⊢
          field_simp
          ring
        rw [ratio,div_eq_mul_inv (Real.log p)]
        unfold rho
        rw [div_eq_mul_inv,mul_assoc,mul_comm (p:ℝ)⁻¹]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.log_nonneg one) (by positivity))
        split <;> norm_num
      _ ≤ ∑ p ∈ y.primesLE, 3*(Real.log p / p) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p m _
        have one : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE m).one_le
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg one) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [CentralSelberg.weighted_harmonic y (by omega)]
  have upper : (∑ t ∈ T, V t * Real.log (idx t)) ≤ mass y r d * (6*Real.log y) := by
    calc
      _ = ∑ t ∈ (good y d).powerset, (∏ p ∈ t, W p) * (∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t m => by rw [logIdx t m])
      _ = _ := moment
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (wt_mass _ _ _).le
  have tail : (∑ t ∈ T, if y^12 < idx t then V t else 0) =
      mass y r d - normalizer S (y^12) := by
    rw [← total,weightedNormalizer S y r d (y^12) hp hn,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : idx t ≤ y^12
    · rw [ite_eq_right (not_lt.mpr h),ite_eq_left h]
      exact (sub_self _).symm
    · rw [ite_eq_left (lt_of_not_ge h),ite_eq_right h]
      exact (sub_zero _).symm
  have res := (sum_le_sum heavy).trans upper
  rw [← sum_mul,tail] at res
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  apply le_of_mul_le_mul_right (a := Real.log y) _ ly
  linarith only [res]

open SelbergOptimal in
private lemma errWeight (S : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    (∑ j ∈ S.prodPrimes.divisors, |optimalWeight S z j| * (j:ℝ)) ≤ (z:ℝ)^2 := by
  let T := S.prodPrimes.divisors.filter (fun j => j ≤ z)
  have sub : T ⊆ Icc 1 z := by
    intro j m
    obtain ⟨dv,le⟩ := mem_filter.mp m
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors dv,le⟩
  calc
    _ ≤ ∑ j ∈ S.prodPrimes.divisors, if j ≤ z then (z:ℝ) else 0 := by
      refine sum_le_sum fun j m => ?_
      by_cases le : j ≤ z
      · rw [ite_eq_left le]
        have dv := Nat.dvd_of_mem_divisors m
        have bound : |optimalWeight S z j| ≤ 1 := by
          rw [optimalWeight_formula S z j dv]
          convert abs_normalized_complement_le_one S hz dv using 1
          unfold complementNormalizer
          congr 1
          ring
        exact (mul_le_of_le_one_left (Nat.cast_nonneg _) bound).trans (by exact_mod_cast le)
      · rw [ite_eq_right le,optimalWeight_eq_zero_of_lt S (lt_of_not_ge le),abs_zero,zero_mul]
    _ = ∑ _j ∈ T, (z:ℝ) := (sum_filter _ _).symm
    _ ≤ ∑ _j ∈ Icc 1 z, (z:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by simp [sq]

open SelbergOptimal in
lemma sieveBound (S : BoundingSieve) (y r d : ℕ) (hy : 2 ≤ y)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho r p)
    (hm : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ))
    (ht : 0 ≤ S.totalMass) :
    S.siftedSum ≤ 2 * S.totalMass / mass y r d + (y:ℝ)^48 := by
  let z := y^12
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have env : ∀ a ∈ S.prodPrimes.divisors, ∀ b ∈ S.prodPrimes.divisors,
      |S.rem (Nat.lcm a b)| ≤ (a:ℝ) * b := by
    intro a ha b hb
    have ab := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    refine (hm _ ab).trans ?_
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
      (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd_mul a b)
  refine (siftedSum_le S hz).trans (add_le_add ?_ ?_)
  · rw [div_le_div_iff₀ (normalizer_pos S hz) (wt_mass _ _ _)]
    calc
      _ ≤ S.totalMass * (2 * normalizer S z) :=
        mul_le_mul_of_nonneg_left (retainHalf S y r d hy hp hn) ht
      _ = _ := by ring
  · calc
      _ ≤ (∑ j ∈ S.prodPrimes.divisors, |optimalWeight S z j| * (j:ℝ))^2 :=
        SelbergError.errSum_lambdaSquared_le_sq S (optimalWeight S z)
          (fun j => (j:ℝ)) env
      _ ≤ ((z:ℝ)^2)^2 := pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
        (errWeight S z hz) _
      _ = _ := by
        unfold z
        rw [Nat.cast_pow,← pow_mul,← pow_mul]

/- The two elementary prime estimates from BinaryShiftShortMixedEnergy
   bound the sum of log p / p up to and beyond the cutoff log n. -/
section
open Filter

private theorem gzWeight (d n : ℕ) (hd : 0 < d) (hdn : d ≤ n^5)
    (hn : 1 ≤ Real.log n) :
    (∑ p ∈ d.primeFactors, Real.log (p:ℝ)/(p:ℝ)) ≤
      2*Real.log (Real.log n) + 5 := by
  let x := Real.log n
  let S := d.primeFactors
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hn
  have fy : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff xp.le).mpr (by simpa using hn)
  have small :
      (∑ p ∈ S.filter (fun p => p ≤ ⌊x⌋₊), Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log x := by
    apply le_trans _ ((CentralSelberg.weighted_harmonic _ fy).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log
        (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le xp.le)) (by norm_num)))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨pm,ps⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨ps,Nat.prime_of_mem_primeFactors pm⟩
    · intro p hp _
      have one : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
      exact div_nonneg (Real.log_nonneg one) (Nat.cast_nonneg _)
  have lg (p : ℕ) (hp : p ∈ S) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have large :
      (∑ p ∈ S.filter (fun p => ¬p ≤ ⌊x⌋₊), Real.log (p:ℝ)/(p:ℝ)) ≤ 5 := by
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => ¬p ≤ ⌊x⌋₊), Real.log (p:ℝ)/x := by
        apply sum_le_sum
        intro p hp
        obtain ⟨pm,ps⟩ := mem_filter.mp hp
        exact div_le_div_of_nonneg_left (lg _ pm) xp
          (le_of_not_ge (fun h => ps ((Nat.le_floor_iff xp.le).mpr h)))
      _ ≤ ∑ p ∈ S, Real.log p/x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p hp _ => div_nonneg (lg p hp) xp.le)
      _ ≤ 5 := by
        rw [← sum_div, div_le_iff₀ xp]
        have hl := (CentralSelberg.prime_log_mass _ hd).trans
          (Real.log_le_log (by exact_mod_cast hd) (show (d : ℝ) ≤ (n:ℝ)^5 by exact_mod_cast hdn))
        simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  exact (sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊x⌋₊)
      (fun p => Real.log p / (p:ℝ))).symm.le.trans (add_le_add small large)

private def boost (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹
private def cost (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, boost p

private lemma boost_le (p : ℕ) (hp : p.Prime) : 1 ≤ boost p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have u := inv_lt_one_of_one_lt₀ h
  unfold boost
  rw [le_inv_comm₀ (by norm_num) (by linarith)]
  simp only [inv_one]
  exact sub_le_self _ (by positivity)

private lemma boost_pos (p : ℕ) (hp : p.Prime) : 0 < boost p :=
  zero_lt_one.trans_le (boost_le p hp)

private lemma cost_pos (d : ℕ) : 0 < cost d :=
  prod_pos fun p hp => boost_pos p (Nat.prime_of_mem_primeFactors hp)

private lemma partialCost (δ : ℝ) (hδ : 0 < δ) (T : ℕ)
    (hT : Real.exp (2/δ) < T) (d : ℕ) :
    Real.log (cost d) ≤ ((T:ℝ)+1) +
      δ * ∑ p ∈ d.primeFactors, Real.log p / (p:ℝ) := by
  let S := d.primeFactors
  have pp (p : ℕ) (hp : p ∈ S) : (2:ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have step (p : ℕ) (hp : p ∈ S) : 0 < (p:ℝ)-1 := by linarith [pp p hp]
  have first (p : ℕ) (hp : p ∈ S) : Real.log (boost p) ≤ 1/((p:ℝ)-1) := by
    apply (Real.log_le_sub_one_of_pos (boost_pos p (Nat.prime_of_mem_primeFactors hp))).trans_eq
    have h : (1:ℝ) < p := by linarith [pp p hp]
    have hn : (0:ℝ) < p := by linarith
    have hm := step p hp
    unfold boost
    field_simp
    ring
  have init :
      (∑ p ∈ S.filter (fun p => p ≤ T), Real.log (boost p)) ≤ ((T:ℝ)+1) := by
    have sub : S.filter (fun p => p ≤ T) ⊆ range (T+1) :=
      fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => p ≤ T), (1:ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have pm := (mem_filter.mp hp).1
        exact (first _ pm).trans ((div_le_one (step _ pm)).mpr (by linarith [pp p pm]))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (card_le_card sub).trans (card_range _).le
  have tail :
      (∑ p ∈ S.filter (fun p => ¬p ≤ T), Real.log (boost p)) ≤
        δ * ∑ p ∈ d.primeFactors, Real.log p / (p:ℝ) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => ¬p ≤ T), δ * (Real.log p / (p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨pm,pt⟩ := mem_filter.mp hp
        have pl := pp p pm
        have ph : 0 < (p:ℝ) := by linarith
        have e : Real.exp (2/δ) < p :=
          hT.trans (by exact_mod_cast lt_of_not_ge pt)
        have big := (div_lt_iff₀ hδ).mp ((Real.lt_log_iff_exp_lt ph).mpr e)
        apply (first _ pm).trans
        rw [← mul_div_assoc,div_le_div_iff₀ (step _ pm) ph]
        nlinarith only [pl, mul_le_mul_of_nonneg_right big.le (step p pm).le]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        have lg : 0 ≤ Real.log p :=
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
        positivity
  change Real.log (∏ p ∈ S, boost p) ≤ _
  rw [Real.log_prod (fun p hp => (boost_pos _ (Nat.prime_of_mem_primeFactors hp)).ne'),
    ← sum_filter_add_sum_filter_not S (fun p => p ≤ T)]
  exact add_le_add init tail

private lemma costSmall (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ n^5 →
      (8*128^2:ℝ) * cost d ^ 3 ≤ (Real.log n)^ε := by
  have hδ : 0 < ε/12 := by positivity
  obtain ⟨T,hT⟩ := exists_nat_gt (Real.exp (2/(ε/12)))
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp lim
  let C := Real.log (8*128^2) + 3*(((T:ℝ)+1) + ε/12*5)
  filter_upwards [lim.eventually (eventually_ge_atTop 1),
    lim'.eventually (eventually_ge_atTop (C/(ε/2)))] with n hn hln
  intro d hd hdn
  have a := cost_pos d
  have b : 0 < Real.log n := lt_of_lt_of_le zero_lt_one hn
  have upper := (partialCost _ hδ T hT d).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gzWeight d n hd hdn hn) hδ.le))
  have room : C ≤ Real.log (Real.log n) * (ε/2) :=
    (div_le_iff₀ (by positivity : 0 < ε/2)).mp hln
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat, Real.log_rpow b]
  unfold C at room
  linear_combination 3 * upper + room

private def harmonicPart (y d : ℕ) : ℝ := ∏ p ∈ good y d, boost p

private lemma harmonicPart_pos (y d : ℕ) : 0 < harmonicPart y d :=
  prod_pos fun p hp => boost_pos p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)

private lemma harmonicPart_bound (y d : ℕ) (hd : 0 < d) :
    Real.log ((y:ℝ)+1) ≤ harmonicPart y d * cost (6*d) := by
  let B := y.primesLE.filter fun p => ¬ (3 < p ∧ ¬ p ∣ d)
  have sub : B ⊆ (6*d).primeFactors := by
    intro p hp
    obtain ⟨pm,pe⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primesLE pm
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,by positivity⟩
    by_cases hv : p ∣ d
    · exact dvd_mul_of_dvd_right hv 6
    have h2 := pp.two_le
    have : p = 2 ∨ p = 3 := by omega
    apply dvd_mul_of_dvd_left
    rcases this with rfl|rfl <;> decide
  have corr : (∏ p ∈ B, boost p) ≤ cost (6*d) :=
    prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => (boost_pos p (Nat.prime_of_mem_primeFactors (sub hp))).le)
      (fun p hp _ => boost_le p (Nat.prime_of_mem_primeFactors hp))
  apply (CentralSelberg.harmonic_product y).trans
  change (∏ p ∈ y.primesLE, boost p) ≤ _
  rw [← prod_filter_mul_prod_filter_not y.primesLE (fun p => 3 < p ∧ ¬ p ∣ d)]
  exact mul_le_mul_of_nonneg_left corr (harmonicPart_pos y d).le

private lemma massFactor (r p : ℕ) (hp : 3 < p) :
    boost p ^ 2 * (if p ≤ r then boost p else 1) ≤
      1 + rho r p / (1 - rho r p) := by
  have a : (3:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p - 1 := by linarith
  have hp2 : (0:ℝ) < p - 2 := by linarith
  have hp3 : (0:ℝ) < p - 3 := by linarith
  unfold boost rho
  by_cases h : p ≤ r
  · simp only [ite_eq_left h]
    field_simp
    nlinarith
  · simp only [ite_eq_right h, mul_one]
    field_simp
    nlinarith

private lemma harmonicMass (y r d : ℕ) (hr : r ≤ y) (hd : 0 < d) :
    Real.log ((y:ℝ)+1) ^ 2 * Real.log ((r:ℝ)+1) ≤ cost (6*d)^3 * mass y r d := by
  have eq : good r d = (good y d).filter (fun p => p ≤ r) := by
    ext p
    simp only [good, mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans hr,h.1.2⟩,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
  have bound : harmonicPart y d ^ 2 * harmonicPart r d ≤ mass y r d := by
    unfold harmonicPart mass
    rw [eq, prod_filter, ← prod_pow, ← prod_mul_distrib]
    apply prod_le_prod₀
    · intro p hp
      have := boost_pos p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
      split <;> positivity
    · intro p hp
      exact massFactor r p (mem_filter.mp hp).2.1
  have a : 0 ≤ Real.log ((y:ℝ)+1) := Real.log_nonneg (by simp)
  have b : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by simp)
  calc
    _ ≤ (harmonicPart y d * cost (6*d)) ^ 2 * (harmonicPart r d * cost (6*d)) :=
      mul_le_mul (pow_le_pow_left₀ a (harmonicPart_bound y d hd) _)
        (harmonicPart_bound r d hd) b (sq_nonneg _)
    _ = cost (6*d)^3 * (harmonicPart y d ^ 2 * harmonicPart r d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (pow_nonneg (cost_pos _).le _)

private lemma growth :
    ∀ᶠ n : ℕ in atTop, 4 * (Real.log n)^3 ≤ Real.sqrt n := by
  have a := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually a,
    eventually_ge_atTop (1:ℕ)] with n hn hn1
  have lr : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have h : (Real.log n)^3 ≤ 1/4 * Real.sqrt n := by
    simpa only [Real.norm_eq_abs, Real.rpow_ofNat, abs_of_nonneg (by positivity : 0≤(Real.log n)^3),
      ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] using hn
  linarith

private lemma cutoffs (n : ℕ) (hn : 96 ≤ n) (hl : 128^2 ≤ Real.log n) :
    ∃ y r : ℕ, 2 ≤ y ∧ 4*y < n ∧ Real.log (r:ℝ) ≤ Real.sqrt (Real.log n) ∧
      1 ≤ r ∧ r ≤ y ∧ Real.log n ≤ 128 * Real.log ((y:ℝ)+1) ∧
      Real.sqrt (Real.log n) ≤ Real.log ((r:ℝ)+1) ∧ (y:ℝ)^48 ≤ Real.sqrt n := by
  let t := Real.sqrt (Real.log n)
  let u := (n:ℝ)^(1/128:ℝ)
  let y := ⌊u⌋₊
  let r := ⌊Real.exp t⌋₊
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 ≤ Real.log n := (by norm_num : (0:ℝ) ≤ 128^2).trans hl
  have ht : 128 ≤ t := (Real.le_sqrt (by norm_num) hlog).mpr hl
  have htu : Real.exp t ≤ u := by
    apply (Real.le_log_iff_exp_le (by unfold u; positivity)).mp
    rw [Real.log_rpow hn0]
    have hsq : t^2 = Real.log n := Real.sq_sqrt hlog
    nlinarith
  have hu : 0 < u := (Real.exp_pos _).trans_le htu
  have hu128 : u^128 = n := by
    rw [show u^128 = (n:ℝ)^((1/128:ℝ)*128) from (Real.rpow_mul_natCast hn0.le _ _).symm]
    norm_num
  have hr2 : 2 ≤ r := by
    apply (Nat.le_floor_iff (Real.exp_pos t).le).mpr
    norm_num
    linarith [Real.add_one_le_exp t]
  have hry : r ≤ y := Nat.floor_mono htu
  have hy2 : 2 ≤ y := hr2.trans hry
  have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have low := pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le hu.le : (y:ℝ) ≤ u) 128
  have high := pow_le_pow_left₀ hu.le (Nat.lt_floor_add_one u).le 128
  rw [hu128] at low high
  refine ⟨y,r,hy2,?_,?_,by omega,hry,?_,?_,?_⟩
  · have hy : y^128 ≤ n := by exact_mod_cast low
    have lt : 4 < y^127 := lt_of_lt_of_le (by norm_num : (4:ℕ) < 2^127)
      (Nat.pow_le_pow_left hy2 _)
    have := Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < y)
    exact this.trans_le (by simpa only [← pow_succ] using hy)
  · have hpos : (0:ℝ)<r := by exact_mod_cast (show 0 < r by omega)
    exact (Real.log_le_log hpos (Nat.floor_le (Real.exp_pos t).le)).trans_eq (Real.log_exp _)
  · simpa only [Real.log_pow, Nat.cast_ofNat,y] using Real.log_le_log hn0 high
  · exact (Real.log_exp t).symm.le.trans
      (Real.log_le_log (Real.exp_pos t) (Nat.lt_floor_add_one _).le)
  · apply (Real.le_sqrt (by positivity) hn0.le).mpr
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hy1 (by decide : 48*2 ≤ 128)).trans low

private lemma mainScale (n y r d : ℕ) (ε : ℝ) (hl : 1 ≤ Real.log n)
    (hd : 0 < d) (hry : r ≤ y) (hy : Real.log n ≤ 128 * Real.log ((y:ℝ)+1))
    (hr : Real.sqrt (Real.log n) ≤ Real.log ((r:ℝ)+1))
    (hc : (8*128^2:ℝ) * cost (6*d) ^ 3 ≤ (Real.log n)^ε) :
    (2 * (n:ℝ) / mass y r d) * (Real.log n)^((5:ℝ)/2-ε) ≤ (n:ℝ)/4 := by
  let L := Real.log n
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hm : 0 < mass y r d := by
    apply prod_pos
    intro p hp
    have bp := boost_pos p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    apply lt_of_lt_of_le _ (massFactor r p (mem_filter.mp hp).2.1)
    split <;> positivity
  have hc' := harmonicMass y r d hry hd
  have imp : 8 * L ^ ((5:ℝ)/2-ε) ≤ mass y r d := by
    rw [Real.rpow_sub hL, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [show (5:ℝ)/2 = 2+1/2 by norm_num, Real.rpow_add hL,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
    calc
      _ ≤ 8 * ((128 * Real.log ((y:ℝ)+1))^2 * Real.log ((r:ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (pow_le_pow_left₀ hL.le hy _) hr (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = (8*128^2) * (Real.log ((y:ℝ)+1)^2 * Real.log ((r:ℝ)+1)) := by ring
      _ ≤ (8*128^2) * (cost (6*d)^3 * mass y r d) :=
        mul_le_mul_of_nonneg_left hc' (by norm_num)
      _ = mass y r d * ((8*128^2)*cost (6*d)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hm.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  calc
    _ = (n:ℝ)/4 * (8 * L ^ ((5:ℝ)/2-ε)) := by unfold L; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left imp (by positivity)

lemma scales (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ y r : ℕ, 2 ≤ y ∧ 4*y < n ∧
    Real.log (r : ℝ) ≤ Real.sqrt (Real.log n) ∧ 1 ≤ r ∧
    ∀ d : ℕ, 0 < d → d ≤ (2*n)^4 →
    (2 * (n:ℝ) / mass y r d + (y:ℝ)^48) * (Real.log n)^((5:ℝ)/2-ε) ≤ (n:ℝ)/2 := by
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (96:ℕ), lim.eventually_ge_atTop (128^2),
    growth, costSmall ε he] with n hn hl hg hc
  have hl1 : 1 ≤ Real.log n := (by norm_num : (1:ℝ) ≤ 128^2).trans hl
  obtain ⟨y,r,hy2,hyn,hr,hr1,hry,hylog,hrlog,hy48⟩ := cutoffs n hn hl
  refine ⟨y,r,hy2,hyn,hr,hr1,?_⟩
  intro d hd hdn
  have hd5 : 6*d ≤ n^5 := by
    calc
      _ ≤ 6*(2*n)^4 := Nat.mul_le_mul_left _ hdn
      _ = 96*n^4 := by ring
      _ ≤ n*n^4 := Nat.mul_le_mul_right _ hn
      _ = n^5 := by ring
  have main := mainScale n y r d ε hl1 hd hry hylog hrlog (hc (6*d) (by positivity) hd5)
  have err : (y:ℝ)^48 * (Real.log n)^((5:ℝ)/2-ε) ≤ (n:ℝ)/4 := by
    have b : (Real.log n)^((5:ℝ)/2-ε) ≤ (Real.log n)^3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num; linarith)
    have c : 0 < Real.log n := zero_lt_one.trans_le hl1
    calc
      _ ≤ Real.sqrt n * (Real.sqrt n / 4) :=
        mul_le_mul hy48 (b.trans (by linarith only [hg])) (by positivity) (Real.sqrt_nonneg _)
      _ = (n:ℝ)/4 := by rw [← mul_div_assoc, Real.mul_self_sqrt (by positivity)]
  rw [add_mul]
  exact (add_le_add main err).trans_eq (by ring)

end

def shell (n r : ℕ) (a b : ℤ) : Finset ℕ :=
  (Ico 0 n).filter fun x => n ≤ 4*x ∧ 2*x < n ∧ x.Prime ∧ a ≠ b ∧
    (∃ q : ℕ, ((x:ℤ)-a).natAbs = q ∧ q.Prime ∧ n < 2*q ∧ q ≤ n) ∧
    (∃ t : ℕ, ((x:ℤ)-b).natAbs = t ∧ n < 2*t ∧ t ≤ n ∧ r < t.minFac)

def row (n r : ℕ) (s c u : ℤ) : Finset ℕ :=
  let a := u*((n:ℤ)-c)
  let b := if a = n then (n:ℤ)-s else (n:ℤ)
  shell n r a b

lemma place {n r x y z : ℕ} {s c u : ℤ} (hs : s ≠ 0) (hu : u=1 ∨ u= -1)
    (hx : n ≤ 4*x ∧ 2*x < n ∧ x.Prime) (hxx : r < (n-x).minFac)
    (hy : 2*y < n) (hyy : r < (n-y).minFac) (he : (y:ℤ) = (x:ℤ)+s)
    (hz : 2*z < n ∧ (n-z).Prime) (he' : (z:ℤ) = c + u*(x:ℤ)) :
    x ∈ row n r s c u := by
  let a := u*((n:ℤ)-c)
  have ha : ((x:ℤ)-a).natAbs = n-z := by
    unfold a
    rcases hu with rfl | rfl <;> simp only [one_mul, neg_mul] at * <;> omega
  apply mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, hx.1, hx.2.1, hx.2.2, ?_,
    ⟨n-z, ha, hz.2, by omega, by omega⟩, ?_⟩
  · change a ≠ if a = n then (n:ℤ)-s else n
    split <;> omega
  · change ∃ t : ℕ, ((x:ℤ)-(if a = n then (n:ℤ)-s else n)).natAbs = t ∧
      n < 2*t ∧ t ≤ n ∧ r < t.minFac
    by_cases h : a = n
    · rw [ite_eq_left h]
      exact ⟨n-y, by omega, by omega, by omega, hyy⟩
    · rw [ite_eq_right h]
      exact ⟨n-x, by omega, by omega, by omega, hxx⟩

lemma discrbound {n r : ℕ} {a b : ℤ} (h : (shell n r a b).Nonempty) :
    0 < a.natAbs * b.natAbs * (a-b).natAbs ∧
    a.natAbs * b.natAbs * (a-b).natAbs ≤ (2*n)^4 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨_,_,xu,_,ne,⟨q,hq,_,ql,qu⟩,⟨t,ht,tl,tu,_⟩⟩ := mem_filter.mp hx
  have aa : 0 < a.natAbs := by omega
  have bb : 0 < b.natAbs := by omega
  have ab : 0 < (a-b).natAbs := by omega
  refine ⟨Nat.mul_pos (Nat.mul_pos aa bb) ab, ?_⟩
  calc
    _ ≤ (2*n) * (2*n) * (2*n) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = (2*n)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

lemma shell_avoids {n y r : ℕ} (hy : 4*y < n) (a b : ℤ) :
    ∀ x ∈ shell n r a b, x < n ∧ avoids a b y r x := by
  intro x hx
  obtain ⟨hi, hx, _, hp, _, ⟨q, hq, hqp, hqb, _⟩, ⟨t, ht, _, _, hr⟩⟩ :=
    mem_filter.mp hx
  refine ⟨(mem_Ico.mp hi).2, ?_⟩
  intro p h
  have hprime := goodPrime h
  have hle := (Nat.mem_primesLE.mp (mem_filter.mp h).1).1
  have helper (z : ℕ) (hz : z.Prime) (hgt : p < z) : ¬p ∣ z := by
    intro hd
    rcases (Nat.dvd_prime hz).mp hd with h1 | h1
    · exact hprime.ne_one h1
    · omega
  refine ⟨helper x hp (by omega), ?_, ?_⟩
  · rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, hq]
    exact helper q hqp (by omega)
  · intro hpr hd
    have hpt : p ∣ t := by
      rw [← ht, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      exact hd
    have := Nat.minFac_le_of_dvd hprime.two_le hpt
    omega

lemma shellBound {n y r : ℕ} {V : ℝ} (hv : 0 ≤ V)
    (hy : 2 ≤ y) (hyn : 4*y < n)
    (hcost : ∀ d : ℕ, 0 < d → d ≤ (2*n)^4 →
      (2*(n:ℝ)/mass y r d + (y:ℝ)^48)*V ≤ (n:ℝ)/2) (a b : ℤ) :
    ((shell n r a b).card:ℝ)*V ≤ (n:ℝ)/2 := by
  by_cases h : (shell n r a b).Nonempty
  · obtain ⟨hd, hle⟩ := discrbound h
    obtain ⟨S, hP, hnu, hrem, htot, hsub⟩ := buildSieve a b n y r
    have bound := sieveBound S y r (discr a b) hy hP hnu hrem (by rw [htot]; positivity)
    rw [htot] at bound
    exact (mul_le_mul_of_nonneg_right
      ((hsub _ (shell_avoids hyn a b)).trans bound) hv).trans (hcost _ hd hle)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul]
    positivity

end
end SiftGZ

open SiftGZ
theorem Conjectures.TriangleLogSaving.Gz05 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ s a u : ℤ, s ≠ 0 → (u=1 ∨ u= -1) →
 let E := A.filter fun x => x ∈ U ∧
   ∃ y ∈ U, (y:ℤ)=(x:ℤ)+s ∧
     ∃ z ∈ B, (z:ℤ)=a+u*(x:ℤ) ∨ (z:ℤ)=a+u*(y:ℤ)
 (E.card:ℝ) * L^((5:ℝ)/2-ε) ≤ n) := by
  intro ε he
  obtain ⟨N, hN⟩ := SiftGZ.scales ε he
  refine ⟨N, ?_⟩
  intro n hn hmin _ L I A B U s a u hs hu E
  obtain ⟨y, r, hy, hyn, hlog, _, hcost⟩ := hN n hn
  have rough (x : ℕ) (h : x ∈ U) : r < (n-x).minFac := by
    by_contra! hle
    have hpos : (0:ℝ) < (n-x).minFac := by exact_mod_cast Nat.minFac_pos _
    exact (not_le.mpr (mem_filter.mp h).2)
      ((Real.log_le_log hpos (Nat.cast_le.mpr hle)).trans hlog)
  have cover : E ⊆ row n r s a u ∪ row n r s (a+u*s) u := by
    intro x hx
    obtain ⟨ha, hx, t, ht, htx, z, hz, heq⟩ := mem_filter.mp hx
    obtain ⟨hi, hp⟩ := mem_filter.mp ha
    obtain ⟨_, hl, hh⟩ := mem_filter.mp hi
    have ht' := (mem_filter.mp (mem_filter.mp ht).1).2.2
    have hz' := (mem_filter.mp (mem_filter.mp hz).1).2.2
    have ht0 := rough t ht
    have hx0 := rough x hx
    rcases heq with heq | heq
    · exact mem_union_left _ (place hs hu ⟨hl,hh,hp⟩ hx0 ht' ht0 htx
        ⟨hz',(mem_filter.mp hz).2⟩ heq)
    · apply mem_union_right
      apply place hs hu ⟨hl,hh,hp⟩ hx0 ht' ht0 htx ⟨hz',(mem_filter.mp hz).2⟩
      rw [heq, htx]
      ring
  let V := L^((5:ℝ)/2-ε)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hv : 0 ≤ V := Real.rpow_nonneg hL.le _
  have hb (c : ℤ) : ((row n r s c u).card:ℝ)*V ≤ (n:ℝ)/2 := by
    unfold row
    exact shellBound hv hy hyn hcost _ _
  have hcard := (card_le_card cover).trans (card_union_le _ _)
  calc
    (E.card:ℝ)*V ≤ (((row n r s a u).card:ℝ) + (row n r s (a+u*s) u).card)*V :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hv
    _ ≤ (n:ℝ)/2 + (n:ℝ)/2 := by
      rw [add_mul]
      exact add_le_add (hb a) (hb (a+u*s))
    _ = (n:ℝ) := add_halves _

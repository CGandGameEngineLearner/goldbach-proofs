import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

namespace SiftGL
noncomputable section

def good (y d : ℕ) := y.primesLE.filter fun p => 5 < p ∧ ¬ p ∣ d

def rho (t r p : ℕ) : ℝ := (if p ≤ t then (r:ℝ)+1 else 1) / (p:ℝ)

def mass (y t r d : ℕ) : ℝ := ∏ p ∈ good y d, (1 + rho t r p / (1 - rho t r p))

/- The polynomial and CRT counting adapt the finite Selberg construction from
   Conjectures.Goldbach.BinaryShiftShortMixedEnergy. A single integer coefficient
   activates the extra linear factors only at the smaller sieving primes. -/

def poly {R : Type} [CommRing R] (D : Finset ℤ) (k : ℕ) (x : R) : R :=
  x * ∏ a ∈ D, (k * (x + (a:R)) + (1 - (k:R)))

def value (D : Finset ℤ) (k x : ℕ) : ℕ := (poly D k (x : ℤ)).natAbs

lemma value_dvd (D : Finset ℤ) (k j x : ℕ) :
    j ∣ value D k x ↔ poly D k (x : ZMod j) = 0 := by
  unfold value
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [poly]

def count (D : Finset ℤ) (k j : ℕ) :=
  Nat.card {x : ZMod j // poly D k x = 0}

lemma count_mul (D : Finset ℤ) (k m n : ℕ) (h : m.Coprime n) :
    count D k (m*n) = count D k m * count D k n := by
  unfold count
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e := ZMod.chineseRemainder h
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change poly D k x = 0 ↔ poly D k (e x).1 = 0 ∧ poly D k (e x).2 = 0
  have hx := e.injective.eq_iff (a := poly D k x) (b := 0)
  simpa only [poly, map_prod, Prod.fst_prod, Prod.snd_prod, map_mul, map_add, map_sub, map_natCast, map_intCast, map_one,
    map_zero, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, Prod.fst_intCast,
    Prod.snd_intCast, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] using hx.symm

lemma count_one (D : Finset ℤ) (k : ℕ) : count D k 1 = 1 := by
  let e : {x : ZMod 1 // poly D k x = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  unfold count
  rw [Nat.card_congr e, Nat.card_zmod]

def density (D : Finset ℤ) (k : ℕ) : ArithmeticFunction ℝ where
  toFun j := (count D k j : ℝ) / (j : ℝ)
  map_zero' := by simp

lemma density_eq (D : Finset ℤ) (k j : ℕ) :
    density D k j = (count D k j : ℝ) / (j : ℝ) := rfl

lemma density_mult (D : Finset ℤ) (k : ℕ) :
    (density D k).IsMultiplicative := by
  constructor
  · simp only [density_eq, count_one, Nat.cast_one, div_one]
  · intro m n hmn
    simp only [density_eq, count_mul D k m n hmn, Nat.cast_mul, mul_div_mul_comm]

def discr (D : Finset ℤ) : ℕ := ∏ a ∈ D, ∏ b ∈ D, if a = b then 1 else (a-b).natAbs

lemma discr_pos (D : Finset ℤ) : 0 < discr D := by
  apply prod_pos
  intro a _
  apply prod_pos
  intro b _
  split
  · exact Nat.one_pos
  next h => exact Int.natAbs_pos.mpr (sub_ne_zero.mpr h)

lemma negShiftInj {D : Finset ℤ} {p : ℕ} (hd : ¬ p ∣ discr D) :
    Set.InjOn (fun a : ℤ => -(a : ZMod p)) (↑D : Set ℤ) := by
  intro a ha b hb e
  by_contra n
  have eq : (a : ZMod p) = (b : ZMod p) := neg_injective e
  have dv : p ∣ (a-b).natAbs := by
    rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub,sub_eq_zero]
    exact eq
  apply hd
  unfold discr
  refine dvd_trans ?_ (dvd_prod_of_mem _ ha)
  refine dvd_trans ?_ (dvd_prod_of_mem _ hb)
  rw [ite_eq_right n]
  exact dv


lemma roots_local {D : Finset ℤ} {k p t : ℕ} (hp : p.Prime)
    (hk : (k : ZMod p) = if p ≤ t then 1 else 0) (x : ZMod p) :
    poly D k x = 0 ↔ x = 0 ∨ (p ≤ t ∧ ∃ a ∈ D, x = -(a : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  unfold poly
  rw [hk]
  by_cases h : p ≤ t
  · simp [h, mul_eq_zero, prod_eq_zero_iff, eq_neg_iff_add_eq_zero]
  · simp [h]

lemma density_prime {D : Finset ℤ} {k p t : ℕ} (hp : p.Prime)
    (hd : ¬p ∣ discr (insert 0 D)) (hz : (0:ℤ) ∉ D)
    (hk : (k : ZMod p) = if p ≤ t then 1 else 0) :
    density D k p = rho t D.card p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [density_eq, count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : p ≤ t
  · have e : (univ.filter fun x : ZMod p => poly D k x = 0) =
        (insert 0 D).image (fun a : ℤ => -(a : ZMod p)) := by
      ext x
      simp [roots_local hp hk, h, eq_comm]
    rw [e,card_image_of_injOn (negShiftInj hd),card_insert_of_notMem hz]
    simp [rho, h]
  · have e : (univ.filter fun x : ZMod p => poly D k x = 0) = {0} := by
      ext x
      simp [roots_local hp hk, h]
    rw [e]
    simp [rho, h]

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

lemma local_discrepancy (D : Finset ℤ) (k n j : ℕ) [NeZero j] :
    |(((Ico 0 n).filter fun x => j ∣ value D k x).card : ℝ) -
      density D k j * ((Ico 0 n).card : ℝ)| ≤ (j : ℝ) := by
  let F := fun x : ZMod j => poly D k x = 0
  have e : ((Ico 0 n).filter fun x => j ∣ value D k x) =
      ((Ico 0 n).filter fun x : ℕ => F (x : ZMod j)) :=
    filter_congr fun x _ => value_dvd _ _ _ _
  have c : count D k j = (univ.filter F).card := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have B : (univ.filter F).card ≤ j := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  rw [e, density_eq, c, Nat.card_Ico, Nat.sub_zero]
  refine le_trans ?_ (Nat.cast_le.mpr B)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy j F 0 n


def avoids (D : Finset ℤ) (y t x : ℕ) : Prop :=
  (∀ p ∈ y.primesLE, ¬ p ∣ x) ∧ ∀ a ∈ D, ∀ p ∈ t.primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a

lemma include_avoids {D : Finset ℤ} {y t x k : ℕ}
    (hk : ∀ p ∈ good y (discr (insert 0 D)), (k : ZMod p) = if p ≤ t then 1 else 0)
    (hx : avoids D y t x) :
    (∏ p ∈ good y (discr (insert 0 D)), p).Coprime (value D k x) := by
  apply Nat.Coprime.prod_left
  intro p hp
  have h := goodPrime hp
  rw [h.coprime_iff_not_dvd, value_dvd, roots_local h (hk p hp)]
  rintro (hz | ⟨hle,a,ha,e⟩)
  · exact hx.1 p (mem_filter.mp hp).1 ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · apply hx.2 a ha p (Nat.mem_primesLE.mpr ⟨hle,h⟩)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast]
    exact eq_neg_iff_add_eq_zero.mp e

lemma buildSieve (D : Finset ℤ) (n y t : ℕ) (hr : D.card ≤ 4) (hz : (0:ℤ) ∉ D) :
    ∃ S : BoundingSieve, S.prodPrimes = ∏ p ∈ good y (discr (insert 0 D)), p ∧
      (∀ p ∈ good y (discr (insert 0 D)), S.nu p = rho t D.card p) ∧
      (∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ)) ∧
      S.totalMass = n ∧
      ∀ T : Finset ℕ, (∀ x ∈ T, x < n ∧ avoids D y t x) →
        (T.card : ℝ) ≤ S.siftedSum := by
  let d := discr (insert 0 D)
  let P := ∏ p ∈ good y d, p
  obtain ⟨k, hk⟩ := chooseK y t d
  have hP : Squarefree P := goodSquarefree y d
  have loc (p) (hp : p ∈ good y d) : density D k p = rho t D.card p :=
    density_prime (goodPrime hp) (mem_filter.mp hp).2.2 hz (hk p hp)
  have hpos (p) (h : p.Prime) (hp : p ∣ P) : 0 < density D k p := by
    rw [loc p (goodMem h hp), rho]
    have hp' : (0:ℝ) < p := by exact_mod_cast h.pos
    split <;> positivity
  have hlt (p) (h : p.Prime) (hp : p ∣ P) : density D k p < 1 := by
    have hm := goodMem h hp
    have h4 : (D.card:ℝ) ≤ 4 := by exact_mod_cast hr
    have h5 : (5:ℝ) < p := by exact_mod_cast (mem_filter.mp hm).2.1
    rw [loc p hm, rho, div_lt_one (by linarith : (0:ℝ) < p)]
    split <;> linarith
  refine ⟨PrimePairSieve.imageSieve (Ico 0 n) (value D k) P hP (density D k)
    (density_mult D k) hpos hlt, rfl, loc, ?_, ?_, ?_⟩
  · intro j hj
    let : NeZero j := ⟨ne_zero_of_dvd_ne_zero hP.ne_zero hj⟩
    rw [PrimePairSieve.imageSieve_rem]
    exact local_discrepancy _ _ _ _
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
private lemma weightedNormalizer (S : BoundingSieve) (y R r d z : ℕ)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho R r p) :
    normalizer S z = ∑ t ∈ (good y d).powerset,
      if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, rho R r p / (1-rho R r p) else 0 := by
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
  have id : S.selbergTerms (idx t) = ∏ p ∈ t, rho R r p / (1-rho R r p) := by
    rw [BoundingSieve.selbergTerms_apply,fac t mt]
    unfold idx
    rw [S.nu_mult.map_prod_of_prime t primes,← prod_mul_distrib]
    apply prod_congr rfl
    intro p u
    rw [hn p (mem_powerset.mp mt u),div_eq_mul_inv]
  rw [id]

private lemma wt_pos (y R r d p : ℕ) (hr : r ≤ 4) (m : p ∈ good y d) :
    0 < rho R r p ∧ rho R r p < 1 := by
  have h4 : (r:ℝ) ≤ 4 := by exact_mod_cast hr
  have q : (5:ℝ) < p := by exact_mod_cast (mem_filter.mp m).2.1
  have pos : (0:ℝ) < p := by linarith
  unfold rho
  split <;> constructor
  · positivity
  · exact (div_lt_one pos).mpr (by linarith)
  · positivity
  · exact (div_lt_one pos).mpr (by linarith)

private lemma wt_mass (y R r d : ℕ) (hr : r ≤ 4) : 0 < mass y R r d := by
  apply prod_pos
  intro p m
  obtain ⟨a,b⟩ := wt_pos y R r d p hr m
  exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))

open SelbergOptimal in
private lemma retainHalf (S : BoundingSieve) (y R r d : ℕ) (hy : 2 ≤ y) (hr : r ≤ 4)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho R r p) :
    mass y R r d ≤ 2 * normalizer S (y^20) := by
  let T := (good y d).powerset
  let W := fun p => rho R r p / (1-rho R r p)
  let V := fun t : Finset ℕ => ∏ p ∈ t, W p
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have ppos (p : ℕ) (m : p ∈ good y d) : 0 < W p := by
    obtain ⟨a,b⟩ := wt_pos y R r d p hr m
    exact div_pos a (sub_pos.mpr b)
  have nonneg (t : Finset ℕ) (m : t ∈ T) : 0 ≤ V t :=
    prod_nonneg fun p u => (ppos p (mem_powerset.mp m u)).le
  have prime (t : Finset ℕ) (m : t ∈ T) (p : ℕ) (u : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp (mem_powerset.mp m u)).1
  have total : (∑ t ∈ T, V t) = mass y R r d := (prod_one_add _).symm
  have heavy (t : Finset ℕ) (m : t ∈ T) :
      (if y^20 < idx t then V t else 0)*(20*Real.log y) ≤ V t * Real.log (idx t) := by
    have pos : 0 < idx t := prod_pos fun p u => (prime t m p u).pos
    split
    · rename_i gt
      apply mul_le_mul_of_nonneg_left _ (nonneg t m)
      have l := Real.log_le_log (show (0:ℝ) < ((y^20:ℕ):ℝ) by positivity)
        (show ((y^20:ℕ):ℝ) ≤ idx t by exact_mod_cast gt.le)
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
  have bound : (∑ p ∈ good y d, W p / (1+W p) * Real.log p) ≤ 10 * Real.log y := by
    calc
      _ ≤ ∑ p ∈ good y d, 5*(Real.log p / p) := by
        apply sum_le_sum
        intro p m
        have a := (wt_pos y R r d p hr m).2
        have b := ppos p m
        have one : (1:ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp m).1).one_le
        have ratio : W p / (1+W p) = rho R r p := by
          unfold W at b ⊢
          field_simp
          ring
        rw [ratio,div_eq_mul_inv (Real.log p)]
        unfold rho
        rw [div_eq_mul_inv,mul_assoc,mul_comm (p:ℝ)⁻¹]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.log_nonneg one) (by positivity))
        have h4 : (r:ℝ) ≤ 4 := by exact_mod_cast hr
        split <;> linarith
      _ ≤ ∑ p ∈ y.primesLE, 5*(Real.log p / p) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p m _
        have one : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE m).one_le
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg one) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [CentralSelberg.weighted_harmonic y (by omega)]
  have upper : (∑ t ∈ T, V t * Real.log (idx t)) ≤ mass y R r d * (10*Real.log y) := by
    calc
      _ = ∑ t ∈ (good y d).powerset, (∏ p ∈ t, W p) * (∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t m => by rw [logIdx t m])
      _ = _ := moment
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (wt_mass y R r d hr).le
  have tail : (∑ t ∈ T, if y^20 < idx t then V t else 0) =
      mass y R r d - normalizer S (y^20) := by
    rw [← total,weightedNormalizer S y R r d (y^20) hp hn,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : idx t ≤ y^20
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
lemma sieveBound (S : BoundingSieve) (y R r d : ℕ) (hy : 2 ≤ y) (hr : r ≤ 4)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho R r p)
    (hm : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ))
    (ht : 0 ≤ S.totalMass) :
    S.siftedSum ≤ 2 * S.totalMass / mass y R r d + (y:ℝ)^80 := by
  let z := y^20
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have env : ∀ a ∈ S.prodPrimes.divisors, ∀ b ∈ S.prodPrimes.divisors,
      |S.rem (Nat.lcm a b)| ≤ (a:ℝ) * b := by
    intro a ha b hb
    have ab := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    refine (hm _ ab).trans ?_
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
      (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd_mul a b)
  refine (siftedSum_le S hz).trans (add_le_add ?_ ?_)
  · rw [div_le_div_iff₀ (normalizer_pos S hz) (wt_mass y R r d hr)]
    calc
      _ ≤ S.totalMass * (2 * normalizer S z) :=
        mul_le_mul_of_nonneg_left (retainHalf S y R r d hy hr hp hn) ht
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

lemma counted (D : Finset ℤ) (n y t : ℕ) (hr : D.card ≤ 4) (hz : (0:ℤ) ∉ D)
    (hy : 2 ≤ y) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x < n ∧ (∀ p ∈ y.primesLE, ¬ p ∣ x) ∧
      ∀ a ∈ D, ∀ p ∈ t.primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a) :
    (T.card:ℝ) ≤ 2 * (n:ℝ) / mass y t D.card (discr (insert 0 D)) + (y:ℝ)^80 := by
  obtain ⟨S,hp,hn,hm,eq,sub⟩ := buildSieve D n y t hr hz
  have h := sieveBound S y t D.card (discr (insert 0 D)) hy hr hp hn hm (eq.symm ▸ Nat.cast_nonneg n)
  rw [eq] at h
  exact (sub T hT).trans h

def cost (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (1-(p:ℝ)⁻¹)⁻¹

section
open Filter

private def costBoost (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

private lemma costBoost_one (p : ℕ) (hp : p.Prime) : 1 ≤ costBoost p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have u := inv_lt_one_of_one_lt₀ h
  unfold costBoost
  rw [le_inv_comm₀ (by norm_num) (by linarith)]
  simp only [inv_one]
  exact sub_le_self _ (by positivity)

private def costCorr (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private lemma costCorr_one (p : ℕ) (h : 2 ≤ p) : 1 ≤ costCorr p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  unfold costCorr
  rw [one_le_div (by nlinarith)]
  linarith

private lemma costTel (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ Icc 2 y, costCorr p) = 2*(y:ℝ)/((y:ℝ)+1) := by
  induction y,hy using Nat.le_induction with
  | base => norm_num [show Icc 2 1 = ∅ by decide]
  | succ y hy ih =>
    rw [prod_Icc_succ_top (by omega), ih, costCorr, Nat.cast_succ]
    have h : (1:ℝ) ≤ y := by exact_mod_cast hy
    have h₁ : 0 < (y:ℝ)+1 := by linarith
    have h₂ : 0 < (y:ℝ)+1+1 := by linarith
    have h₃ : 0 < ((y:ℝ)+1)^2 - 1 := by nlinarith
    field_simp
    ring

private lemma costCorr_le (y : ℕ) (hy : 2 ≤ y) : (∏ p ∈ y.primesLE, costCorr p) ≤ 2 := by
  have sub : y.primesLE ⊆ Icc 2 y := by
    intro p hp
    obtain ⟨h,pP⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pP.two_le,h⟩
  calc
    _ ≤ ∏ p ∈ Icc 2 y, costCorr p := prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costCorr_one p (mem_Icc.mp (sub hp)).1))
      (fun p hp _ => costCorr_one p (mem_Icc.mp hp).1)
    _ ≤ 2 := by
      rw [costTel y (by omega), div_le_iff₀ (by positivity)]
      linarith

private lemma costFactor (p : ℕ) (hp : p.Prime) :
    costBoost p = (1+(p:ℝ)⁻¹) * costCorr p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ)^2-1 := by nlinarith
  unfold costBoost costCorr
  field_simp
  ring

/- Truncate the squarefree sum at y^4.  The logarithmic moment is at
   most twice log y times the total, so at least half the mass remains. -/
private lemma costSquarefree (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log y) := by
  let Q := y.primesLE.powerset
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ((idx t):ℝ)⁻¹
  let M := ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)
  have prime (t : Finset ℕ) (ht : t ∈ Q) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
  have idxpos (t : Finset ℕ) (ht : t ∈ Q) : 0 < idx t :=
    prod_pos fun p hp => (prime t ht p hp).pos
  have Wpos (t : Finset ℕ) : 0 ≤ W t := by unfold W; positivity
  have Wprod (t : Finset ℕ) : W t = ∏ p ∈ t, (p:ℝ)⁻¹ := by
    unfold W idx
    rw [Nat.cast_prod, prod_inv_distrib]
  have total : (∑ t ∈ Q, W t) = M :=
    (sum_congr rfl fun t _ => Wprod t).trans (prod_one_add _).symm
  have Mpos : 0 ≤ M := total ▸ sum_nonneg (fun t _ => Wpos t)
  have avg : (∑ p ∈ y.primesLE, (p:ℝ)⁻¹ / (1+(p:ℝ)⁻¹) * Real.log p) ≤ 2*Real.log y := by
    apply le_trans _ (CentralSelberg.weighted_harmonic y (by omega))
    apply sum_le_sum
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    rw [div_eq_mul_inv (Real.log p), mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (Real.log_nonneg h)
  have moment : (∑ t ∈ Q, W t * Real.log (idx t)) ≤ M * (2*Real.log y) := by
    calc
      _ = ∑ t ∈ Q, (∏ p ∈ t, (p:ℝ)⁻¹)*(∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        rw [Wprod, show Real.log (idx t) = ∑ p ∈ t, Real.log p by
          unfold idx
          rw [Nat.cast_prod,Real.log_prod]
          intro p hp
          exact_mod_cast (prime t ht p hp).ne_zero]
      _ = M * (∑ p ∈ y.primesLE, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) * Real.log p) :=
        CentralSelberg.powerset_moment y.primesLE (fun p => (p:ℝ)⁻¹)
          (fun p => Real.log (p:ℝ)) (by intros; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg Mpos
  let T := Q.filter fun t => idx t ≤ y^4
  have hhead : (∑ t ∈ T, W t) ≤ 1+4*Real.log y := by
    have inj : Set.InjOn idx T := by
      intro t ht u hu e
      have ft : (idx t).primeFactors = t := Nat.primeFactors_prod (prime t (mem_filter.mp ht).1)
      have fu : (idx u).primeFactors = u := Nat.primeFactors_prod (prime u (mem_filter.mp hu).1)
      exact ft.symm.trans ((congrArg Nat.primeFactors e).trans fu)
    have sub : T.image idx ⊆ Icc 1 (y^4) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hQ,hz⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨idxpos t hQ,hz⟩
    calc
      _ = ∑ a ∈ T.image idx, (a:ℝ)⁻¹ := (sum_image inj).symm
      _ ≤ ∑ a ∈ Icc 1 (y^4), (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = (harmonic (y^4) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      _ ≤ 1+4*Real.log y := by
        apply (harmonic_le_one_add_log (y^4)).trans_eq
        rw [show ((y^4:ℕ):ℝ) = (y:ℝ)^4 by norm_cast,Real.log_pow,Nat.cast_ofNat]
  have tail (t : Finset ℕ) (ht : t ∈ Q) :
      (if idx t ≤ y^4 then 0 else W t) * (4*Real.log y) ≤ W t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      exact mul_nonneg (Wpos _) (Real.log_nonneg (by exact_mod_cast idxpos t ht))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (Wpos _)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((y^4:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : y^4 ≤ idx t) : ((y^4:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have diff : (∑ t ∈ Q, if idx t ≤ y^4 then 0 else W t) = M - ∑ t ∈ T, W t := by
    unfold T
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have hh := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at hh
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have keep : M ≤ 2 * ∑ t ∈ T, W t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [hh]
  exact keep.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))

private lemma costSmallPart (y d : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ d.primeFactors.filter (fun p => p ≤ y), costBoost p) ≤
      4 * (1+4*Real.log y) := by
  have sub : d.primeFactors.filter (fun p => p ≤ y) ⊆ y.primesLE := by
    intro p hp
    obtain ⟨m,h⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors m⟩
  calc
    _ ≤ ∏ p ∈ y.primesLE, costBoost p :=
      prod_le_prod_of_subset_of_one_le₀ sub
        (fun p hp => zero_le_one.trans (costBoost_one p (Nat.prime_of_mem_primesLE (sub hp))))
        (fun p hp _ => costBoost_one p (Nat.prime_of_mem_primesLE hp))
    _ = ∏ p ∈ y.primesLE, ((1+(p:ℝ)⁻¹) * costCorr p) :=
      prod_congr rfl (fun p hp => costFactor p (Nat.prime_of_mem_primesLE hp))
    _ ≤ (2*(1+4*Real.log y))*2 := by
      rw [prod_mul_distrib]
      have ly := Real.log_nonneg (show (1:ℝ) ≤ y by exact_mod_cast (show 1 ≤ y by omega))
      exact mul_le_mul (costSquarefree y hy) (costCorr_le y hy)
        (prod_nonneg fun p hp => zero_le_one.trans
          (costCorr_one p (Nat.prime_of_mem_primesLE hp).two_le)) (by positivity)
    _ = _ := by ring

private lemma costLargePart (x : ℝ) (d : ℕ) (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hd : 0 < d) (hdx : Real.log d ≤ x) :
    (∏ p ∈ d.primeFactors.filter (fun p => ¬ p ≤ ⌊x⌋₊), costBoost p) ≤ Real.exp 2 := by
  let S := d.primeFactors.filter fun p => ¬ p ≤ ⌊x⌋₊
  have pos (p : ℕ) (hp : p ∈ S) : 0 < costBoost p :=
    zero_lt_one.trans_le (costBoost_one p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
  apply (Real.log_le_iff_le_exp (prod_pos pos)).mp
  rw [Real.log_prod (fun p hp => (pos p hp).ne')]
  calc
    _ ≤ ∑ p ∈ S, 2 * Real.log p / x := by
      apply sum_le_sum
      intro p hp
      obtain ⟨m,gt⟩ := mem_filter.mp hp
      have pp : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors m).two_le
      have h₀ : 0 < (p:ℝ) := by linarith
      have h₁ : 0 < (p:ℝ)-1 := by linarith
      have hpx : x ≤ p :=
        le_of_not_ge (fun h => gt ((Nat.le_floor_iff hx.le).mpr h))
      have lg := hl.trans (Real.log_le_log hx hpx)
      calc
        _ ≤ costBoost p - 1 := Real.log_le_sub_one_of_pos (pos p hp)
        _ = 1/((p:ℝ)-1) := by
          unfold costBoost
          field_simp
          ring
        _ ≤ 2/(p:ℝ) := by
          rw [div_le_div_iff₀ h₁ h₀]
          linarith
        _ ≤ 2/x := div_le_div_of_nonneg_left (by norm_num) hx hpx
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hx.le
    _ ≤ ∑ p ∈ d.primeFactors, 2*Real.log p/x := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      have l := Real.log_nonneg (show (1:ℝ) ≤ p by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      positivity
    _ ≤ 2 := by
      rw [← sum_div, ← mul_sum, div_le_iff₀ hx]
      exact mul_le_mul_of_nonneg_left ((CentralSelberg.prime_log_mass d hd).trans hdx)
        (by norm_num)

theorem costBound : ∃ C : ℝ, 0<C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d : ℕ, 0<d → Real.log d ≤ (Real.log n)^3 →
      cost d ≤ C * Real.log (Real.log n) := by
  refine ⟨52 * Real.exp 2, by positivity, ?_⟩
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp lim
  apply eventually_atTop.mp
  filter_upwards [lim.eventually_ge_atTop 2, lim'.eventually_ge_atTop 1] with n hl hll
  intro d hd hu
  let x := (Real.log n)^3
  let y := ⌊x⌋₊
  have lx : Real.log x = 3 * Real.log (Real.log n) := by
    rw [show x = (Real.log n)^3 by rfl, Real.log_pow,Nat.cast_ofNat]
  have x2 : 2 ≤ x := by
    exact (by norm_num : (2:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hl _)
  have hx : 0 < x := by linarith
  have hy : 2 ≤ y := (Nat.le_floor_iff hx.le).mpr (by simpa using x2)
  have ly := Real.log_le_log (by exact_mod_cast (show 0 < y by omega) : (0:ℝ)<y)
    (Nat.floor_le hx.le : (y:ℝ) ≤ x)
  have small := (costSmallPart y d hy).trans
    (by linarith only [ly,lx,hll] : 4*(1+4*Real.log y) ≤ 52 * Real.log (Real.log n))
  have large := costLargePart x d hx (by linarith only [lx,hll]) hd hu
  change (∏ p ∈ d.primeFactors, costBoost p) ≤ _
  rw [← prod_filter_mul_prod_filter_not d.primeFactors (fun p => p ≤ y)]
  have nn : 0 ≤ Real.log (Real.log n) := zero_le_one.trans hll
  apply (mul_le_mul small large _ (by positivity)).trans_eq
  · ring
  · exact prod_nonneg fun p hp => zero_le_one.trans
      (costBoost_one p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))

end
def rawClaim : Prop :=
  ∀ (c ε : ℝ), 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
  let L := Real.log n
  let y := ⌊Real.exp (L/256)⌋₊
  let t := ⌊Real.exp (Real.sqrt L)⌋₊
  2 ≤ y ∧ 4*y < n ∧ t ≤ y ∧
  ∀ D : Finset ℤ, (D.card = 3 ∨ D.card = 4) → (0:ℤ) ∉ D →
    (∀ a ∈ D, |a| ≤ 2*(n:ℤ)) →
    8 * (2 * (n:ℝ) / mass y t D.card (discr (insert 0 D)) + (y:ℝ)^80)
        * L^(((D.card:ℝ)-2)/2 - ε) ≤ c * ((n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ)))
def mixedClaim : Prop :=
  ∀ (c ε : ℝ), 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
  let L := Real.log n
  let Y := (n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ))
  let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
  let A := I.filter Nat.Prime
  let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
  ∀ T : Finset ℕ, T ⊆ A → ∀ D : Finset ℤ, (D.card = 3 ∨ D.card = 4) →
    (∀ x ∈ T, ∀ a ∈ D, ∃ z ∈ U, (x:ℤ) + a = z) →
    8 * (T.card:ℝ) * L^(((D.card:ℝ)-2)/2 - ε) ≤ c * Y


section
open Filter

private lemma scaleCostOne (d : ℕ) : 1 ≤ cost d :=
  one_le_prod₀ fun p hp => costBoost_one p (Nat.prime_of_mem_primeFactors hp)

private def scaleEuler (y d : ℕ) := ∏ p ∈ good y d, costBoost p

private lemma scaleEulerPos (y d : ℕ) : 0 < scaleEuler y d :=
  prod_pos fun p hp => zero_lt_one.trans_le (costBoost_one p (goodPrime hp))

private lemma scaleEulerBound (y d : ℕ) (hd : 0 < d) :
    Real.log ((y:ℝ)+1) ≤ scaleEuler y d * cost ((5:ℕ).factorial*d) := by
  let B := y.primesLE.filter fun p => ¬ (5 < p ∧ ¬ p ∣ d)
  have sub : B ⊆ ((5:ℕ).factorial*d).primeFactors := by
    intro p hp
    obtain ⟨pm,pe⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primesLE pm
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,(Nat.mul_pos (Nat.factorial_pos 5) hd).ne'⟩
    by_cases hv : p ∣ d
    · exact dvd_mul_of_dvd_right hv _
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial pp.pos (by omega)) _
  have corr : (∏ p ∈ B, costBoost p) ≤ cost ((5:ℕ).factorial*d) :=
    prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costBoost_one p (Nat.prime_of_mem_primeFactors (sub hp))))
      (fun p hp _ => costBoost_one p (Nat.prime_of_mem_primeFactors hp))
  apply (CentralSelberg.harmonic_product y).trans
  change (∏ p ∈ y.primesLE, costBoost p) ≤ _
  rw [← prod_filter_mul_prod_filter_not y.primesLE (fun p => 5 < p ∧ ¬ p ∣ d)]
  exact mul_le_mul_of_nonneg_left corr (scaleEulerPos y d).le

private lemma scaleFactor (k p : ℕ) (hp : p.Prime) (hk : k < p) :
    costBoost p ^ k ≤ 1 + ((k:ℝ)/p) / (1 - (k:ℝ)/p) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h' : (0:ℝ) < p := by linarith
  have h₀ : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  have hρ : 0 < 1 - (k:ℝ)/p := sub_pos.mpr ((div_lt_one h').mpr (by exact_mod_cast hk))
  have hpK : 0 < (p:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have hB : 1 - (k:ℝ)/p ≤ (1 - (p:ℝ)⁻¹)^k := by
    simpa only [div_eq_mul_inv, mul_neg, sub_eq_add_neg] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith) k
  rw [costBoost, inv_pow]
  refine (one_div_le_one_div_of_le hρ hB |>.trans_eq ?_) |>.trans' (le_of_eq (one_div _).symm)
  field_simp
  ring

private lemma scaleMass (y t r d : ℕ) (ht : t ≤ y) (hr : r ≤ 4) (hd : 0 < d) :
    0 < mass y t r d ∧
    Real.log ((y:ℝ)+1) * Real.log ((t:ℝ)+1)^r ≤
      cost ((5:ℕ).factorial*d)^5 * mass y t r d := by
  have eq : good t d = (good y d).filter (fun p => p ≤ t) := by
    ext p
    simp only [good, mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans ht,h.1.2⟩,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
  have bound : scaleEuler y d * scaleEuler t d ^ r ≤ mass y t r d := by
    unfold scaleEuler mass
    rw [eq, ← prod_pow, prod_filter, ← prod_mul_distrib]
    apply prod_le_prod₀
    · intro p hp
      have := zero_lt_one.trans_le (costBoost_one p (goodPrime hp))
      split <;> positivity
    · intro p hp
      have h5 := (mem_filter.mp hp).2.1
      by_cases h : p ≤ t
      · simpa only [rho,ite_eq_left h,Nat.cast_add,Nat.cast_one,pow_succ',mul_comm] using
          scaleFactor (r+1) p (goodPrime hp) (by omega)
      · simpa only [rho,ite_eq_right h,Nat.cast_one,pow_one,mul_one] using
          scaleFactor 1 p (goodPrime hp) (by omega)
  have pm := (mul_pos (scaleEulerPos y d) (pow_pos (scaleEulerPos t d) r)).trans_le bound
  have pc := scaleCostOne ((5:ℕ).factorial*d)
  have py := scaleEulerPos y d
  refine ⟨pm, ?_⟩
  calc
    _ ≤ (scaleEuler y d * cost ((5:ℕ).factorial*d)) *
          (scaleEuler t d * cost ((5:ℕ).factorial*d))^r :=
      mul_le_mul (scaleEulerBound y d hd)
        (pow_le_pow_left₀ (Real.log_nonneg (by simp)) (scaleEulerBound t d hd) _)
        (pow_nonneg (Real.log_nonneg (by simp)) _)
        (mul_nonneg py.le (zero_le_one.trans pc))
    _ = cost ((5:ℕ).factorial*d)^(r+1) * (scaleEuler y d * scaleEuler t d ^ r) := by
      rw [mul_pow,pow_succ]
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ pc (by omega)) bound
      (mul_nonneg py.le (pow_nonneg (scaleEulerPos t d).le _))
      (pow_nonneg (zero_le_one.trans pc) _)

/- A common 5! factor excludes the small primes also when only three
   extra shifts occur and the discriminant has four indices. -/
private lemma scaleDisc (n : ℕ) (hn : 1024 ≤ n) (hl : 8 ≤ Real.log n) (D : Finset ℤ)
    (hr : D.card ≤ 5) (ha : ∀ a ∈ D, |a| ≤ 2*(n:ℤ)) :
    Real.log ((5:ℕ).factorial * discr D : ℕ) ≤ (Real.log n)^3 := by
  have four : 4*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have bd : discr D ≤ ((n^2) ^ D.card) ^ D.card := by
    unfold discr
    calc
      _ ≤ ∏ _a ∈ D, ∏ _b ∈ D, n^2 := by
        apply Finset.prod_le_prod
        intro a ma
        apply Finset.prod_le_prod
        intro b mb
        obtain ⟨a₁,a₂⟩ := abs_le.mp (ha a ma)
        obtain ⟨b₁,b₂⟩ := abs_le.mp (ha b mb)
        split <;> omega
      _ = _ := by rw [prod_const,prod_const]
  have total : (5:ℕ).factorial * discr D ≤ n^51 := by
    rw [← pow_mul, ← pow_mul] at bd
    have ex : 2*(D.card*D.card) ≤ 50 := by nlinarith
    have f : (5:ℕ).factorial ≤ n := (by decide : (5:ℕ).factorial ≤ 1024).trans hn
    exact (Nat.mul_le_mul f (bd.trans (Nat.pow_le_pow_right (by omega) ex))).trans_eq
      (pow_succ' n 50).symm
  have positive := Nat.mul_pos (Nat.factorial_pos 5) (discr_pos D)
  calc
    _ ≤ Real.log ((n:ℝ)^51) :=
      Real.log_le_log (by exact_mod_cast positive) (by exact_mod_cast total)
    _ ≤ _ := by
      rw [Real.log_pow,Nat.cast_ofNat]
      have sqr : 51 ≤ (Real.log n)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right sqr (Real.log_natCast_nonneg n)]

private lemma scaleSmall (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      16 * (Real.log n)^3 ≤ c * Real.sqrt n ∧
      ∀ d : ℕ, 0 < d → Real.log d ≤ (Real.log n)^3 →
        8192 * cost d ^ 5 ≤ c * (Real.log n)^ε := by
  obtain ⟨C,hC,N,hN⟩ := costBound
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_rpow_atTop (5:ℝ) he).bound
    (by positivity : 0 < c/(8192*C^5))
  have err := (isLittleO_log_rpow_rpow_atTop (3:ℝ)
    (by norm_num : (0:ℝ)<1/2)).bound (by positivity : 0 < c/16)
  filter_upwards [eventually_ge_atTop N, lim.eventually_ge_atTop 1, lim.eventually small,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually err] with n hn hl hmain herr
  have l : 0 < Real.log n := zero_lt_one.trans_le hl
  have ll := Real.log_nonneg hl
  constructor
  · have es : (Real.log n)^3 ≤ c/16 * Real.sqrt n := by
      simpa only [Real.norm_eq_abs,Real.rpow_ofNat,← Real.sqrt_eq_rpow,
        abs_of_nonneg (by positivity : 0 ≤ (Real.log n)^3),
        abs_of_nonneg (Real.sqrt_nonneg _)] using herr
    linarith only [es]
  intro d hd hu
  have sm : (Real.log (Real.log n))^5 ≤ c/(8192*C^5) * (Real.log n)^ε := by
    simpa only [Real.norm_eq_abs, Real.rpow_ofNat,
      abs_of_nonneg (by positivity : 0 ≤ (Real.log (Real.log n))^5),
      abs_of_nonneg (Real.rpow_nonneg l.le ε)] using hmain
  calc
    _ ≤ 8192*(C*Real.log (Real.log n))^5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (scaleCostOne d)) (hN n hn d hd hu) 5)
      (by norm_num)
    _ = (8192*C^5) * Real.log (Real.log n)^5 := by ring
    _ ≤ (8192*C^5) * (c/(8192*C^5) * (Real.log n)^ε) :=
      mul_le_mul_of_nonneg_left sm (by positivity)
    _ = _ := by field_simp

private lemma scaleCuts (n : ℕ) (hn : 1024 ≤ n) (hl : 256^2 ≤ Real.log n) :
    let L := Real.log n
    let y := ⌊Real.exp (L/256)⌋₊
    let t := ⌊Real.exp (Real.sqrt L)⌋₊
    2 ≤ y ∧ 4*y < n ∧ t ≤ y ∧ L ≤ 256 * Real.log ((y:ℝ)+1) ∧
    Real.sqrt L ≤ Real.log ((t:ℝ)+1) ∧ (y:ℝ)^80 ≤ Real.sqrt n := by
  intro L y t
  let u := Real.exp (L/256)
  have hu : 0 < u := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ L := Real.log_natCast_nonneg n
  have ht : 256 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hL).mpr hl
  have htu : Real.exp (Real.sqrt L) ≤ u := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.sq_sqrt hL]
  have hy : 2 ≤ y := by
    apply (Nat.le_floor_iff hu.le).mpr
    norm_num
    exact le_trans (by linarith [Real.add_one_le_exp (Real.sqrt L)]) htu
  have hu256 : u^256 = n := by
    unfold u
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show 256 * (L/256) = L by ring]
    exact Real.exp_log hn0
  have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have low := pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le hu.le : (y:ℝ) ≤ u) 256
  have high := pow_le_pow_left₀ hu.le (Nat.lt_floor_add_one u).le 256
  rw [hu256] at low high
  refine ⟨hy,?_,Nat.floor_mono htu,?_,?_,?_⟩
  · have hy' : y^256 ≤ n := by exact_mod_cast low
    have lt : 4 < y^255 := lt_of_lt_of_le (by norm_num : (4:ℕ) < 2^255)
      (Nat.pow_le_pow_left hy _)
    have := Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < y)
    exact this.trans_le (by simpa only [← pow_succ] using hy')
  · simpa only [Real.log_pow,Nat.cast_ofNat,y,u,L] using Real.log_le_log hn0 high
  · exact (Real.log_exp _).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) (Nat.lt_floor_add_one _).le)
  · apply (Real.le_sqrt (by positivity) hn0.le).mpr
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hy1 (by decide : 80*2 ≤ 256)).trans low

private lemma scaleMain (L c ε : ℝ) (y t r d : ℕ) (hL : 0 < L)
    (hy : L ≤ 256 * Real.log ((y:ℝ)+1))
    (ht : Real.sqrt L ≤ Real.log ((t:ℝ)+1)) (hty : t ≤ y)
    (hr : r ≤ 4) (hd : 0 < d)
    (hc : 8192 * cost ((5:ℕ).factorial*d) ^ 5 ≤ c * L^ε) :
    0 < mass y t r d ∧
    32 * (L^(((r:ℝ)-2)/2-ε) * L^2) ≤ c * mass y t r d := by
  obtain ⟨hm,bd⟩ := scaleMass y t r d hty hr hd
  have eq : L^(((r:ℝ)-2)/2-ε) * L^2 = L * Real.sqrt L ^ r / L^ε := by
    rw [← Real.rpow_natCast L 2, Nat.cast_ofNat, ← Real.rpow_add hL,
      show ((r:ℝ)-2)/2-ε+2 = (1 + (1/2)*(r:ℝ))-ε by ring,
      Real.rpow_sub hL, Real.rpow_add hL, Real.rpow_one, Real.rpow_mul_natCast hL.le,
      ← Real.sqrt_eq_rpow]
  refine ⟨hm,?_⟩
  rw [eq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 32 * ((256 * Real.log ((y:ℝ)+1)) * Real.log ((t:ℝ)+1)^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hy
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht _) (by positivity) (hL.le.trans hy))
        (by norm_num)
    _ = 8192 * (Real.log ((y:ℝ)+1) * Real.log ((t:ℝ)+1)^r) := by ring
    _ ≤ 8192 * (cost ((5:ℕ).factorial*d)^5 * mass y t r d) :=
      mul_le_mul_of_nonneg_left bd (by norm_num)
    _ = 8192 * cost ((5:ℕ).factorial*d)^5 * mass y t r d := by ring
    _ ≤ c * L^ε * mass y t r d := mul_le_mul_of_nonneg_right hc hm.le
    _ = _ := by ring

private lemma scaleFinish (L c ε M : ℝ) (n y r : ℕ) (hL : 1 ≤ L) (hc : 0 < c)
    (he : 0 < ε) (hn : 0 < n) (hr : r ≤ 4) (hm : 0 < M)
    (hy : (y:ℝ)^80 ≤ Real.sqrt n) (err : 16 * L^3 ≤ c * Real.sqrt n)
    (main : 32 * (L^(((r:ℝ)-2)/2-ε) * L^2) ≤ c * M) :
    8 * (2 * (n:ℝ) / M + (y:ℝ)^80) * L^(((r:ℝ)-2)/2-ε) ≤
      c * ((n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ))) := by
  let W := L^(((r:ℝ)-2)/2-ε)
  have l := zero_lt_one.trans_le hL
  have hp : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hnφ : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have wt : W * L^2 ≤ L^3 := by
    unfold W
    rw [← Real.rpow_natCast L 2, ← Real.rpow_natCast L 3, ← Real.rpow_add l]
    apply Real.rpow_le_rpow_of_exponent_le hL
    have rr : (r:ℝ) ≤ 4 := by exact_mod_cast hr
    norm_num
    linarith
  have ma : 16 * (2 * (n:ℝ) / M) * (W * L^2) ≤ c*n := by
    calc
      _ = ((n:ℝ)/M) * (32 * (W * L^2)) := by ring
      _ ≤ ((n:ℝ)/M) * (c*M) := mul_le_mul_of_nonneg_left main (by positivity)
      _ = _ := by field_simp
  have er : 16 * (y:ℝ)^80 * (W * L^2) ≤ c*n := by
    have hw : 0 ≤ W := by unfold W; positivity
    calc
      _ = (y:ℝ)^80 * (16*(W * L^2)) := by ring
      _ ≤ Real.sqrt n * (c * Real.sqrt n) :=
        mul_le_mul hy ((mul_le_mul_of_nonneg_left wt (by norm_num : (0:ℝ) ≤ 16)).trans err)
          (by positivity) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_left_comm,Real.mul_self_sqrt (by positivity)]
  change 8 * (2 * (n:ℝ) / M + (y:ℝ)^80) * W ≤ _
  calc
    _ ≤ c * ((n:ℝ) / L^2) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [ma,er]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = (n:ℝ)*L^2 * n.totient := by ring
        _ ≤ (n:ℝ)*L^2 * n := mul_le_mul_of_nonneg_left hnφ (by positivity)
        _ = _ := by ring

lemma scales : rawClaim := by
  intro c ε hc he
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [scaleSmall c ε hc he,lim.eventually_ge_atTop (256^2)] with n hs hl
  intro hn L y t
  obtain ⟨hy2,hyn,hty,hy,ht,hy80⟩ := scaleCuts n hn hl
  refine ⟨hy2,hyn,hty,?_⟩
  intro D hr hz ha
  have hL : 8 ≤ L := (by norm_num : (8:ℝ) ≤ 256^2).trans hl
  have hr4 : D.card ≤ 4 := by omega
  have sz : (insert 0 D).card ≤ 5 := by
    rw [card_insert_of_notMem hz]
    omega
  have bd : ∀ a ∈ insert 0 D, |a| ≤ 2*(n:ℤ) := by
    intro a m
    rcases mem_insert.mp m with rfl|h
    · rw [abs_zero]; positivity
    · exact ha a h
  have sm := hs.2 _ (Nat.mul_pos (Nat.factorial_pos 5) (discr_pos (insert 0 D)))
    (scaleDisc n hn hL (insert 0 D) sz bd)
  obtain ⟨hm,main⟩ := scaleMain L c ε y t D.card _ (by linarith) hy ht hty hr4
    (discr_pos (insert 0 D)) sm
  exact scaleFinish L c ε _ n y D.card (by linarith) hc he (by omega) hr4 hm hy80 hs.1 main

end

lemma connect (raw : rawClaim) : mixedClaim := by
  intro c ε hc he
  obtain ⟨n₀,hn₀⟩ := raw c ε hc he
  refine ⟨n₀, ?_⟩
  intro n hn h1024 L Y I A U T hT D hD hz
  have hl : 0 ≤ L := Real.log_natCast_nonneg n
  rcases T.eq_empty_or_nonempty with h | ⟨u,hu⟩
  · rw [h,card_empty,Nat.cast_zero,mul_zero,zero_mul]
    unfold Y
    positivity
  let y := ⌊Real.exp (L/256)⌋₊
  let t := ⌊Real.exp (Real.sqrt L)⌋₊
  obtain ⟨hy,hyn,_,H⟩ := hn₀ n hn h1024
  let R := D.image fun a => a - (n:ℤ)
  have cr : R.card = D.card := by
    apply card_image_of_injective
    intro a b e
    change a - (n:ℤ) = b - (n:ℤ) at e
    omega
  have hr : R.card = 3 ∨ R.card = 4 := cr.symm ▸ hD
  have rangeR (a : ℤ) (ha : a ∈ R) : -(2*(n:ℤ)) ≤ a ∧ a < 0 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hm,e⟩ := hz u hu b hb
    have uz := (mem_filter.mp (mem_filter.mp hm).1).2.2
    have uu := (mem_filter.mp (mem_filter.mp (hT hu)).1).2.2
    omega
  have nz : (0:ℤ) ∉ R := fun h => lt_irrefl _ (rangeR _ h).2
  have bd (a : ℤ) (ha : a ∈ R) : |a| ≤ 2*(n:ℤ) := by
    obtain ⟨h₁,h₂⟩ := rangeR a ha
    exact abs_le.mpr ⟨h₁,by omega⟩
  rw [← cr]
  refine le_trans ?_ (H R hr nz bd)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (Real.rpow_nonneg hl _)
  apply counted R n y t (by omega) nz hy T
  intro x hx
  obtain ⟨hI,hxprime⟩ := mem_filter.mp (hT hx)
  obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hI).2
  refine ⟨by omega, ?_, ?_⟩
  · intro p hp hpx
    obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp hp
    rcases (Nat.dvd_prime hxprime).mp hpx with h | h
    · exact hp₂.ne_one h
    · have hyx : 4*y < n := hyn
      omega
  · intro a ha p hp hpa
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hm,e⟩ := hz x hx b hb
    obtain ⟨hzi,hrough⟩ := mem_filter.mp hm
    have hzn := (mem_filter.mp hzi).2.2
    have eq : (x:ℤ) + (b - (n:ℤ)) = -((n-z:ℕ):ℤ) := by omega
    rw [eq,dvd_neg,Int.natCast_dvd_natCast] at hpa
    obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp hp
    have m := (Nat.minFac_le_of_dvd hp₂.two_le hpa).trans hp₁
    have hmt : ((n-z).minFac:ℝ) ≤ Real.exp (Real.sqrt L) :=
      (show ((n-z).minFac:ℝ) ≤ (t:ℝ) by exact_mod_cast m).trans
        (Nat.floor_le (Real.exp_pos _).le)
    have hmp : (0:ℝ) < (n-z).minFac := by exact_mod_cast Nat.minFac_pos _
    have hlt := Real.exp_lt_exp.mpr hrough
    rw [Real.exp_log hmp] at hlt
    exact (not_lt_of_ge hmt) hlt

lemma glCharge (C : Finset ℤ) (f : ℤ → ℝ) (t : ℤ) (ht : t ∈ C) (hft : f t ≠ 0)
    (hit : ℤ → Prop) [DecidablePred hit] (hitt : hit t) :
    |f t| ≤ |∑ j ∈ C, if hit j then f j else 0| +
      ∑ j ∈ C, if hit j then (if f j * f t < 0 then |f j| else 0) else 0 := by
  obtain ⟨u, hu, hut, hnon⟩ : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ u * f t = |f t| ∧
      ∀ j, 0 ≤ u * f j + (if f j * f t < 0 then |f j| else 0) := by
    rcases lt_or_gt_of_ne hft with h | h
    · refine ⟨-1, Or.inr rfl, by simp [abs_of_neg h], ?_⟩
      intro j
      by_cases hj : 0 < f j
      · simp [mul_neg_of_pos_of_neg hj h, abs_of_pos hj]
      · have hj' := le_of_not_gt hj
        have hm := mul_nonneg_of_nonpos_of_nonpos hj' h.le
        simp [not_lt_of_ge hm, hj']
    · refine ⟨1, Or.inl rfl, by simp [abs_of_pos h], ?_⟩
      intro j
      by_cases hj : f j < 0
      · simp [mul_neg_of_neg_of_pos hj h, abs_of_neg hj]
      · have hj' := le_of_not_gt hj
        have hm := mul_nonneg hj' h.le
        simp [not_lt_of_ge hm, hj']
  apply le_trans (b := u * (∑ j ∈ C, if hit j then f j else 0) +
      ∑ j ∈ C, if hit j then (if f j * f t < 0 then |f j| else 0) else 0)
  · rw [mul_sum, ← sum_add_distrib]
    apply le_trans _ (single_le_sum (f := fun j =>
      u * (if hit j then f j else 0) + (if hit j then
        (if f j * f t < 0 then |f j| else 0) else 0)) ?_ ht)
    · simp [hitt, hut, not_lt_of_ge (mul_self_nonneg (f t))]
    · intro j _
      by_cases hj : hit j
      · simpa only [hj, ↓reduceIte] using hnon j
      · simp [hj]
  · apply add_le_add_left
    rcases hu with rfl | rfl
    · simpa only [one_mul] using (le_abs_self (∑ j ∈ C, if hit j then f j else 0))
    · simpa only [neg_one_mul] using (neg_le_abs (∑ j ∈ C, if hit j then f j else 0))

lemma glCover (H loss : Finset ℕ) (D : Finset ℤ) (X : ℤ → Finset ℕ) (Z : ℝ)
    (hcover : H \ loss ⊆ D.biUnion X) (hsub : loss ⊆ H)
    (hbound : ∀ j ∈ D, 8 * ((X j).card:ℝ) * Z ≤ (H.card:ℝ))
    (hD : (D.card:ℝ) ≤ Z) (hZ : 0 < Z) :
    7 * (H.card:ℝ) ≤ 8 * (loss.card:ℝ) := by
  have hnat := (card_le_card hcover).trans card_biUnion_le
  have haux : (H.card:ℝ) - (loss.card:ℝ) ≤ ∑ j ∈ D, ((X j).card : ℝ) := by
    rw [card_sdiff_of_subset hsub] at hnat
    rw [← Nat.cast_sub (card_le_card hsub)]
    exact_mod_cast hnat
  have haux' : 8 * ((H.card:ℝ) - (loss.card:ℝ)) * Z ≤ Z * (H.card:ℝ) := by
    calc
      _ ≤ 8 * (∑ j ∈ D, ((X j).card : ℝ)) * Z := by gcongr
      _ = ∑ j ∈ D, 8 * ((X j).card : ℝ) * Z := by rw [mul_sum, sum_mul]
      _ ≤ ∑ _j ∈ D, (H.card : ℝ) := sum_le_sum hbound
      _ = (D.card:ℝ) * (H.card:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_right _ hZ
  linarith only [haux']

lemma glCollect (H loss : Finset ℕ) (C : Finset ℤ) (f : ℤ → ℝ) (t : ℤ)
    (hit : ℕ → ℤ → Prop) [∀ x, DecidablePred (hit x)] (Z : ℝ) (hZ : 0 < Z) (hH : 0 < (H.card:ℝ))
    (hgood : 7 * (H.card:ℝ) ≤ 8 * (loss.card:ℝ))
    (ht : t ∈ C) (hft : f t ≠ 0) (hitt : ∀ x ∈ loss, hit x t)
    (hbound : ∀ j ∈ C, j ≠ t →
      8 * ((loss.filter fun x => hit x j).card:ℝ) * Z ≤ (H.card:ℝ))
    (hsmall : 2 * (∑ x ∈ loss, |∑ j ∈ C, if hit x j then f j else 0|) ≤
      (H.card:ℝ) * |f t|) :
    Z * |f t| ≤ ∑ j ∈ C, if f j * f t < 0 then |f j| else 0 := by
  let w := fun j => if f j * f t < 0 then |f j| else 0
  have hpoint := sum_le_sum (s := loss) (fun x hx => glCharge C f t ht hft (hit x) (hitt x hx))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at hpoint
  have hpair :
      8 * (∑ x ∈ loss, ∑ j ∈ C, if hit x j then w j else 0) * Z ≤
        (H.card:ℝ) * ∑ j ∈ C, w j := by
    rw [sum_comm, mul_sum, sum_mul, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases heq : j = t
    · simp [heq, w, not_lt_of_ge (mul_self_nonneg (f t))]
    have hw : 0 ≤ w j := by dsimp [w]; split <;> positivity
    convert mul_le_mul_of_nonneg_right (hbound j hj heq) hw using 1
    ring
  apply le_of_mul_le_mul_left _ hH
  change (H.card:ℝ) * (Z * |f t|) ≤ (H.card:ℝ) * ∑ j ∈ C, w j
  have hp := mul_le_mul_of_nonneg_right hpoint hZ.le
  have hq := mul_le_mul_of_nonneg_right hsmall hZ.le
  have hr := mul_le_mul_of_nonneg_right hgood (mul_nonneg (abs_nonneg (f t)) hZ.le)
  dsimp only [w] at hpair ⊢
  linarith only [hp, hq, hr, hpair, show 0 ≤ (H.card:ℝ) * |f t| * Z by positivity]

lemma glMain (hs : mixedClaim) : (open scoped Classical in
∀ c ε : ℝ, 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Y := (n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ))
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P ∪ Q ⊆ U → Disjoint P Q → Disjoint Q A →
 (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
 c*Y ≤ ((P ∩ A).card:ℝ) →
let E := U \ (A ∪ P ∪ Q)
let H := P ∩ A
∀ C D : Finset ℤ, (D.card:ℝ) ≤ L^((1:ℝ)/2-ε) →
∀ f : ℤ → ℝ, ∀ t ∈ C, f t ≠ 0 →
 let b := fun z : ℤ => ∑ j ∈ C, if ∃ p ∈ P, (p:ℤ)+j = z then f j else 0
 let loss := H.filter fun h => ¬ ∃ y ∈ E, ∃ j ∈ D, (h:ℤ)+t = (y:ℤ)+j
 2 * (∑ h ∈ loss, |b ((h:ℤ)+t)|) ≤ H.card * |f t| →
   L^((1:ℝ)-ε) * |f t| ≤ ∑ j ∈ C, if f j * f t < 0 then |f j| else 0) := by
  intro c ε hc hε
  obtain ⟨n₀, hs'⟩ := hs c ε hc hε
  refine ⟨n₀, ?_⟩
  intro n hn₀ hn _ L Y I A U P Q hU hd _ htrans hlower E H C D hD f t ht hft b loss hsmall
  obtain ⟨s, hs0, hshift⟩ := htrans
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hL : 0 < L := Real.log_pos hn1
  have hY : 0 < Y := by
    have hφ := Nat.totient_pos.mpr (show 0 < n by omega)
    dsimp only [Y]
    positivity
  have hH : 0 < (H.card:ℝ) := lt_of_lt_of_le (mul_pos hc hY) hlower
  have hPU : P ⊆ U := subset_union_left.trans hU
  have hQU : Q ⊆ U := subset_union_right.trans hU
  have hnext : ∀ x ∈ P, ∃ z ∈ Q, (x:ℤ) + s = z :=
    fun x hx => (hshift _).mp ⟨x, hx, rfl⟩
  have hforbid (x : ℕ) (hx : x ∈ P) (y : ℕ) (hy : y ∉ Q) : (x:ℤ) + s ≠ y := by
    intro e
    obtain ⟨z, hz, he⟩ := hnext x hx
    have hzy : z = y := by omega
    exact hy (hzy ▸ hz)
  have hpq (x : ℕ) (hx : x ∈ P) : x ∉ Q := disjoint_left.mp hd hx
  have hmix : ∀ T : Finset ℕ, T ⊆ A → ∀ B : Finset ℤ, (B.card = 3 ∨ B.card = 4) →
      (∀ x ∈ T, ∀ a ∈ B, ∃ z ∈ U, (x:ℤ) + a = z) →
      8 * (T.card:ℝ) * L^(((B.card:ℝ)-2)/2 - ε) ≤ (H.card : ℝ) :=
    fun T hT B hB h => (hs' n hn₀ hn T hT B hB h).trans hlower
  let X := fun j : ℤ => H.filter fun x : ℕ => ∃ y ∈ E, (x:ℤ)+t = (y:ℤ)+j
  have hbound3 : ∀ j ∈ D, 8 * ((X j).card:ℝ) * L^((1:ℝ)/2-ε) ≤ (H.card:ℝ) := by
    intro j _
    by_cases hne : (X j).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxH, y, hy, he⟩ := mem_filter.mp hx
      have hxP := (mem_inter.mp hxH).1
      have hyoff := (mem_sdiff.mp hy).2
      have hynp : y ∉ P := fun h => hyoff (mem_union_right _ h |> mem_union_left _)
      have hynq : y ∉ Q := fun h => hyoff (mem_union_right _ h)
      have hd0 : 0 ≠ t-j := by
        intro e
        have hxy : y = x := by omega
        exact hynp (hxy.symm ▸ hxP)
      have hds : s ≠ t-j := by
        intro e
        exact hforbid x hxP y hynq (by omega)
      have hB : ({0,s,t-j} : Finset ℤ).card = 3 := by
        simp [card_insert_of_notMem, hs0.symm, hd0, hds]
      have haux : ∀ x ∈ X j, ∀ a ∈ ({0,s,t-j} : Finset ℤ), ∃ z ∈ U, (x:ℤ) + a = z := by
        intro u hu a ha
        obtain ⟨huH, v, hv, hev⟩ := mem_filter.mp hu
        have huP := (mem_inter.mp huH).1
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨u, hPU huP, add_zero _⟩
        · obtain ⟨z, hz, hez⟩ := hnext u huP
          exact ⟨z, hQU hz, hez⟩
        · exact ⟨v, (mem_sdiff.mp hv).1, by omega⟩
      have hr := hmix (X j) ((filter_subset _ _).trans inter_subset_right) _ (Or.inl hB) haux
      rw [hB] at hr
      norm_num at hr
      exact hr
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp
  let K := H.filter fun x : ℕ => ¬ ∃ y ∈ E, ∃ j ∈ D, (x:ℤ)+t = (y:ℤ)+j
  have hK : K.image (fun x : ℕ => (x:ℤ)) ⊆ loss := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hxH, hxn⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨?_, hxn⟩
    simp only [Finset.bind_def,Finset.pure_def,Finset.mem_sup,Finset.mem_singleton]
    exact ⟨x, hxH, rfl⟩
  have hsmall' : 2 * (∑ x ∈ K, |b ((x:ℤ)+t)|) ≤ (H.card:ℝ) * |f t| := by
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun z => |b (z+t)|) hK
      (fun _ _ _ => abs_nonneg _)
    rw [sum_image (by intro x _ y _ e; exact Int.ofNat_inj.mp e)] at hsum
    exact hsum
  have hsub : K ⊆ H := filter_subset _ _
  have hcover : H \ K ⊆ D.biUnion X := by
    intro x hx
    obtain ⟨hxH, hxl⟩ := mem_sdiff.mp hx
    have hxhit : ∃ y ∈ E, ∃ j ∈ D, (x:ℤ)+t = (y:ℤ)+j :=
      by_contra fun he => hxl (mem_filter.mpr ⟨hxH, he⟩)
    obtain ⟨y, hy, j, hj, he⟩ := hxhit
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hxH, y, hy, he⟩⟩
  have hgood := glCover H K D X _ hcover hsub hbound3 hD (by positivity)
  let hit := fun (x : ℕ) (j : ℤ) => ∃ p ∈ P, (p:ℤ) + j = (x:ℤ) + t
  let : ∀ x, DecidablePred (hit x) := fun x j =>
    inferInstanceAs (Decidable (∃ p ∈ P, (p:ℤ) + j = (x:ℤ) + t))
  have hitt : ∀ x ∈ K, hit x t :=
    fun x hx => ⟨x, (mem_inter.mp (hsub hx)).1, rfl⟩
  refine glCollect H K C f t hit _ (by positivity) hH hgood ht hft hitt ?_ hsmall'
  intro j _ hne
  let T := K.filter fun x => hit x j
  by_cases hnon : T.Nonempty
  · obtain ⟨x, hx⟩ := hnon
    obtain ⟨hl, p, hp, he⟩ := mem_filter.mp hx
    have hxP := (mem_inter.mp (hsub hl)).1
    have hd0 : 0 ≠ t-j := by omega
    have hds : s ≠ t-j := by
      intro e
      exact hforbid x hxP p (hpq p hp) (by omega)
    have hdm : 0 ≠ t-j+s := by
      intro e
      exact hforbid p hp x (hpq x hxP) (by omega)
    have hB : ({0,s,t-j,t-j+s} : Finset ℤ).card = 4 := by
      have h1 : s ≠ t-j+s := by omega
      have h2 : t-j ≠ t-j+s := by omega
      simp [card_insert_of_notMem, hs0.symm, hd0, hds, hdm, h1, h2]
    have haux : ∀ x ∈ T, ∀ a ∈ ({0,s,t-j,t-j+s} : Finset ℤ), ∃ z ∈ U, (x:ℤ) + a = z := by
      intro u hu a ha
      obtain ⟨hul, v, hv, hev⟩ := mem_filter.mp hu
      have huP := (mem_inter.mp (hsub hul)).1
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨u, hPU huP, add_zero _⟩
      · obtain ⟨z, hz, hez⟩ := hnext u huP
        exact ⟨z, hQU hz, hez⟩
      · exact ⟨v, hPU hv, by omega⟩
      · obtain ⟨z, hz, hez⟩ := hnext v hv
        exact ⟨z, hQU hz, by omega⟩
    have hr := hmix T ((filter_subset _ _).trans (hsub.trans inter_subset_right)) _
      (Or.inr hB) haux
    rw [hB] at hr
    norm_num at hr
    exact hr
  · change 8 * (T.card:ℝ) * L^((1:ℝ)-ε) ≤ (H.card:ℝ)
    rw [not_nonempty_iff_eq_empty.mp hnon]
    simp
end
end SiftGL

theorem Conjectures.TriangleLogSaving.Gl08 : (open scoped Classical in
∀ c ε : ℝ, 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Y := (n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ))
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P ∪ Q ⊆ U → Disjoint P Q → Disjoint Q A →
 (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
 c*Y ≤ ((P ∩ A).card:ℝ) →
let E := U \ (A ∪ P ∪ Q)
let H := P ∩ A
∀ C D : Finset ℤ, (D.card:ℝ) ≤ L^((1:ℝ)/2-ε) →
∀ f : ℤ → ℝ, ∀ t ∈ C, f t ≠ 0 →
 let b := fun z : ℤ => ∑ j ∈ C, if ∃ p ∈ P, (p:ℤ)+j = z then f j else 0
 let loss := H.filter fun h => ¬ ∃ y ∈ E, ∃ j ∈ D, (h:ℤ)+t = (y:ℤ)+j
 2 * (∑ h ∈ loss, |b ((h:ℤ)+t)|) ≤ H.card * |f t| →
   L^((1:ℝ)-ε) * |f t| ≤ ∑ j ∈ C, if f j * f t < 0 then |f j| else 0) := by
  exact SiftGL.glMain (SiftGL.connect SiftGL.scales)

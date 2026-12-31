import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.TriangleLogSaving.Gq02

open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

namespace SiftGQ
noncomputable section

def good (y d : ℕ) := y.primesLE.filter fun p => 11 < p ∧ ¬ p ∣ d

def rho (t u r p : ℕ) : ℝ := (if p ≤ t then (u:ℝ)+r else (u:ℝ)) / (p:ℝ)

def mass (y t u r d : ℕ) : ℝ := ∏ p ∈ good y d, (1 + rho t u r p / (1 - rho t u r p))

/- The polynomial and CRT counting adapt the finite Selberg construction from
   Conjectures.Goldbach.BinaryShiftShortMixedEnergy. A single integer coefficient
   activates the extra linear factors only at the smaller sieving primes. -/

def poly {R : Type} [CommRing R] (A D : Finset ℤ) (k : ℕ) (x : R) : R :=
  (∏ a ∈ A, (x + (a:R))) * ∏ a ∈ D, (k * (x + (a:R)) + (1 - (k:R)))

def value (A D : Finset ℤ) (k x : ℕ) : ℕ := (poly A D k (x : ℤ)).natAbs

lemma value_dvd (A D : Finset ℤ) (k j x : ℕ) :
    j ∣ value A D k x ↔ poly A D k (x : ZMod j) = 0 := by
  unfold value
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [poly]

def count (A D : Finset ℤ) (k j : ℕ) :=
  Nat.card {x : ZMod j // poly A D k x = 0}

lemma count_mul (A D : Finset ℤ) (k m n : ℕ) (h : m.Coprime n) :
    count A D k (m*n) = count A D k m * count A D k n := by
  unfold count
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e := ZMod.chineseRemainder h
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change poly A D k x = 0 ↔ poly A D k (e x).1 = 0 ∧ poly A D k (e x).2 = 0
  have hx := e.injective.eq_iff (a := poly A D k x) (b := 0)
  simpa only [poly, map_prod, Prod.fst_prod, Prod.snd_prod, map_mul, map_add, map_sub, map_natCast, map_intCast, map_one,
    map_zero, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, Prod.fst_intCast,
    Prod.snd_intCast, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] using hx.symm

lemma count_one (A D : Finset ℤ) (k : ℕ) : count A D k 1 = 1 := by
  let e : {x : ZMod 1 // poly A D k x = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  unfold count
  rw [Nat.card_congr e, Nat.card_zmod]

def density (A D : Finset ℤ) (k : ℕ) : ArithmeticFunction ℝ where
  toFun j := (count A D k j : ℝ) / (j : ℝ)
  map_zero' := by simp

lemma density_eq (A D : Finset ℤ) (k j : ℕ) :
    density A D k j = (count A D k j : ℝ) / (j : ℝ) := rfl

lemma density_mult (A D : Finset ℤ) (k : ℕ) :
    (density A D k).IsMultiplicative := by
  constructor
  · simp only [density_eq, count_one, Nat.cast_one, div_one]
  · intro m n hmn
    simp only [density_eq, count_mul A D k m n hmn, Nat.cast_mul, mul_div_mul_comm]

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


lemma roots_local {A D : Finset ℤ} {k p t : ℕ} (hp : p.Prime)
    (hk : (k : ZMod p) = if p ≤ t then 1 else 0) (x : ZMod p) :
    poly A D k x = 0 ↔ (∃ a ∈ A, x = -(a : ZMod p)) ∨ (p ≤ t ∧ ∃ a ∈ D, x = -(a : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  unfold poly
  rw [hk]
  by_cases h : p ≤ t
  · simp [h, mul_eq_zero, prod_eq_zero_iff, eq_neg_iff_add_eq_zero]
  · simp [h, prod_eq_zero_iff, eq_neg_iff_add_eq_zero]

lemma density_prime {A D : Finset ℤ} {k p t : ℕ} (hp : p.Prime)
    (hd : ¬p ∣ discr (A ∪ D)) (hz : Disjoint A D)
    (hk : (k : ZMod p) = if p ≤ t then 1 else 0) :
    density A D k p = rho t A.card D.card p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [density_eq, count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : p ≤ t
  · have e : (univ.filter fun x : ZMod p => poly A D k x = 0) =
        (A ∪ D).image (fun a : ℤ => -(a : ZMod p)) := by
      ext x
      simp [roots_local hp hk, h, image_union, eq_comm]
    rw [e,card_image_of_injOn (negShiftInj hd),card_union_of_disjoint hz]
    simp [rho, h]
  · have e : (univ.filter fun x : ZMod p => poly A D k x = 0) =
        A.image (fun a : ℤ => -(a : ZMod p)) := by
      ext x
      simp [roots_local hp hk, h, eq_comm]
    have inj : Set.InjOn (fun a : ℤ => -(a : ZMod p)) (↑A : Set ℤ) :=
      (negShiftInj hd).mono (fun _ ha => mem_union_left _ ha)
    rw [e,card_image_of_injOn inj]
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

lemma local_discrepancy (A D : Finset ℤ) (k n j : ℕ) [NeZero j] :
    |(((Ico 0 n).filter fun x => j ∣ value A D k x).card : ℝ) -
      density A D k j * ((Ico 0 n).card : ℝ)| ≤ (j : ℝ) := by
  let F := fun x : ZMod j => poly A D k x = 0
  have e : ((Ico 0 n).filter fun x => j ∣ value A D k x) =
      ((Ico 0 n).filter fun x : ℕ => F (x : ZMod j)) :=
    filter_congr fun x _ => value_dvd _ _ _ _ _
  have c : count A D k j = (univ.filter F).card := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have B : (univ.filter F).card ≤ j := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  rw [e, density_eq, c, Nat.card_Ico, Nat.sub_zero]
  refine le_trans ?_ (Nat.cast_le.mpr B)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy j F 0 n


def avoids (A D : Finset ℤ) (y t x : ℕ) : Prop :=
  (∀ a ∈ A, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a) ∧
    ∀ a ∈ D, ∀ p ∈ t.primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a

lemma include_avoids {A D : Finset ℤ} {y t x k : ℕ}
    (hk : ∀ p ∈ good y (discr (A ∪ D)), (k : ZMod p) = if p ≤ t then 1 else 0)
    (hx : avoids A D y t x) :
    (∏ p ∈ good y (discr (A ∪ D)), p).Coprime (value A D k x) := by
  apply Nat.Coprime.prod_left
  intro p hp
  have h := goodPrime hp
  rw [h.coprime_iff_not_dvd, value_dvd, roots_local h (hk p hp)]
  rintro (⟨a,ha,e⟩ | ⟨hle,a,ha,e⟩)
  · apply hx.1 a ha p (mem_filter.mp hp).1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast]
    exact eq_neg_iff_add_eq_zero.mp e
  · apply hx.2 a ha p (Nat.mem_primesLE.mpr ⟨hle,h⟩)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast]
    exact eq_neg_iff_add_eq_zero.mp e

lemma buildSieve (A D : Finset ℤ) (n y t : ℕ) (hu : 0 < A.card) (hr : A.card+D.card ≤ 11) (hz : Disjoint A D) :
    ∃ S : BoundingSieve, S.prodPrimes = ∏ p ∈ good y (discr (A ∪ D)), p ∧
      (∀ p ∈ good y (discr (A ∪ D)), S.nu p = rho t A.card D.card p) ∧
      (∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ)) ∧
      S.totalMass = n ∧
      ∀ T : Finset ℕ, (∀ x ∈ T, x < n ∧ avoids A D y t x) →
        (T.card : ℝ) ≤ S.siftedSum := by
  let d := discr (A ∪ D)
  let P := ∏ p ∈ good y d, p
  obtain ⟨k, hk⟩ := chooseK y t d
  have hP : Squarefree P := goodSquarefree y d
  have loc (p) (hp : p ∈ good y d) : density A D k p = rho t A.card D.card p :=
    density_prime (goodPrime hp) (mem_filter.mp hp).2.2 hz (hk p hp)
  have hpos (p) (h : p.Prime) (hp : p ∣ P) : 0 < density A D k p := by
    rw [loc p (goodMem h hp), rho]
    have hp' : (0:ℝ) < p := by exact_mod_cast h.pos
    split <;> positivity
  have hlt (p) (h : p.Prime) (hp : p ∣ P) : density A D k p < 1 := by
    have hm := goodMem h hp
    have hsum : (A.card:ℝ) + D.card ≤ 11 := by exact_mod_cast hr
    have h11 : (11:ℝ) < p := by exact_mod_cast (mem_filter.mp hm).2.1
    rw [loc p hm, rho, div_lt_one (by linarith : (0:ℝ) < p)]
    split <;> linarith [Nat.cast_nonneg (α := ℝ) D.card]
  refine ⟨PrimePairSieve.imageSieve (Ico 0 n) (value A D k) P hP (density A D k)
    (density_mult A D k) hpos hlt, rfl, loc, ?_, ?_, ?_⟩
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
private lemma weightedNormalizer (S : BoundingSieve) (y R U r d z : ℕ)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho R U r p) :
    normalizer S z = ∑ t ∈ (good y d).powerset,
      if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, rho R U r p / (1-rho R U r p) else 0 := by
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
  have id : S.selbergTerms (idx t) = ∏ p ∈ t, rho R U r p / (1-rho R U r p) := by
    rw [BoundingSieve.selbergTerms_apply,fac t mt]
    unfold idx
    rw [S.nu_mult.map_prod_of_prime t primes,← prod_mul_distrib]
    apply prod_congr rfl
    intro p u
    rw [hn p (mem_powerset.mp mt u),div_eq_mul_inv]
  rw [id]

private lemma wt_pos (y R U r d p : ℕ) (hu : 0 < U) (hr : U+r ≤ 11) (m : p ∈ good y d) :
    0 < rho R U r p ∧ rho R U r p < 1 := by
  have hsum : (U:ℝ) + r ≤ 11 := by exact_mod_cast hr
  have q : (11:ℝ) < p := by exact_mod_cast (mem_filter.mp m).2.1
  have pos : (0:ℝ) < p := by linarith
  unfold rho
  split <;> constructor
  · positivity
  · exact (div_lt_one pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
  · positivity
  · exact (div_lt_one pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])

private lemma wt_mass (y R U r d : ℕ) (hu : 0 < U) (hr : U+r ≤ 11) : 0 < mass y R U r d := by
  apply prod_pos
  intro p m
  obtain ⟨a,b⟩ := wt_pos y R U r d p hu hr m
  exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))

open SelbergOptimal in
private lemma retainHalf (S : BoundingSieve) (y R U r d : ℕ) (hy : 2 ≤ y) (hu : 0 < U) (hr : U+r ≤ 11)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho R U r p) :
    mass y R U r d ≤ 2 * normalizer S (y^44) := by
  let T := (good y d).powerset
  let W := fun p => rho R U r p / (1-rho R U r p)
  let V := fun t : Finset ℕ => ∏ p ∈ t, W p
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have ppos (p : ℕ) (m : p ∈ good y d) : 0 < W p := by
    obtain ⟨a,b⟩ := wt_pos y R U r d p hu hr m
    exact div_pos a (sub_pos.mpr b)
  have nonneg (t : Finset ℕ) (m : t ∈ T) : 0 ≤ V t :=
    prod_nonneg fun p u => (ppos p (mem_powerset.mp m u)).le
  have prime (t : Finset ℕ) (m : t ∈ T) (p : ℕ) (u : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp (mem_powerset.mp m u)).1
  have total : (∑ t ∈ T, V t) = mass y R U r d := (prod_one_add _).symm
  have heavy (t : Finset ℕ) (m : t ∈ T) :
      (if y^44 < idx t then V t else 0)*(44*Real.log y) ≤ V t * Real.log (idx t) := by
    have pos : 0 < idx t := prod_pos fun p u => (prime t m p u).pos
    split
    · rename_i gt
      apply mul_le_mul_of_nonneg_left _ (nonneg t m)
      have l := Real.log_le_log (show (0:ℝ) < ((y^44:ℕ):ℝ) by positivity)
        (show ((y^44:ℕ):ℝ) ≤ idx t by exact_mod_cast gt.le)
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
  have bound : (∑ p ∈ good y d, W p / (1+W p) * Real.log p) ≤ 22 * Real.log y := by
    calc
      _ ≤ ∑ p ∈ good y d, 11*(Real.log p / p) := by
        apply sum_le_sum
        intro p m
        have a := (wt_pos y R U r d p hu hr m).2
        have b := ppos p m
        have one : (1:ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp m).1).one_le
        have ratio : W p / (1+W p) = rho R U r p := by
          unfold W at b ⊢
          field_simp
          ring
        rw [ratio,div_eq_mul_inv (Real.log p)]
        unfold rho
        rw [div_eq_mul_inv,mul_assoc,mul_comm (p:ℝ)⁻¹]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.log_nonneg one) (by positivity))
        have hsum : (U:ℝ) + r ≤ 11 := by exact_mod_cast hr
        split <;> linarith [Nat.cast_nonneg (α := ℝ) r]
      _ ≤ ∑ p ∈ y.primesLE, 11*(Real.log p / p) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p m _
        have one : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE m).one_le
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg one) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [CentralSelberg.weighted_harmonic y (by omega)]
  have upper : (∑ t ∈ T, V t * Real.log (idx t)) ≤ mass y R U r d * (22*Real.log y) := by
    calc
      _ = ∑ t ∈ (good y d).powerset, (∏ p ∈ t, W p) * (∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t m => by rw [logIdx t m])
      _ = _ := moment
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (wt_mass y R U r d hu hr).le
  have tail : (∑ t ∈ T, if y^44 < idx t then V t else 0) =
      mass y R U r d - normalizer S (y^44) := by
    rw [← total,weightedNormalizer S y R U r d (y^44) hp hn,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : idx t ≤ y^44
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
lemma sieveBound (S : BoundingSieve) (y R U r d : ℕ) (hy : 2 ≤ y) (hu : 0 < U) (hr : U+r ≤ 11)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho R U r p)
    (hm : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ))
    (ht : 0 ≤ S.totalMass) :
    S.siftedSum ≤ 2 * S.totalMass / mass y R U r d + (y:ℝ)^176 := by
  let z := y^44
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have env : ∀ a ∈ S.prodPrimes.divisors, ∀ b ∈ S.prodPrimes.divisors,
      |S.rem (Nat.lcm a b)| ≤ (a:ℝ) * b := by
    intro a ha b hb
    have ab := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    refine (hm _ ab).trans ?_
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
      (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd_mul a b)
  refine (siftedSum_le S hz).trans (add_le_add ?_ ?_)
  · rw [div_le_div_iff₀ (normalizer_pos S hz) (wt_mass y R U r d hu hr)]
    calc
      _ ≤ S.totalMass * (2 * normalizer S z) :=
        mul_le_mul_of_nonneg_left (retainHalf S y R U r d hy hu hr hp hn) ht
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

lemma counted (A D : Finset ℤ) (n y t : ℕ) (hu : 0 < A.card) (hr : A.card+D.card ≤ 11)
    (hz : Disjoint A D) (hy : 2 ≤ y) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x < n ∧ (∀ a ∈ A, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a) ∧
      ∀ a ∈ D, ∀ p ∈ t.primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a) :
    (T.card:ℝ) ≤ 2 * (n:ℝ) / mass y t A.card D.card (discr (A ∪ D)) + (y:ℝ)^176 := by
  obtain ⟨S,hp,hn,hm,eq,sub⟩ := buildSieve A D n y t hu hr hz
  have h := sieveBound S y t A.card D.card (discr (A ∪ D)) hy hu hr hp hn hm
    (eq.symm ▸ Nat.cast_nonneg n)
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
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
  let L := Real.log n
  let y := ⌊Real.exp (L/512)⌋₊
  let t := ⌊Real.exp (Real.sqrt L)⌋₊
  2 ≤ y ∧ 4*y < n ∧ t ≤ y ∧
  ∀ A D : Finset ℤ, ((A.card = 3 ∧ D.card = 8) ∨ (A.card = 4 ∧ D.card = 6)) →
    (∀ a ∈ A ∪ D, |a| ≤ 2*(n:ℤ)) →
    8 * (2 * (n:ℝ) / mass y t A.card D.card (discr (A ∪ D)) + (y:ℝ)^176)
        * L^((7:ℝ) - ε) ≤ n

def mixedClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
  let L := Real.log n
  let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
  let A := I.filter Nat.Prime
  let B := I.filter fun x => (n-x).Prime
  let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
  ∀ T : Finset ℕ, T ⊆ A → ∀ R D : Finset ℤ, Disjoint R D →
    ((R.card = 2 ∧ D.card = 8) ∨ (R.card = 3 ∧ D.card = 6)) →
    (∀ x ∈ T, ∀ a ∈ R, ∃ z ∈ B, (x:ℤ) + a = z) →
    (∀ x ∈ T, ∀ a ∈ D, ∃ z ∈ U, (x:ℤ) + a = z) →
    8 * (T.card:ℝ) * L^((7:ℝ) - ε) ≤ n

section
open Filter

private lemma scaleCostOne (d : ℕ) : 1 ≤ cost d :=
  one_le_prod₀ fun p hp => costBoost_one p (Nat.prime_of_mem_primeFactors hp)

private def scaleEuler (y d : ℕ) := ∏ p ∈ good y d, costBoost p

private lemma scaleEulerPos (y d : ℕ) : 0 < scaleEuler y d :=
  prod_pos fun p hp => zero_lt_one.trans_le (costBoost_one p (goodPrime hp))

private lemma scaleEulerBound (y d : ℕ) (hd : 0 < d) :
    Real.log ((y:ℝ)+1) ≤ scaleEuler y d * cost ((11:ℕ).factorial*d) := by
  let B := y.primesLE.filter fun p => ¬ (11 < p ∧ ¬ p ∣ d)
  have sub : B ⊆ ((11:ℕ).factorial*d).primeFactors := by
    intro p hp
    obtain ⟨pm,pe⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primesLE pm
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,(Nat.mul_pos (Nat.factorial_pos 11) hd).ne'⟩
    by_cases hv : p ∣ d
    · exact dvd_mul_of_dvd_right hv _
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial pp.pos (by omega)) _
  have corr : (∏ p ∈ B, costBoost p) ≤ cost ((11:ℕ).factorial*d) :=
    prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costBoost_one p (Nat.prime_of_mem_primeFactors (sub hp))))
      (fun p hp _ => costBoost_one p (Nat.prime_of_mem_primeFactors hp))
  apply (CentralSelberg.harmonic_product y).trans
  change (∏ p ∈ y.primesLE, costBoost p) ≤ _
  rw [← prod_filter_mul_prod_filter_not y.primesLE (fun p => 11 < p ∧ ¬ p ∣ d)]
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

private lemma scaleMass (y t u r d : ℕ) (ht : t ≤ y) (hr : u+r ≤ 11) (hd : 0 < d) :
    0 < mass y t u r d ∧
    Real.log ((y:ℝ)+1)^u * Real.log ((t:ℝ)+1)^r ≤
      cost ((11:ℕ).factorial*d)^11 * mass y t u r d := by
  have eq : good t d = (good y d).filter (fun p => p ≤ t) := by
    ext p
    simp only [good, mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans ht,h.1.2⟩,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
  have bound : scaleEuler y d ^ u * scaleEuler t d ^ r ≤ mass y t u r d := by
    unfold scaleEuler mass
    rw [eq, ← prod_pow, ← prod_pow, prod_filter, ← prod_mul_distrib]
    apply prod_le_prod₀
    · intro p hp
      have := zero_lt_one.trans_le (costBoost_one p (goodPrime hp))
      split <;> positivity
    · intro p hp
      have h11 := (mem_filter.mp hp).2.1
      by_cases h : p ≤ t
      · simpa only [rho,ite_eq_left h,Nat.cast_add,pow_add] using
          scaleFactor (u+r) p (goodPrime hp) (by omega)
      · simpa only [rho,ite_eq_right h,mul_one] using
          scaleFactor u p (goodPrime hp) (by omega)
  have pm := (mul_pos (pow_pos (scaleEulerPos y d) u) (pow_pos (scaleEulerPos t d) r)).trans_le bound
  have pc := scaleCostOne ((11:ℕ).factorial*d)
  have py := scaleEulerPos y d
  refine ⟨pm, ?_⟩
  calc
    _ ≤ (scaleEuler y d * cost ((11:ℕ).factorial*d))^u *
          (scaleEuler t d * cost ((11:ℕ).factorial*d))^r :=
      mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg (by simp)) (scaleEulerBound y d hd) _)
        (pow_le_pow_left₀ (Real.log_nonneg (by simp)) (scaleEulerBound t d hd) _)
        (pow_nonneg (Real.log_nonneg (by simp)) _)
        (pow_nonneg (mul_nonneg py.le (zero_le_one.trans pc)) _)
    _ = cost ((11:ℕ).factorial*d)^(u+r) * (scaleEuler y d ^ u * scaleEuler t d ^ r) := by
      rw [mul_pow,mul_pow,pow_add]
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ pc (by omega)) bound
      (mul_nonneg (pow_nonneg py.le _) (pow_nonneg (scaleEulerPos t d).le _))
      (pow_nonneg (zero_le_one.trans pc) _)

/- Excluding all primes up to 11 and all prime divisors of the discriminant
   costs at most a power of the iterated logarithm. -/
private lemma scaleDisc (n : ℕ) (hn : 1024 ≤ n) (hf : (11:ℕ).factorial ≤ n) (hl : 16 ≤ Real.log n) (D : Finset ℤ)
    (hr : D.card ≤ 11) (ha : ∀ a ∈ D, |a| ≤ 2*(n:ℤ)) :
    Real.log ((11:ℕ).factorial * discr D : ℕ) ≤ (Real.log n)^3 := by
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
  have total : (11:ℕ).factorial * discr D ≤ n^243 := by
    rw [← pow_mul, ← pow_mul] at bd
    have ex : 2*(D.card*D.card) ≤ 242 := by nlinarith
    exact (Nat.mul_le_mul hf (bd.trans (Nat.pow_le_pow_right (by omega) ex))).trans_eq
      (pow_succ' n 242).symm
  have positive := Nat.mul_pos (Nat.factorial_pos 11) (discr_pos D)
  calc
    _ ≤ Real.log ((n:ℝ)^243) :=
      Real.log_le_log (by exact_mod_cast positive) (by exact_mod_cast total)
    _ ≤ _ := by
      rw [Real.log_pow,Nat.cast_ofNat]
      have sqr : 243 ≤ (Real.log n)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right sqr (Real.log_natCast_nonneg n)]

private lemma scaleSmall (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      16 * (Real.log n)^7 ≤ Real.sqrt n ∧
      ∀ d : ℕ, 0 < d → Real.log d ≤ (Real.log n)^3 →
        (32*512^4) * cost d ^ 11 ≤ (Real.log n)^ε := by
  obtain ⟨C,hC,N,hN⟩ := costBound
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_rpow_atTop (11:ℝ) he).bound
    (by positivity : 0 < 1/((32*512^4)*C^11))
  have err := (isLittleO_log_rpow_rpow_atTop (7:ℝ)
    (by norm_num : (0:ℝ)<1/2)).bound (by positivity : 0 < (1:ℝ)/16)
  filter_upwards [eventually_ge_atTop N, lim.eventually_ge_atTop 1, lim.eventually small,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually err] with n hn hl hmain herr
  have l : 0 < Real.log n := zero_lt_one.trans_le hl
  have ll := Real.log_nonneg hl
  constructor
  · have es : (Real.log n)^7 ≤ 1/16 * Real.sqrt n := by
      simpa only [Real.norm_eq_abs,Real.rpow_ofNat,← Real.sqrt_eq_rpow,
        abs_of_nonneg (by positivity : 0 ≤ (Real.log n)^7),
        abs_of_nonneg (Real.sqrt_nonneg _)] using herr
    linarith only [es]
  intro d hd hu
  have sm : (Real.log (Real.log n))^11 ≤ 1/((32*512^4)*C^11) * (Real.log n)^ε := by
    simpa only [Real.norm_eq_abs, Real.rpow_ofNat,
      abs_of_nonneg (by positivity : 0 ≤ (Real.log (Real.log n))^11),
      abs_of_nonneg (Real.rpow_nonneg l.le ε)] using hmain
  calc
    _ ≤ (32*512^4)*(C*Real.log (Real.log n))^11 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (scaleCostOne d)) (hN n hn d hd hu) 11)
      (by norm_num)
    _ = ((32*512^4)*C^11) * Real.log (Real.log n)^11 := by ring
    _ ≤ ((32*512^4)*C^11) * (1/((32*512^4)*C^11) * (Real.log n)^ε) :=
      mul_le_mul_of_nonneg_left sm (by positivity)
    _ = _ := by field_simp

private lemma scaleCuts (n : ℕ) (hn : 1024 ≤ n) (hl : 512^2 ≤ Real.log n) :
    let L := Real.log n
    let y := ⌊Real.exp (L/512)⌋₊
    let t := ⌊Real.exp (Real.sqrt L)⌋₊
    2 ≤ y ∧ 4*y < n ∧ t ≤ y ∧ L ≤ 512 * Real.log ((y:ℝ)+1) ∧
    Real.sqrt L ≤ Real.log ((t:ℝ)+1) ∧ (y:ℝ)^176 ≤ Real.sqrt n := by
  intro L y t
  let u := Real.exp (L/512)
  have hu : 0 < u := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ L := Real.log_natCast_nonneg n
  have ht : 512 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hL).mpr hl
  have htu : Real.exp (Real.sqrt L) ≤ u := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.sq_sqrt hL]
  have hy : 2 ≤ y := by
    apply (Nat.le_floor_iff hu.le).mpr
    norm_num
    exact le_trans (by linarith [Real.add_one_le_exp (Real.sqrt L)]) htu
  have hu512 : u^512 = n := by
    unfold u
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show 512 * (L/512) = L by ring]
    exact Real.exp_log hn0
  have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have low := pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le hu.le : (y:ℝ) ≤ u) 512
  have high := pow_le_pow_left₀ hu.le (Nat.lt_floor_add_one u).le 512
  rw [hu512] at low high
  refine ⟨hy,?_,Nat.floor_mono htu,?_,?_,?_⟩
  · have hy2 : (2:ℝ) ≤ y := by exact_mod_cast hy
    have lt : 4 < (y:ℝ)^3 := lt_of_lt_of_le (by norm_num : (4:ℝ) < 2^3)
      (pow_le_pow_left₀ (by norm_num) hy2 _)
    have ly : 4 * (y:ℝ) < (n:ℝ) := by
      apply (mul_lt_mul_of_pos_right lt (by linarith : (0:ℝ) < y)).trans_le
      rw [← pow_succ]
      exact (pow_le_pow_right₀ hy1 (by decide : 4 ≤ 512)).trans low
    exact_mod_cast ly
  · simpa only [Real.log_pow,Nat.cast_ofNat,y,u,L] using Real.log_le_log hn0 high
  · exact (Real.log_exp _).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) (Nat.lt_floor_add_one _).le)
  · apply (Real.le_sqrt (by positivity) hn0.le).mpr
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hy1 (by decide : 176*2 ≤ 512)).trans low

private lemma scaleMain (L ε : ℝ) (y t u r d : ℕ) (hL : 0 < L)
    (hy : L ≤ 512 * Real.log ((y:ℝ)+1))
    (ht : Real.sqrt L ≤ Real.log ((t:ℝ)+1)) (hty : t ≤ y)
    (hr : (u = 3 ∧ r = 8) ∨ (u = 4 ∧ r = 6)) (hd : 0 < d)
    (hc : (32*512^4) * cost ((11:ℕ).factorial*d) ^ 11 ≤ L^ε) :
    0 < mass y t u r d ∧
    32 * L^((7:ℝ)-ε) ≤ mass y t u r d := by
  obtain ⟨hm,bd⟩ := scaleMass y t u r d hty (by omega) hd
  have key : (7:ℝ) = (u:ℝ) + (1/2)*(r:ℝ) := by
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have eq : L^((7:ℝ)-ε) = L^u * Real.sqrt L ^ r / L^ε := by
    rw [key,Real.rpow_sub hL,Real.rpow_add hL,Real.rpow_natCast,
      Real.rpow_mul_natCast hL.le, ← Real.sqrt_eq_rpow]
  have pu : (512:ℝ)^u ≤ 512^4 := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨hm,?_⟩
  rw [eq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 32 * ((512 * Real.log ((y:ℝ)+1))^u * Real.log ((t:ℝ)+1)^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hL.le hy _)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht _) (by positivity)
        (pow_nonneg (hL.le.trans hy) _)) (by norm_num)
    _ = 32*512^u * (Real.log ((y:ℝ)+1)^u * Real.log ((t:ℝ)+1)^r) := by
      rw [mul_pow]
      ring
    _ ≤ 32*512^4 * (cost ((11:ℕ).factorial*d)^11 * mass y t u r d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left pu (by norm_num)) bd
        (mul_nonneg (pow_nonneg (Real.log_nonneg (by simp)) _)
          (pow_nonneg (Real.log_nonneg (by simp)) _)) (by positivity)
    _ = (32*512^4) * cost ((11:ℕ).factorial*d)^11 * mass y t u r d := by ring
    _ ≤ L^ε * mass y t u r d := mul_le_mul_of_nonneg_right hc hm.le
    _ = _ := mul_comm _ _

private lemma scaleFinish (L ε M : ℝ) (n y : ℕ) (hL : 1 ≤ L)
    (he : 0 < ε) (hm : 0 < M)
    (hy : (y:ℝ)^176 ≤ Real.sqrt n) (err : 16 * L^7 ≤ Real.sqrt n)
    (main : 32 * L^((7:ℝ)-ε) ≤ M) :
    8 * (2 * (n:ℝ) / M + (y:ℝ)^176) * L^((7:ℝ)-ε) ≤ (n:ℝ) := by
  let W := L^((7:ℝ)-ε)
  have l := zero_lt_one.trans_le hL
  have wt : W ≤ L^7 := by
    rw [← Real.rpow_natCast L 7,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hL (sub_le_self _ he.le)
  have ma : 16 * (2 * (n:ℝ) / M) * W ≤ n := by
    calc
      _ = ((n:ℝ)/M) * (32 * W) := by ring
      _ ≤ ((n:ℝ)/M) * M := mul_le_mul_of_nonneg_left main (by positivity)
      _ = _ := div_mul_cancel₀ _ hm.ne'
  have er : 16 * (y:ℝ)^176 * W ≤ n := by
    have hw : 0 ≤ W := by unfold W; positivity
    calc
      _ = (y:ℝ)^176 * (16*W) := by ring
      _ ≤ Real.sqrt n * Real.sqrt n :=
        mul_le_mul hy ((mul_le_mul_of_nonneg_left wt (by norm_num : (0:ℝ) ≤ 16)).trans err)
          (by positivity) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)
  change 8 * (2 * (n:ℝ) / M + (y:ℝ)^176) * W ≤ _
  linarith only [ma,er]

lemma scales : rawClaim := by
  intro ε he
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [scaleSmall ε he,lim.eventually_ge_atTop (512^2),
    eventually_ge_atTop (11:ℕ).factorial] with n hs hl hf
  intro hn L y t
  obtain ⟨hy2,hyn,hty,hy,ht,hy176⟩ := scaleCuts n hn hl
  refine ⟨hy2,hyn,hty,?_⟩
  intro A D hr ha
  have hL : 16 ≤ L := (by norm_num : (16:ℝ) ≤ 512^2).trans hl
  have sz : (A ∪ D).card ≤ 11 := (card_union_le A D).trans (by omega)
  have sm := hs.2 _ (Nat.mul_pos (Nat.factorial_pos 11) (discr_pos (A ∪ D)))
    (scaleDisc n hn hf hL (A ∪ D) sz ha)
  obtain ⟨hm,main⟩ := scaleMain L ε y t A.card D.card _ (by linarith) hy ht hty hr
    (discr_pos (A ∪ D)) sm
  exact scaleFinish L ε _ n y (by linarith) he hm hy176 hs.1 main

end

lemma connect (raw : rawClaim) : mixedClaim := by
  intro ε he
  obtain ⟨n₀,hn₀⟩ := raw ε he
  refine ⟨n₀, ?_⟩
  intro n hn h1024 L I A B U T hT R D dis hD hb hz
  have hl : 0 ≤ L := Real.log_natCast_nonneg n
  rcases T.eq_empty_or_nonempty with h | ⟨u,hu⟩
  · rw [h,card_empty,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  let y := ⌊Real.exp (L/512)⌋₊
  let t := ⌊Real.exp (Real.sqrt L)⌋₊
  obtain ⟨hy,hyn,_,H⟩ := hn₀ n hn h1024
  let shift := fun S : Finset ℤ => S.image (fun a => a - (n:ℤ))
  let F : Finset ℤ := insert 0 (shift R)
  have cr (S : Finset ℤ) : (shift S).card = S.card := by
    apply card_image_of_injective
    intro a b e
    change a - (n:ℤ) = b - (n:ℤ) at e
    omega
  have rangeRD (a : ℤ) (ha : a ∈ shift R ∪ shift D) :
      -(2*(n:ℤ)) ≤ a ∧ a < 0 := by
    have hu' := (mem_filter.mp (mem_filter.mp (hT hu)).1).2.2
    rcases mem_union.mp ha with h | h
    · obtain ⟨b,hb',rfl⟩ := mem_image.mp h
      obtain ⟨z,hm,e⟩ := hb u hu b hb'
      have uz := (mem_filter.mp (mem_filter.mp hm).1).2.2
      omega
    · obtain ⟨b,hb',rfl⟩ := mem_image.mp h
      obtain ⟨z,hm,e⟩ := hz u hu b hb'
      have uz := (mem_filter.mp (mem_filter.mp hm).1).2.2
      omega
  have nz : (0:ℤ) ∉ shift R ∪ shift D := fun h => lt_irrefl _ (rangeRD _ h).2
  have cf : F.card = R.card + 1 := by
    unfold F
    rw [card_insert_of_notMem (fun h => nz (mem_union_left _ h)),cr]
  have cd := cr D
  have sizes : (F.card = 3 ∧ (shift D).card = 8) ∨
      (F.card = 4 ∧ (shift D).card = 6) := by omega
  have sep : Disjoint F (shift D) := by
    apply disjoint_left.mpr
    intro a ha hd
    rcases mem_insert.mp ha with rfl | h
    · exact nz (mem_union_right _ hd)
    obtain ⟨b,hb',rfl⟩ := mem_image.mp h
    obtain ⟨c,hc,e⟩ := mem_image.mp hd
    have eq : c = b := by omega
    exact disjoint_left.mp dis hb' (eq ▸ hc)
  have bd (a : ℤ) (ha : a ∈ F ∪ shift D) : |a| ≤ 2*(n:ℤ) := by
    by_cases e : a = 0
    · rw [e,abs_zero]
      positivity
    have m : a ∈ shift R ∪ shift D := by
      rcases mem_union.mp ha with h | h
      · exact mem_union_left _ ((mem_insert.mp h).resolve_left e)
      · exact mem_union_right _ h
    obtain ⟨h₁,h₂⟩ := rangeRD a m
    exact abs_le.mpr ⟨h₁,by omega⟩
  refine le_trans ?_ (H F (shift D) sizes bd)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (Real.rpow_nonneg hl _)
  apply counted F (shift D) n y t (by omega) (by omega) sep hy T
  intro x hx
  obtain ⟨hI,hxprime⟩ := mem_filter.mp (hT hx)
  obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hI).2
  refine ⟨by omega, ?_, ?_⟩
  · intro a ha p hp hpa
    obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp hp
    have hyx : 4*y < n := hyn
    have avoid (m : ℕ) (hm : m.Prime) (hlt : p < m) : ¬ p ∣ m := by
      intro hpm
      rcases (Nat.dvd_prime hm).mp hpm with h | h
      · exact hp₂.ne_one h
      · omega
    rcases mem_insert.mp ha with rfl | h
    · rw [add_zero,Int.natCast_dvd_natCast] at hpa
      exact avoid x hxprime (by omega) hpa
    obtain ⟨b,hb',rfl⟩ := mem_image.mp h
    obtain ⟨z,hm,e⟩ := hb x hx b hb'
    obtain ⟨hzi,hprime⟩ := mem_filter.mp hm
    have hzn := (mem_filter.mp hzi).2.2
    have eq : (x:ℤ) + (b - (n:ℤ)) = -((n-z:ℕ):ℤ) := by omega
    rw [eq,dvd_neg,Int.natCast_dvd_natCast] at hpa
    exact avoid (n-z) hprime (by omega) hpa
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

lemma gqShiftCard (P Q : Finset ℕ) (s : ℤ)
    (h : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) :
    P.card = Q.card := by
  have him : P.image (fun p : ℕ => (p:ℤ)+s) = Q.image (fun q : ℕ => (q:ℤ)) := by
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨p,hp,he⟩
      obtain ⟨q,hq,hq'⟩ := (h z).mp ⟨p,hp,he.symm⟩
      exact ⟨q,hq,hq'.symm⟩
    · rintro ⟨q,hq,he⟩
      obtain ⟨p,hp,hp'⟩ := (h z).mpr ⟨q,hq,he.symm⟩
      exact ⟨p,hp,hp'.symm⟩
  have he := congrArg Finset.card him
  have hp : Function.Injective (fun p : ℕ => (p:ℤ)+s) := by
    intro x y hxy
    exact Int.ofNat_inj.mp (add_right_cancel hxy)
  have hq : Function.Injective (fun p : ℕ => (p:ℤ)) := fun _ _ e => Int.ofNat_inj.mp e
  rwa [card_image_of_injective _ hp, card_image_of_injective _ hq] at he

lemma gqSupport (P E B : Finset ℕ) (D : Finset ℤ) (w : ℕ → ℝ) (v : ℤ → ℝ)
    (hb : ∀ x ∈ E, w x ≤ 1)
    (hr : ∀ x ∈ E, w x = ∑ j ∈ D, if ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j then v j else 0) :
    ∑ x ∈ E ∩ B, w x ≤
    ∑ j ∈ D, ((P.filter fun p : ℕ => ∃ z ∈ B, (p:ℤ)+j = z).card:ℝ) := by
  let T := fun j : ℤ => P.filter fun p : ℕ => ∃ z ∈ B, (p:ℤ)+j = z
  let S := (E ∩ B).filter fun x => w x ≠ 0
  let A := fun j : ℤ => (T j).image fun p : ℕ => ((p:ℤ)+j).toNat
  have hcov : S ⊆ D.biUnion A := by
    intro x hx
    obtain ⟨hx',hw⟩ := mem_filter.mp hx
    obtain ⟨he,hb'⟩ := mem_inter.mp hx'
    have hrep : ∃ j ∈ D, ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j := by
      by_contra hn
      apply hw
      rw [hr x he]
      refine sum_eq_zero fun j hj => ?_
      have hno : ¬ ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j := fun h => hn ⟨j,hj,h⟩
      simp only [hno, ↓reduceIte]
    obtain ⟨j,hj,p,hp,heq⟩ := hrep
    exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,x,hb',heq.symm⟩,
      by rw [← heq, Int.toNat_natCast]⟩⟩
  have hcard : S.card ≤ ∑ j ∈ D, (T j).card :=
    ((card_le_card hcov).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)
  calc
    _ = ∑ x ∈ S, w x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx hxn
      exact by_contra fun hn => hxn (mem_filter.mpr ⟨hx, hn⟩)
    _ ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum fun x hx => hb x (mem_inter.mp (mem_filter.mp hx).1).1
    _ = (S.card:ℝ) := by simp
    _ ≤ ∑ j ∈ D, ((T j).card:ℝ) := by exact_mod_cast hcard

lemma gqMain (hs : mixedClaim) : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
∀ D : Finset ℤ, (∀ j ∈ D, s-j ∈ D ∧ ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j) →
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let tr := fun (x : ℕ) (j : ℤ) => ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j
let repr := fun (C : Finset ℤ) (v : ℤ → ℝ) (x : ℕ) =>
 ∑ j ∈ C, if tr x j then v j else 0
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
(∀ w, valid w → ∃ v : ℤ → ℝ, (∀ j ∈ D, 0 ≤ v j ∧ v j = v (s-j)) ∧
  ∀ x ∈ E, w x = repr D v x) →
∀ f t i : ℝ, opt E f t i → i < t → t < f →
  min (P.card:ℝ) f * L^((7:ℝ)-ε) ≤ n) := by
  intro ε hε
  obtain ⟨n₀, hs'⟩ := hs ε hε
  refine ⟨n₀, ?_⟩
  intro n hn₀ hn _ L I A B U P Q hpne hPA hB hQA s hs0 hshift E D hD M J opt tr repr
    valid hr f t i ho hit htf
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hPQ : Disjoint P Q := hQA.symm.mono_left hPA
  have hPE : Disjoint (P ∪ Q) E := by
    refine disjoint_left.mpr ?_
    intro x hx hxe
    apply (mem_sdiff.mp hxe).2
    rcases mem_union.mp hx with hp | hq
    · exact mem_union_left _ (mem_union_right _ hp)
    · exact mem_union_right _ hq
  have hsub : P ∪ Q ∪ E ⊆ Icc 0 n := by
    intro x hx
    have hxI : x ∈ I := by
      rcases mem_union.mp hx with hpq | he
      · exact (mem_filter.mp (hB hpq)).1
      · exact (mem_filter.mp (mem_sdiff.mp he).1).1
    exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp (mem_filter.mp hxI).1).2⟩
  have hseven := (Conjectures.TriangleLogSaving.Gq02 n P Q E hsub hPQ hPE hpne
    (gqShiftCard P Q s hshift) s hs0 hshift B D hD hr f t i ho hit htf).1
  have hzero : 0 ∉ D := by
    intro hz
    obtain ⟨p, hp⟩ := hpne
    obtain ⟨x,hx,he⟩ := (hD 0 hz).2 p hp
    have hxp : x = p := by omega
    exact disjoint_left.mp hPE (mem_union_left _ hp) (hxp ▸ hx)
  have hsD : s ∉ D := by
    intro h
    exact hzero (by simpa using (hD s h).1)
  have hdis : Disjoint ({0,s} : Finset ℤ) D := by
    refine disjoint_left.mpr ?_
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hzero
    · exact hsD
  have hbase : ∀ x ∈ P, ∀ a ∈ ({0,s} : Finset ℤ), ∃ z ∈ B, (x:ℤ) + a = z := by
    intro x hx a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨x,hB (mem_union_left _ hx),add_zero _⟩
    · obtain ⟨q,hq,he⟩ := (hshift _).mp ⟨x,hx,rfl⟩
      exact ⟨q,hB (mem_union_right _ hq),he⟩
  have hrough : ∀ x ∈ P, ∀ a ∈ D, ∃ z ∈ U, (x:ℤ) + a = z := by
    intro x hx a ha
    obtain ⟨z,hz,he⟩ := (hD a ha).2 x hx
    exact ⟨z,(mem_sdiff.mp hz).1,he.symm⟩
  let Z := L^((7:ℝ)-ε)
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  by_cases hlarge : 8 ≤ D.card
  · obtain ⟨D',hsub',hcard⟩ := exists_subset_card_eq hlarge
    have htwo : ({0,s} : Finset ℤ).card = 2 := by simp [card_insert_of_notMem, hs0.symm]
    have haux : 8 * (P.card:ℝ) * Z ≤ n := hs' n hn₀ hn P hPA {0,s} D'
      (hdis.mono_right hsub') (Or.inl ⟨htwo,hcard⟩) hbase
      (fun x hx a ha => hrough x hx a (hsub' ha))
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ.le)
    linarith only [haux, show (0 : ℝ) ≤ n by positivity]
  have hcard : D.card = 7 := by omega
  let T := fun j : ℤ => P.filter fun p : ℕ => ∃ z ∈ B, (p:ℤ)+j = z
  have hbound : ∀ j ∈ D, 8 * ((T j).card:ℝ) * Z ≤ n := by
    intro j hj
    have hT : T j ⊆ P := filter_subset _ _
    have hR : ({j,0,s} : Finset ℤ).card = 3 := by
      have hj0 : j ≠ 0 := by rintro rfl; exact hzero hj
      have hjs : j ≠ s := by rintro rfl; exact hsD hj
      simp [card_insert_of_notMem, hs0.symm, hj0, hjs]
    have hdis' : Disjoint ({j,0,s} : Finset ℤ) (D.erase j) := by
      refine disjoint_left.mpr ?_
      intro a ha hea
      obtain ⟨hne,haD⟩ := mem_erase.mp hea
      rcases mem_insert.mp ha with he | h
      · exact hne he
      · exact disjoint_left.mp hdis h haD
    have h6 : (D.erase j).card = 6 := by rw [card_erase_of_mem hj,hcard]
    refine hs' n hn₀ hn (T j) (hT.trans hPA) {j,0,s} (D.erase j)
      hdis' (Or.inr ⟨hR,h6⟩) ?_ (fun x hx a ha => hrough x (hT hx) a (mem_erase.mp ha).2)
    intro x hx a ha
    rcases mem_insert.mp ha with rfl | h
    · exact (mem_filter.mp hx).2
    · exact hbase x (hT hx) a h
  obtain ⟨w,hw,hwf⟩ := ho.1
  obtain ⟨v,_,hv⟩ := hr w hw
  have hf : f ≤ ∑ j ∈ D, ((T j).card:ℝ) := by
    rw [← hwf]
    exact gqSupport P E B D w v (fun x hx => (hw.1 x hx).2) hv
  have htotal := sum_le_sum hbound
  rw [← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, hcard] at htotal
  norm_num at htotal
  apply le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hf) hZ.le)
  linarith only [htotal, show (0 : ℝ) ≤ n by positivity]
end
end SiftGQ

theorem Conjectures.TriangleLogSaving.Gq06 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
∀ D : Finset ℤ, (∀ j ∈ D, s-j ∈ D ∧ ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j) →
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let tr := fun (x : ℕ) (j : ℤ) => ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j
let repr := fun (C : Finset ℤ) (v : ℤ → ℝ) (x : ℕ) =>
 ∑ j ∈ C, if tr x j then v j else 0
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
(∀ w, valid w → ∃ v : ℤ → ℝ, (∀ j ∈ D, 0 ≤ v j ∧ v j = v (s-j)) ∧
  ∀ x ∈ E, w x = repr D v x) →
∀ f t i : ℝ, opt E f t i → i < t → t < f →
  min (P.card:ℝ) f * L^((7:ℝ)-ε) ≤ n) := by
  exact SiftGQ.gqMain (SiftGQ.connect SiftGQ.scales)

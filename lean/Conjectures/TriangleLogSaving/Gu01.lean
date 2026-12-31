import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

namespace SiftGU
noncomputable section

def good (y r d : ℕ) := y.primesLE.filter fun p => r < p ∧ ¬ p ∣ d

def rho (r p : ℕ) : ℝ := (r:ℝ) / (p:ℝ)

def mass (y r d : ℕ) : ℝ := ∏ p ∈ good y r d, (1 + rho r p / (1 - rho r p))

/- We use the finite Selberg image sieve of BinaryShiftShortMixedEnergy.
   At each remaining prime the residues of the shifts are all distinct. -/
def poly {R : Type} [CommRing R] (D : Finset ℤ) (x : R) : R :=
  ∏ a ∈ D, (x + (a : R))

def value (D : Finset ℤ) (x : ℕ) : ℕ := (poly D (x : ℤ)).natAbs

lemma value_dvd (D : Finset ℤ) (j x : ℕ) :
    j ∣ value D x ↔ poly D (x : ZMod j) = 0 := by
  unfold value
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [poly]

def count (D : Finset ℤ) (j : ℕ) :=
  Nat.card {x : ZMod j // poly D x = 0}

lemma count_mul (D : Finset ℤ) (m n : ℕ) (h : m.Coprime n) :
    count D (m*n) = count D m * count D n := by
  unfold count
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e := ZMod.chineseRemainder h
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change poly D x = 0 ↔ poly D (e x).1 = 0 ∧ poly D (e x).2 = 0
  have hx := e.injective.eq_iff (a := poly D x) (b := 0)
  simpa only [poly,map_prod,map_add,map_intCast,map_zero,Prod.ext_iff,
    Prod.fst_prod,Prod.snd_prod,Prod.fst_add,Prod.snd_add,Prod.fst_intCast,
    Prod.snd_intCast,Prod.fst_zero,Prod.snd_zero] using hx.symm

lemma count_one (D : Finset ℤ) : count D 1 = 1 := by
  let e : {x : ZMod 1 // poly D x = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  unfold count
  rw [Nat.card_congr e, Nat.card_zmod]

def density (D : Finset ℤ) : ArithmeticFunction ℝ where
  toFun j := (count D j : ℝ) / (j : ℝ)
  map_zero' := by simp

lemma density_eq (D : Finset ℤ) (j : ℕ) :
    density D j = (count D j : ℝ) / (j : ℝ) := rfl

lemma density_mult (D : Finset ℤ) :
    (density D).IsMultiplicative := by
  constructor
  · simp only [density_eq, count_one, Nat.cast_one, div_one]
  · intro m n hmn
    simp only [density_eq, count_mul D m n hmn, Nat.cast_mul, mul_div_mul_comm]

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

lemma roots_local (D : Finset ℤ) {p : ℕ} (hp : p.Prime) (x : ZMod p) :
    poly D x = 0 ↔ ∃ a ∈ D, x = -(a : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [poly,prod_eq_zero_iff,eq_neg_iff_add_eq_zero]

lemma density_prime {D : Finset ℤ} {p : ℕ} (hp : p.Prime) (hd : ¬p ∣ discr D) :
    density D p = rho D.card p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [density_eq,count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have e : (univ.filter fun x : ZMod p => poly D x = 0) =
      D.image fun a : ℤ => -(a : ZMod p) := by
    ext x
    simp [roots_local D hp,eq_comm]
  rw [e,card_image_of_injOn (negShiftInj hd)]
  rfl

lemma goodPrime {p y r d : ℕ} (h : p ∈ good y r d) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp h).1).2

lemma goodSquarefree (y r d : ℕ) : Squarefree (∏ p ∈ good y r d, p) := by
  apply (squarefree_primorial y).squarefree_of_dvd
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

lemma goodMem {p y r d : ℕ} (hp : p.Prime) (hd : p ∣ ∏ q ∈ good y r d, q) :
    p ∈ good y r d := by
  have eq := Nat.primeFactors_prod (s := good y r d) (fun q hq => goodPrime hq)
  rw [← eq]
  exact Nat.mem_primeFactors.mpr ⟨hp, hd, (goodSquarefree y r d).ne_zero⟩

lemma local_discrepancy (D : Finset ℤ) (n j : ℕ) [NeZero j] :
    |(((Ico 0 n).filter fun x => j ∣ value D x).card : ℝ) -
      density D j * ((Ico 0 n).card : ℝ)| ≤ (j : ℝ) := by
  let F := fun x : ZMod j => poly D x = 0
  have e : ((Ico 0 n).filter fun x => j ∣ value D x) =
      ((Ico 0 n).filter fun x : ℕ => F (x : ZMod j)) :=
    filter_congr fun x _ => value_dvd _ _ _
  have c : count D j = (univ.filter F).card := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have B : (univ.filter F).card ≤ j := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  rw [e, density_eq, c, Nat.card_Ico, Nat.sub_zero]
  refine le_trans ?_ (Nat.cast_le.mpr B)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy j F 0 n

def avoids (D : Finset ℤ) (y x : ℕ) : Prop :=
  ∀ a ∈ D, ∀ p ∈ y.primesLE, ¬ (p:ℤ) ∣ (x:ℤ) + a

lemma include_avoids {D : Finset ℤ} {y x : ℕ} (hx : avoids D y x) :
    (∏ p ∈ good y D.card (discr D), p).Coprime (value D x) := by
  apply Nat.Coprime.prod_left
  intro p hp
  have h := goodPrime hp
  rw [h.coprime_iff_not_dvd,value_dvd,roots_local D h]
  rintro ⟨a,ha,e⟩
  apply hx a ha p (mem_filter.mp hp).1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast]
  exact eq_neg_iff_add_eq_zero.mp e

lemma buildSieve (D : Finset ℤ) (n y : ℕ) (hr : 0 < D.card) :
    ∃ S : BoundingSieve, S.prodPrimes = ∏ p ∈ good y D.card (discr D), p ∧
      (∀ p ∈ good y D.card (discr D), S.nu p = rho D.card p) ∧
      (∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ)) ∧
      S.totalMass = n ∧
      ∀ T : Finset ℕ, (∀ x ∈ T, x < n ∧ avoids D y x) →
        (T.card : ℝ) ≤ S.siftedSum := by
  let d := discr D
  let P := ∏ p ∈ good y D.card d, p
  have hP : Squarefree P := goodSquarefree y D.card d
  have loc (p) (hp : p ∈ good y D.card d) : density D p = rho D.card p :=
    density_prime (goodPrime hp) (mem_filter.mp hp).2.2
  have hpos (p) (h : p.Prime) (hp : p ∣ P) : 0 < density D p := by
    rw [loc p (goodMem h hp),rho]
    exact div_pos (by exact_mod_cast hr) (by exact_mod_cast h.pos)
  have hlt (p) (h : p.Prime) (hp : p ∣ P) : density D p < 1 := by
    have hm := goodMem h hp
    rw [loc p hm,rho,div_lt_one (by exact_mod_cast h.pos : (0:ℝ) < p)]
    exact_mod_cast (mem_filter.mp hm).2.1
  refine ⟨PrimePairSieve.imageSieve (Ico 0 n) (value D) P hP (density D)
    (density_mult D) hpos hlt, rfl, loc, ?_, ?_, ?_⟩
  · intro j hj
    let : NeZero j := ⟨ne_zero_of_dvd_ne_zero hP.ne_zero hj⟩
    rw [PrimePairSieve.imageSieve_rem]
    exact local_discrepancy _ _ _
  · change (((Ico 0 n).card : ℝ)) = n
    rw [Nat.card_Ico, Nat.sub_zero]
  · intro T hT
    rw [PrimePairSieve.imageSieve_siftedSum, Nat.cast_le]
    refine card_le_card (fun x hx => mem_filter.mpr ?_)
    obtain ⟨hxn, hav⟩ := hT x hx
    exact ⟨mem_Ico.mpr ⟨Nat.zero_le _, hxn⟩, include_avoids hav⟩

/- This specializes the finite Selberg normalizer and first logarithmic
   moment argument of BinaryShiftShortMixedEnergy, CentralSelberg.retained,
   to an arbitrary positive number of roots and a varying set of excluded primes. -/
open SelbergOptimal in
private lemma weightedNormalizer (S : BoundingSieve) (y r d z : ℕ)
    (hp : S.prodPrimes = ∏ p ∈ good y r d, p)
    (hn : ∀ p ∈ good y r d, S.nu p = rho r p) :
    normalizer S z = ∑ t ∈ (good y r d).powerset,
      if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, rho r p / (1-rho r p) else 0 := by
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have prime (p : ℕ) (m : p ∈ good y r d) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp m).1
  have fac (t : Finset ℕ) (m : t ∈ (good y r d).powerset) : (idx t).primeFactors = t :=
    Nat.primeFactors_prod (fun p u => prime p ((mem_powerset.mp m) u))
  have all : S.prodPrimes.primeFactors = good y r d := by
    rw [hp]
    exact Nat.primeFactors_prod prime
  have keys : S.prodPrimes.divisors = (good y r d).powerset.image idx := by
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

private lemma wt_pos (y r d p : ℕ) (hr : 0 < r) (m : p ∈ good y r d) :
    0 < rho r p ∧ rho r p < 1 := by
  have q : (r:ℝ) < p := by exact_mod_cast (mem_filter.mp m).2.1
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  exact ⟨div_pos rp (rp.trans q),(div_lt_one (rp.trans q)).mpr q⟩

private lemma wt_mass (y r d : ℕ) (hr : 0 < r) : 0 < mass y r d := by
  apply prod_pos
  intro p m
  obtain ⟨a,b⟩ := wt_pos y r d p hr m
  exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))

open SelbergOptimal in
private lemma retainHalf (S : BoundingSieve) (y r d : ℕ) (hy : 2 ≤ y) (hr : 0 < r)
    (hp : S.prodPrimes = ∏ p ∈ good y r d, p)
    (hn : ∀ p ∈ good y r d, S.nu p = rho r p) :
    mass y r d ≤ 2 * normalizer S (y^(4*r)) := by
  let T := (good y r d).powerset
  let W := fun p => rho r p / (1-rho r p)
  let V := fun t : Finset ℕ => ∏ p ∈ t, W p
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have ppos (p : ℕ) (m : p ∈ good y r d) : 0 < W p := by
    obtain ⟨a,b⟩ := wt_pos y r d p hr m
    exact div_pos a (sub_pos.mpr b)
  have nonneg (t : Finset ℕ) (m : t ∈ T) : 0 ≤ V t :=
    prod_nonneg fun p u => (ppos p (mem_powerset.mp m u)).le
  have prime (t : Finset ℕ) (m : t ∈ T) (p : ℕ) (u : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp (mem_powerset.mp m u)).1
  have total : (∑ t ∈ T, V t) = mass y r d := (prod_one_add _).symm
  have heavy (t : Finset ℕ) (m : t ∈ T) :
      (if y^(4*r) < idx t then V t else 0)*(4*r*Real.log y) ≤ V t * Real.log (idx t) := by
    have pos : 0 < idx t := prod_pos fun p u => (prime t m p u).pos
    split
    · rename_i gt
      apply mul_le_mul_of_nonneg_left _ (nonneg t m)
      have l := Real.log_le_log (show (0:ℝ) < ((y^(4*r):ℕ):ℝ) by positivity)
        (show ((y^(4*r):ℕ):ℝ) ≤ idx t by exact_mod_cast gt.le)
      simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] using l
    · rw [zero_mul]
      exact mul_nonneg (nonneg t m) (Real.log_nonneg (by exact_mod_cast pos))
  have moment := CentralSelberg.powerset_moment (good y r d) W (fun p => Real.log (p:ℝ))
    (fun p m => (ppos p m).le)
  have logIdx (t : Finset ℕ) (m : t ∈ T) :
      Real.log (idx t) = ∑ p ∈ t, Real.log (p:ℝ) := by
    unfold idx
    rw [Nat.cast_prod,Real.log_prod]
    intro p u
    exact_mod_cast (prime t m p u).ne_zero
  have bound : (∑ p ∈ good y r d, W p / (1+W p) * Real.log p) ≤ 2*r*Real.log y := by
    calc
      _ = ∑ p ∈ good y r d, (r:ℝ)*(Real.log p / p) := by
        apply sum_congr rfl
        intro p m
        have a := (wt_pos y r d p hr m).2
        have b := ppos p m
        have ratio : W p / (1+W p) = rho r p := by
          unfold W at b ⊢
          field_simp
          ring
        rw [ratio,rho]
        ring
      _ ≤ ∑ p ∈ y.primesLE, (r:ℝ)*(Real.log p / p) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p m _
        have one : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE m).one_le
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg one) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (CentralSelberg.weighted_harmonic y (by omega))
          (Nat.cast_nonneg r : (0:ℝ) ≤ _)).trans_eq ?_
        ring
  have upper : (∑ t ∈ T, V t * Real.log (idx t)) ≤ mass y r d * (2*r*Real.log y) := by
    calc
      _ = ∑ t ∈ (good y r d).powerset, (∏ p ∈ t, W p) * (∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t m => by rw [logIdx t m])
      _ = _ := moment
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (wt_mass _ _ _ hr).le
  have tail : (∑ t ∈ T, if y^(4*r) < idx t then V t else 0) =
      mass y r d - normalizer S (y^(4*r)) := by
    rw [← total,weightedNormalizer S y r d (y^(4*r)) hp hn,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : idx t ≤ y^(4*r)
    · rw [ite_eq_right (not_lt.mpr h),ite_eq_left h]
      exact (sub_self _).symm
    · rw [ite_eq_left (lt_of_not_ge h),ite_eq_right h]
      exact (sub_zero _).symm
  have res := (sum_le_sum heavy).trans upper
  rw [← sum_mul,tail] at res
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have pr : 0 < (r:ℝ) * Real.log y := mul_pos (by exact_mod_cast hr) ly
  apply le_of_mul_le_mul_right (a := (r:ℝ) * Real.log y) _ pr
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
lemma sieveBound (S : BoundingSieve) (y r d : ℕ) (hy : 2 ≤ y) (hr : 0 < r)
    (hp : S.prodPrimes = ∏ p ∈ good y r d, p)
    (hn : ∀ p ∈ good y r d, S.nu p = rho r p)
    (hm : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ))
    (ht : 0 ≤ S.totalMass) :
    S.siftedSum ≤ 2 * S.totalMass / mass y r d + (y:ℝ)^(16*r) := by
  let z := y^(4*r)
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have env : ∀ a ∈ S.prodPrimes.divisors, ∀ b ∈ S.prodPrimes.divisors,
      |S.rem (Nat.lcm a b)| ≤ (a:ℝ) * b := by
    intro a ha b hb
    have ab := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    refine (hm _ ab).trans ?_
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
      (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd_mul a b)
  refine (siftedSum_le S hz).trans (add_le_add ?_ ?_)
  · rw [div_le_div_iff₀ (normalizer_pos S hz) (wt_mass _ _ _ hr)]
    calc
      _ ≤ S.totalMass * (2 * normalizer S z) :=
        mul_le_mul_of_nonneg_left (retainHalf S y r d hy hr hp hn) ht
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
        congr 1
        ring

lemma counted (D : Finset ℤ) (n y : ℕ) (hr : 0 < D.card) (hy : 2 ≤ y)
    (T : Finset ℕ) (hT : ∀ x ∈ T, x < n ∧ avoids D y x) :
    (T.card : ℝ) ≤ 2 * (n:ℝ) / mass y D.card (discr D) + (y:ℝ)^(16*D.card) := by
  obtain ⟨S,hp,hn,hm,eq,sub⟩ := buildSieve D n y hr
  have h := sieveBound S y D.card (discr D) hy hr hp hn hm (eq.symm ▸ Nat.cast_nonneg n)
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
private def boost (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

private lemma boost_le (p : ℕ) (hp : p.Prime) : 1 ≤ boost p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have u := inv_lt_one_of_one_lt₀ h
  unfold boost
  rw [le_inv_comm₀ (by norm_num) (by linarith)]
  simp only [inv_one]
  exact sub_le_self _ (by positivity)

private lemma boost_pos (p : ℕ) (hp : p.Prime) : 0 < boost p :=
  zero_lt_one.trans_le (boost_le p hp)


private def harmonic (y r d : ℕ) : ℝ := ∏ p ∈ good y r d, boost p

private lemma harmonic_pos (y r d : ℕ) : 0 < harmonic y r d :=
  prod_pos fun p hp => boost_pos p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)

private lemma harmonic_bound (y r d : ℕ) (hd : 0 < d) :
    Real.log ((y:ℝ)+1) ≤ harmonic y r d * cost (r.factorial*d) := by
  let B := y.primesLE.filter fun p => ¬ (r < p ∧ ¬ p ∣ d)
  have sub : B ⊆ (r.factorial*d).primeFactors := by
    intro p hp
    obtain ⟨pm,pe⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primesLE pm
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,(Nat.mul_pos (Nat.factorial_pos r) hd).ne'⟩
    by_cases hv : p ∣ d
    · exact dvd_mul_of_dvd_right hv _
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial pp.pos (by omega)) _
  have corr : (∏ p ∈ B, boost p) ≤ cost (r.factorial*d) :=
    prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => (boost_pos p (Nat.prime_of_mem_primeFactors (sub hp))).le)
      (fun p hp _ => boost_le p (Nat.prime_of_mem_primeFactors hp))
  apply (CentralSelberg.harmonic_product y).trans
  change (∏ p ∈ y.primesLE, boost p) ≤ _
  rw [← prod_filter_mul_prod_filter_not y.primesLE (fun p => r < p ∧ ¬ p ∣ d)]
  exact mul_le_mul_of_nonneg_left corr (harmonic_pos y r d).le

private lemma factor_bound (r p : ℕ) (hp : p.Prime) (hr : r < p) :
    boost p ^ r ≤ 1 + rho r p / (1 - rho r p) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h' : (0:ℝ) < p := by linarith
  have h₀ : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  have hρ : 0 < 1 - rho r p := sub_pos.mpr ((div_lt_one h').mpr (by exact_mod_cast hr))
  have hB : 1 - rho r p ≤ (1 - (p:ℝ)⁻¹)^r := by
    simpa only [rho, div_eq_mul_inv, mul_neg, sub_eq_add_neg] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith) r
  rw [boost, inv_pow]
  refine (one_div_le_one_div_of_le hρ hB |>.trans_eq ?_) |>.trans' (le_of_eq (one_div _).symm)
  field_simp
  ring

private lemma inv_mass_bound (r y d : ℕ) (hy : 2 ≤ y) (hd : 0 < d)
    {L : ℝ} (hc : cost (r.factorial*d) ≤ L) :
    (mass y r d)⁻¹ ≤ (L / Real.log ((y:ℝ)+1))^r := by
  have h1 := harmonic_pos y r d
  have h2 : 0 < Real.log ((y:ℝ)+1) := Real.log_pos
    (by have : (2:ℝ) ≤ y := by exact_mod_cast hy
        linarith)
  have h3 : (harmonic y r d)^r ≤ mass y r d := by
    unfold harmonic mass
    rw [← prod_pow]
    apply prod_le_prod₀
    · intro p hp
      exact pow_nonneg (boost_pos p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).le r
    · intro p hp
      exact factor_bound r p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
        (mem_filter.mp hp).2.1
  calc
    _ ≤ ((harmonic y r d)^r)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos h1 r) h3
    _ = ((harmonic y r d)⁻¹)^r := (inv_pow _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_left₀ (inv_nonneg.mpr h1.le)
      rw [← one_div,div_le_div_iff₀ h1 h2,one_mul,mul_comm L]
      exact (harmonic_bound y r d hd).trans (mul_le_mul_of_nonneg_left hc h1.le)

lemma disc_bound (n : ℕ) (hn : 1024 ≤ n) (hl : 6 ≤ Real.log n) (D : Finset ℤ)
    (hr : (D.card:ℝ) ≤ Real.sqrt (Real.log n))
    (ha : ∀ a ∈ D, |a| ≤ 2*(n:ℤ)) :
    Real.log (D.card.factorial * discr D : ℕ) ≤ (Real.log n)^3 := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ll := Real.log_natCast_nonneg n
  have rs : (D.card:ℝ)^2 ≤ Real.log n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2).trans_eq (Real.sq_sqrt ll)
  have rl : (D.card:ℝ) ≤ Real.log n :=
    le_trans (by exact_mod_cast (Nat.le_pow (a := D.card) (b := 2) (by decide))) rs
  have rn : D.card ≤ n := by
    have rnR : (D.card:ℝ) ≤ n := by linarith only [rl,Real.log_le_sub_one_of_pos np]
    exact_mod_cast rnR
  have four : 4*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have bd : discr D ≤ ((n^2) ^ D.card) ^ D.card := by
    unfold discr
    calc
      _ ≤ ∏ _a ∈ D, ∏ _b ∈ D, n^2 := by
        apply prod_le_prod
        intro a ma
        apply prod_le_prod
        intro b mb
        obtain ⟨a₁,a₂⟩ := abs_le.mp (ha a ma)
        obtain ⟨b₁,b₂⟩ := abs_le.mp (ha b mb)
        split <;> omega
      _ = _ := by rw [prod_const,prod_const]
  have total : D.card.factorial * discr D ≤ n^(D.card + 2*D.card*D.card) := by
    rw [pow_add,pow_mul n (2*D.card),pow_mul n 2]
    exact Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left rn _)) bd
  have positive := Nat.mul_pos (Nat.factorial_pos D.card) (discr_pos D)
  calc
    _ ≤ Real.log ((n:ℝ)^(D.card + 2*D.card*D.card)) :=
      Real.log_le_log (by exact_mod_cast positive) (by exact_mod_cast total)
    _ ≤ (3*Real.log n)*Real.log n := by
      rw [Real.log_pow]
      apply mul_le_mul_of_nonneg_right _ ll
      push_cast
      nlinarith only [rl,rs]
    _ ≤ _ := by
      have key : (3:ℝ) ≤ Real.log n := by linarith only [hl]
      linarith only [mul_le_mul_of_nonneg_right key (sq_nonneg (Real.log n))]
lemma tupleSieve : ∃ C : ℝ, 0<C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ D : Finset ℤ, D.Nonempty → (D.card:ℝ) ≤ Real.sqrt (Real.log n) →
    (∀ a ∈ D, |a| ≤ 2*(n:ℤ)) → ∀ y : ℕ, 2 ≤ y → ∀ T : Finset ℕ,
    (∀ x ∈ T, x ≤ n ∧ ∀ a ∈ D, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (x:ℤ) + a) →
    (T.card:ℝ) ≤ 4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^D.card +
      (y:ℝ)^(16*D.card) := by
  obtain ⟨C,hC,N,hN⟩ := costBound
  refine ⟨C,hC,?_⟩
  apply Filter.eventually_atTop.mp
  have lim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1024,
    lim.eventually_ge_atTop 6] with n hn hn' hl
  intro D hD hr ha y hy T hT
  have hd := discr_pos D
  have hs := hN n hn _ (Nat.mul_pos (Nat.factorial_pos D.card) hd)
    (disc_bound n hn' hl D hr ha)
  have h := inv_mass_bound D.card y (discr D) hy hd hs
  have hr' : 0 < D.card := card_pos.mpr hD
  refine (counted D (n+1) y hr' hy T (fun x hx =>
    ⟨Nat.lt_succ_of_le (hT x hx).1, (hT x hx).2⟩)).trans (add_le_add ?_ le_rfl)
  rw [div_eq_mul_inv]
  apply mul_le_mul _ h (inv_nonneg.mpr (wt_mass _ _ _ hr').le) (by positivity)
  exact_mod_cast (show 2*(n+1) ≤ 4*n by omega)

section
open Filter

private lemma logscaleCut (j n : ℕ) (hn : 0 < n)
    (hl : ((64*(j+2):ℕ):ℝ) ≤ Real.log n) :
    ∃ y : ℕ, 2 ≤ y ∧ 2*y ≤ n ∧
      Real.log n ≤ ((64*(j+2):ℕ):ℝ) * Real.log ((y:ℝ)+1) ∧
      (y:ℝ)^(16*(j+2)) ≤ Real.sqrt n := by
  let b := 64*(j+2)
  let u := Real.exp (Real.log n / b)
  let y := ⌊u⌋₊
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hb : (0:ℝ) < b := by unfold b; positivity
  have hu : 0 < u := Real.exp_pos _
  have hu2 : 2 ≤ u := by
    have h := (one_le_div hb).mpr hl
    exact (by linarith : 2 ≤ Real.log n / b + 1).trans (Real.add_one_le_exp _)
  have hy : 2 ≤ y := (Nat.le_floor_iff hu.le).mpr (by simpa using hu2)
  have powu : u^b = n := by
    unfold u
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hb.ne',Real.exp_log hp]
  have ly := pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le hu.le : (y:ℝ) ≤ u) b
  have uy := pow_le_pow_left₀ hu.le (Nat.lt_floor_add_one u).le b
  rw [powu] at ly uy
  refine ⟨y,hy,?_,?_,?_⟩
  · have hyb : y^b ≤ n := by exact_mod_cast ly
    exact (Nat.mul_le_mul_right y hy).trans ((sq y).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by unfold b; omega : 2 ≤ b)).trans hyb))
  · simpa only [Real.log_pow,y,b] using Real.log_le_log hp uy
  · apply (Real.le_sqrt (by positivity) hp.le).mpr
    rw [← pow_mul]
    have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    exact (pow_le_pow_right₀ hy1 (by unfold b; omega : 16*(j+2)*2 ≤ b)).trans ly

private lemma logscaleMain (C c b L Y : ℝ) (j : ℕ)
    (hC : 0 < C) (hb : 0 < b) (hL : 1 ≤ L) (hY : 0 < Y) (h : L ≤ b * Y)
    (small : (Real.log L)^(j+2) ≤ c/(16*(C*b)^(j+2)) * L) :
    (C * Real.log L / Y)^(j+2) * L^(j+1) ≤ c / 16 := by
  have l : 0 < L := zero_lt_one.trans_le hL
  have ll := Real.log_nonneg hL
  have base : C * Real.log L / Y ≤ C*b * Real.log L / L := by
    rw [div_le_div_iff₀ hY l]
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ C * Real.log L by positivity)).trans_eq
      (by ring)
  calc
    _ ≤ (C*b * Real.log L / L)^(j+2) * L^(j+1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) base _) (by positivity)
    _ = (C*b)^(j+2) * (Real.log L)^(j+2) / L := by
      rw [div_pow,mul_pow,pow_succ L (j+1)]
      field_simp
    _ ≤ c / 16 := by
      rw [div_le_iff₀ l]
      apply (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (C*b)^(j+2))).trans_eq
      field_simp

lemma logscale (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (j : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ y : ℕ, 2 ≤ y ∧ 2*y ≤ n ∧
      (4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^(j+2)+(y:ℝ)^(16*(j+2)))*
        (Real.log n)^(j+1) < c*n := by
  let b := 64*(j+2)
  have hb : (0:ℝ) < b := by unfold b; positivity
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_rpow_atTop ((j+2:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1)).bound (by positivity : 0 < c/(16*(C*b)^(j+2)))
  have err := (isLittleO_log_rpow_rpow_atTop ((j+1:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1/2)).bound (by positivity : 0 < c/4)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1:ℕ), lim.eventually_ge_atTop b,
    lim.eventually_ge_atTop 1, lim.eventually small,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually err] with n hn hl hl1 hmain herr
  obtain ⟨y,hy,hyn,hlog,hyerr⟩ := logscaleCut j n hn hl
  refine ⟨y,hy,hyn,?_⟩
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have l : 0 < Real.log n := zero_lt_one.trans_le hl1
  have ll := Real.log_nonneg hl1
  have sm : (Real.log (Real.log n))^(j+2) ≤ c/(16*(C*b)^(j+2)) * Real.log n := by
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, Real.rpow_one,
      abs_of_nonneg (by positivity : 0 ≤ (Real.log (Real.log n))^(j+2)),
      abs_of_pos l] using hmain
  have es : (Real.log n)^(j+1) ≤ c/4 * Real.sqrt n := by
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (by positivity : 0 ≤ (Real.log n)^(j+1)),
      abs_of_nonneg (Real.sqrt_nonneg _)] using herr
  have ly : 0 < Real.log ((y:ℝ)+1) :=
    Real.log_pos (lt_add_of_pos_left _ (by exact_mod_cast (show 0 < y by omega)))
  have main := logscaleMain C c b _ _ j hC hb hl1 ly hlog sm
  have E : (y:ℝ)^(16*(j+2)) * (Real.log n)^(j+1) ≤ c/4 * n := by
    apply (mul_le_mul hyerr es (by positivity) (Real.sqrt_nonneg _)).trans_eq
    rw [mul_left_comm, Real.mul_self_sqrt hn0.le]
  rw [add_mul, mul_assoc]
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left main (by positivity)) E)
  nlinarith only [mul_pos hc hn0]

end

section
open Filter

lemma guMain (hs : ∃ C : ℝ, 0<C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ D : Finset ℤ, D.Nonempty → (D.card:ℝ) ≤ Real.sqrt (Real.log n) →
    (∀ a ∈ D, |a| ≤ 2*(n:ℤ)) → ∀ y : ℕ, 2 ≤ y → ∀ T : Finset ℕ,
    (∀ x ∈ T, x ≤ n ∧ ∀ a ∈ D, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (x:ℤ) + a) →
    (T.card:ℝ) ≤ 4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^D.card +
      (y:ℝ)^(16*D.card)) :
    (open scoped Classical in
∀ c : ℝ, 0 < c → ∀ j : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 16 ≤ n →
∀ X Y : Finset ℕ, 2 ≤ X.card → 2 ≤ Y.card →
let P := (X ×ˢ Y).image fun xy => xy.1 + xy.2
P.card = X.card * Y.card →
(∀ p ∈ P, n < 2*p ∧ 4*p ≤ 3*n ∧ p.Prime) →
c*n ≤ (P.card : ℝ) * Real.log n →
(Real.log n)^j < (min X.card Y.card : ℕ)) := by
  obtain ⟨C,hC,N,hN⟩ := hs
  intro c hc j
  let b : ℝ := ((j+2:ℕ):ℝ)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨M,hM⟩ := logscale C c hC hc j
  obtain ⟨K,hK⟩ := logscale C (c/b) hC (by positivity) 0
  have grow : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (grow.eventually_ge_atTop (b^2))
  refine ⟨max (max N M) (max K Q), ?_⟩
  intro n hn hn16 X Y hx hy P mult pr dense
  have ln : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have big : b ≤ Real.sqrt (Real.log n) :=
    (Real.le_sqrt hb.le ln).mpr (hQ n (by omega))
  have side (T U : Finset ℕ) (ht : 2 ≤ T.card) (hu : 2 ≤ U.card)
      (size : P.card = T.card * U.card) (mix : ∀ t ∈ T, ∀ u ∈ U, t+u ∈ P) :
      (Real.log n)^j < (U.card:ℝ) := by
    obtain ⟨t₀,mt⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨u₀,mu⟩ := card_pos.mp (show 0 < U.card by omega)
    have sift (k y : ℕ) (hk : 0 < k) (hku : k ≤ U.card) (hkj : k ≤ j+2)
        (hy2 : 2 ≤ y) (hyn : 2*y ≤ n) :
        (T.card:ℝ) ≤ 4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^k +
          (y:ℝ)^(16*k) := by
      obtain ⟨V,sub,hv⟩ := exists_subset_card_eq hku
      let D := V.image fun u : ℕ => (u : ℤ)
      have cd : D.card = k :=
        (card_image_of_injective V (fun a b h => Int.ofNat_inj.mp h)).trans hv
      have nd : D.Nonempty := card_pos.mp (cd.symm ▸ hk)
      have sd : (D.card:ℝ) ≤ Real.sqrt (Real.log n) := by
        rw [cd]
        exact (show (k:ℝ) ≤ b from Nat.cast_le.mpr hkj).trans big
      have dist : ∀ a ∈ D, |a| ≤ 2*(n:ℤ) := by
        intro a ha
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
        rw [abs_of_nonneg (by positivity : 0 ≤ (u:ℤ))]
        have := (pr _ (mix t₀ mt u (sub hu))).2.1
        omega
      have cond : ∀ t ∈ T, t ≤ n ∧ ∀ a ∈ D, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (t:ℤ)+a := by
        intro t h
        refine ⟨by have := (pr _ (mix t h u₀ mu)).2.1; omega, ?_⟩
        intro a ha p hp div
        obtain ⟨u,m,rfl⟩ := mem_image.mp ha
        obtain ⟨low,_,prime⟩ := pr _ (mix t h u (sub m))
        obtain ⟨up,pp⟩ := Nat.mem_primesLE.mp hp
        have pd : p ∣ t+u := by
          rw [← Int.natCast_dvd_natCast,Nat.cast_add]
          exact div
        have := pp.two_le
        rcases (Nat.dvd_prime prime).mp pd with h|h <;> omega
      have out := hN n (by omega) D nd sd dist y hy2 T cond
      rwa [cd] at out
    have lower : c*n ≤ (T.card:ℝ) * U.card * Real.log n := by
      simpa only [size,Nat.cast_mul] using dense
    by_cases many : j+2 ≤ U.card
    · obtain ⟨y,hy2,hyn,bound⟩ := hM n (by omega)
      have est := sift (j+2) y (by omega) many le_rfl hy2 hyn
      by_contra! short
      apply (not_lt.mpr lower)
      calc
        _ ≤ (T.card:ℝ) * (Real.log n)^j * Real.log n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left short (by positivity)) ln
        _ = (T.card:ℝ) * (Real.log n)^(j+1) := by rw [pow_succ,mul_assoc]
        _ < _ := (mul_le_mul_of_nonneg_right est (by positivity :
          0 ≤ (Real.log n)^(j+1))).trans_lt bound
    · obtain ⟨y,hy2,hyn,bound⟩ := hK n (by omega)
      have est := sift 2 y (by decide) hu (by omega) hy2 hyn
      have upper : (T.card:ℝ) * Real.log n < c/b * n := by
        simp only [Nat.zero_add,pow_one] at bound
        exact (mul_le_mul_of_nonneg_right est ln).trans_lt bound
      have ub : (U.card:ℝ) ≤ b := by
        exact Nat.cast_le.mpr (show U.card ≤ j+2 by omega)
      exfalso
      apply (not_lt.mpr lower)
      calc
        _ = (T.card:ℝ) * Real.log n * U.card := by ring
        _ ≤ (T.card:ℝ) * Real.log n * b := mul_le_mul_of_nonneg_left ub (by positivity)
        _ < c/b * n * b := mul_lt_mul_of_pos_right upper hb
        _ = c*n := by field_simp
  rw [Nat.cast_min,lt_min_iff]
  constructor
  · refine side Y X hy hx (mult.trans (Nat.mul_comm ..)) ?_
    intro y my x mx
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mx,my⟩,Nat.add_comm _ _⟩
  · refine side X Y hx hy mult ?_
    intro x mx y my
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mx,my⟩,rfl⟩

end
end
end SiftGU

theorem Conjectures.TriangleLogSaving.Gu01 : (open scoped Classical in
∀ c : ℝ, 0 < c → ∀ j : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 16 ≤ n →
∀ X Y : Finset ℕ, 2 ≤ X.card → 2 ≤ Y.card →
let P := (X ×ˢ Y).image fun xy => xy.1 + xy.2
P.card = X.card * Y.card →
(∀ p ∈ P, n < 2*p ∧ 4*p ≤ 3*n ∧ p.Prime) →
c*n ≤ (P.card : ℝ) * Real.log n →
(Real.log n)^j < (min X.card Y.card : ℕ)) := by
  exact SiftGU.guMain SiftGU.tupleSieve

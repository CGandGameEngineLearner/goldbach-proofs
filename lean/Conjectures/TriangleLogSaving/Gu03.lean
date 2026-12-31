import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

namespace SiftU3
noncomputable section

def good (y d : ℕ) := y.primesLE.filter fun p => 3 < p ∧ ¬ p ∣ d

def rho (t n p : ℕ) : ℝ :=
  ((if p ≤ t then (3:ℝ) else 2) - (if p ∣ n then 1 else 0)) / (p:ℝ)

def mass (y t n d : ℕ) : ℝ := ∏ p ∈ good y d, (1 + rho t n p / (1 - rho t n p))

def disc (n : ℕ) (δ : ℤ) := δ.natAbs * ((n:ℤ)-δ).natAbs

def penalty (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 3 < p), (1-(p:ℝ)⁻¹)⁻¹


def interval (n : ℕ) := (Icc 1 n).filter fun (x : ℕ) => n ≤ 4*x ∧ 2*x < n

def rows (n : ℕ) (ℓ : ℝ) (δ : ℤ) :=
  ((interval n).filter fun (x : ℕ) => n < x.minFac^4).filter fun (x : ℕ) =>
    ∃ y ∈ interval n, (y:ℤ) = (x:ℤ) + δ ∧
      (((n-x).Prime ∧ ℓ < Real.log (n-y).minFac) ∨ ((n-y).Prime ∧ ℓ < Real.log (n-x).minFac))

def idx (n m H : ℕ) (σ : ℤ) : Finset ℕ := (Icc 1 H).filter (fun j : ℕ => (σ * (j:ℤ) * (2*(m:ℤ))).natAbs < n)

def hits (n m H : ℕ) (ℓ : ℝ) (σ : ℤ) : ℝ :=
  ∑ j ∈ idx n m H σ, ((rows n ℓ (σ * (j:ℤ) * (2*(m:ℤ)))).card:ℝ)

/- The polynomial and CRT counting adapt the finite Selberg construction from
   Conjectures.Goldbach.BinaryShiftShortMixedEnergy. Two CRT coefficients retain
   both shifts at small primes and only the needed roots at larger primes. -/

def poly {R : Type} [CommRing R] (a b : ℤ) (k u : ℕ) (x : R) : R :=
  x * (x - u * (a:R)) * (k * (x - b) + (1 - (k : R)))

def value (a b : ℤ) (k u x : ℕ) : ℕ := (poly a b k u (x : ℤ)).natAbs

lemma value_dvd (a b : ℤ) (k u j x : ℕ) :
    j ∣ value a b k u x ↔ poly a b k u (x : ZMod j) = 0 := by
  unfold value
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [poly]

def count (a b : ℤ) (k u j : ℕ) :=
  Nat.card {x : ZMod j // poly a b k u x = 0}

lemma count_mul (a b : ℤ) (k u m n : ℕ) (h : m.Coprime n) :
    count a b k u (m*n) = count a b k u m * count a b k u n := by
  unfold count
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e := ZMod.chineseRemainder h
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change poly a b k u x = 0 ↔ poly a b k u (e x).1 = 0 ∧ poly a b k u (e x).2 = 0
  have hx := e.injective.eq_iff (a := poly a b k u x) (b := 0)
  simpa only [poly, map_mul, map_add, map_sub, map_natCast, map_intCast, map_one,
    map_zero, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, Prod.fst_intCast,
    Prod.snd_intCast, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] using hx.symm

lemma count_one (a b : ℤ) (k u : ℕ) : count a b k u 1 = 1 := by
  let e : {x : ZMod 1 // poly a b k u x = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  unfold count
  rw [Nat.card_congr e, Nat.card_zmod]

def density (a b : ℤ) (k u : ℕ) : ArithmeticFunction ℝ where
  toFun j := (count a b k u j : ℝ) / (j : ℝ)
  map_zero' := by simp

lemma density_eq (a b : ℤ) (k u j : ℕ) :
    density a b k u j = (count a b k u j : ℝ) / (j : ℝ) := rfl

lemma density_mult (a b : ℤ) (k u : ℕ) :
    (density a b k u).IsMultiplicative := by
  constructor
  · simp only [density_eq, count_one, Nat.cast_one, div_one]
  · intro m n hmn
    simp only [density_eq, count_mul a b k u m n hmn, Nat.cast_mul, mul_div_mul_comm]


lemma roots_local {a b : ℤ} {k u p t n : ℕ} (hp : p.Prime)
    (hk : (k : ZMod p) = if p ≤ t then 1 else 0)
    (hu : (u : ZMod p) = if p ≤ t ∨ ¬p ∣ n then 1 else 0) (x : ZMod p) :
    poly a b k u x = 0 ↔ x = 0 ∨ ((p ≤ t ∨ ¬p ∣ n) ∧ x = (a : ZMod p)) ∨
      (p ≤ t ∧ x = (b : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  unfold poly
  rw [hk,hu]
  by_cases h : p ≤ t
  · simp [h,mul_eq_zero,sub_eq_zero,or_assoc]
  · by_cases e : p ∣ n <;> simp [h,e,mul_eq_zero,sub_eq_zero]

lemma density_prime {δ a b : ℤ} {k u p t n : ℕ} (hp : p.Prime) (hd : ¬p ∣ disc n δ)
    (ab : (a = n ∧ b = (n:ℤ)-δ) ∨ (a = (n:ℤ)-δ ∧ b = n))
    (hk : (k : ZMod p) = if p ≤ t then 1 else 0)
    (hu : (u : ZMod p) = if p ≤ t ∨ ¬p ∣ n then 1 else 0) :
    density a b k u p = rho t n p := by
  let : Fact p.Prime := ⟨hp⟩
  have aux (c : ℤ) (hc : c.natAbs ∣ disc n δ) : (c : ZMod p) ≠ 0 := by
    intro eq
    apply hd
    refine dvd_trans ?_ hc
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact eq
  have d : (δ:ZMod p) ≠ 0 := aux δ (dvd_mul_right _ _)
  have c : (n:ZMod p) - δ ≠ 0 := by
    simpa only [Int.cast_sub,Int.cast_natCast] using aux ((n:ℤ)-δ) (dvd_mul_left _ _)
  have diff : (n:ZMod p) ≠ (n:ZMod p) - δ := by
    intro h
    apply d
    exact (sub_sub_cancel (n:ZMod p) (δ:ZMod p)).symm.trans (sub_eq_zero.mpr h)
  rw [density_eq, count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : p ≤ t
  · have e : (univ.filter fun x : ZMod p => poly a b k u x = 0) =
        {0, (n : ZMod p), (n:ZMod p)-δ} := by
      ext x
      rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [roots_local hp hk hu,h,or_comm]
    rw [e]
    by_cases hn : p ∣ n
    · have z := (ZMod.natCast_eq_zero_iff n p).mpr hn
      norm_num [rho,h,hn,z,neg_ne_zero.mpr d,d]
    · have nn : (n:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
      norm_num [rho,h,hn,nn.symm,c.symm,diff]
  · by_cases hn : p ∣ n
    · have e : (univ.filter fun x : ZMod p => poly a b k u x = 0) = {0} := by
        ext x
        simp [roots_local hp hk hu,h,hn]
      rw [e]
      norm_num [rho,h,hn]
    · have e : (univ.filter fun x : ZMod p => poly a b k u x = 0) = {0,(a:ZMod p)} := by
        ext x
        simp [roots_local hp hk hu,h,hn]
      have nn : (n:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
      have na : (a:ZMod p) ≠ 0 := by
        rcases ab with ⟨ha,_⟩ | ⟨ha,_⟩
        · simpa only [ha,Int.cast_natCast] using nn
        · simpa only [ha,Int.cast_sub,Int.cast_natCast] using c
      rw [e]
      norm_num [rho,h,hn,na.symm]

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

lemma chooseK (y d : ℕ) (P : ℕ → Prop) [DecidablePred P] : ∃ k : ℕ, ∀ p ∈ good y d,
    (k : ZMod p) = if P p then 1 else 0 := by
  let a := fun p : ℕ => if P p then (1:ℕ) else 0
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset a id (good y d)
    (fun p hp => (goodPrime hp).ne_zero)
    (fun _ hp _ hq h => (Nat.coprime_primes (goodPrime hp) (goodPrime hq)).mpr h)
  refine ⟨k, fun p hp => ?_⟩
  have eq : (k : ZMod p) = (a p : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk p hp)
  simp only [eq, a, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

lemma local_discrepancy (a b : ℤ) (k u n j : ℕ) [NeZero j] :
    |(((Ico 0 n).filter fun x => j ∣ value a b k u x).card : ℝ) -
      density a b k u j * ((Ico 0 n).card : ℝ)| ≤ (j : ℝ) := by
  let F := fun x : ZMod j => poly a b k u x = 0
  have e : ((Ico 0 n).filter fun x => j ∣ value a b k u x) =
      ((Ico 0 n).filter fun x : ℕ => F (x : ZMod j)) :=
    filter_congr fun x _ => value_dvd _ _ _ _ _ _
  have c : count a b k u j = (univ.filter F).card := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have B : (univ.filter F).card ≤ j := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  rw [e, density_eq, c, Nat.card_Ico, Nat.sub_zero]
  refine le_trans ?_ (Nat.cast_le.mpr B)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy j F 0 n

def avoids (a b : ℤ) (y t x : ℕ) : Prop :=
  (∀ p ∈ y.primesLE, ¬p ∣ x ∧ ¬(p:ℤ) ∣ (x:ℤ)-a) ∧
    ∀ p ∈ t.primesLE, ¬(p:ℤ) ∣ (x:ℤ)-b

lemma include_avoids {a b : ℤ} {y t n d x k u : ℕ}
    (hk : ∀ p ∈ good y d, (k : ZMod p) = if p ≤ t then 1 else 0)
    (hu : ∀ p ∈ good y d, (u : ZMod p) = if p ≤ t ∨ ¬p ∣ n then 1 else 0)
    (hx : avoids a b y t x) :
    (∏ p ∈ good y d, p).Coprime (value a b k u x) := by
  apply Nat.Coprime.prod_left
  intro p hp
  have h := goodPrime hp
  rw [h.coprime_iff_not_dvd, value_dvd, roots_local h (hk p hp) (hu p hp)]
  obtain ⟨hn,ha⟩ := hx.1 p (mem_filter.mp hp).1
  rintro (hz | ⟨_,he⟩ | ⟨hle,he⟩)
  · exact hn ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · apply ha
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    exact he
  · apply hx.2 p (Nat.mem_primesLE.mpr ⟨hle,h⟩)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    exact he

lemma buildSieve (n y t : ℕ) (δ a b : ℤ)
    (ab : (a = n ∧ b = (n:ℤ)-δ) ∨ (a = (n:ℤ)-δ ∧ b = n)) :
    ∃ S : BoundingSieve, S.prodPrimes = ∏ p ∈ good y (disc n δ), p ∧
      (∀ p ∈ good y (disc n δ), S.nu p = rho t n p) ∧
      (∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ)) ∧
      S.totalMass = n ∧
      ∀ T : Finset ℕ, (∀ x ∈ T, x < n ∧ avoids a b y t x) →
        (T.card : ℝ) ≤ S.siftedSum := by
  let d := disc n δ
  let P := ∏ p ∈ good y d, p
  obtain ⟨k,hk⟩ := chooseK y d (fun p => p ≤ t)
  obtain ⟨u,hu⟩ := chooseK y d (fun p => p ≤ t ∨ ¬p ∣ n)
  have hP : Squarefree P := goodSquarefree y d
  have loc (p) (hp : p ∈ good y d) : density a b k u p = rho t n p :=
    density_prime (goodPrime hp) (mem_filter.mp hp).2.2 ab (hk p hp) (hu p hp)
  have hpos (p) (h : p.Prime) (hp : p ∣ P) : 0 < density a b k u p := by
    rw [loc p (goodMem h hp), rho]
    apply div_pos _ (by exact_mod_cast h.pos)
    split_ifs <;> norm_num
  have hlt (p) (h : p.Prime) (hp : p ∣ P) : density a b k u p < 1 := by
    have hm := goodMem h hp
    have h3 : (3:ℝ) < p := by exact_mod_cast (mem_filter.mp hm).2.1
    rw [loc p hm, rho, div_lt_one (by linarith : (0:ℝ) < p)]
    split_ifs <;> linarith
  refine ⟨PrimePairSieve.imageSieve (Ico 0 n) (value a b k u) P hP (density a b k u)
    (density_mult a b k u) hpos hlt, rfl, loc, ?_, ?_, ?_⟩
  · intro j hj
    let : NeZero j := ⟨ne_zero_of_dvd_ne_zero hP.ne_zero hj⟩
    rw [PrimePairSieve.imageSieve_rem]
    exact local_discrepancy _ _ _ _ _ _
  · change (((Ico 0 n).card : ℝ)) = n
    rw [Nat.card_Ico, Nat.sub_zero]
  · intro T hT
    rw [PrimePairSieve.imageSieve_siftedSum, Nat.cast_le]
    refine card_le_card (fun x hx => mem_filter.mpr ?_)
    obtain ⟨hxn, hav⟩ := hT x hx
    exact ⟨mem_Ico.mpr ⟨Nat.zero_le _, hxn⟩, include_avoids hk hu hav⟩

/- This specializes the finite Selberg normalizer and first logarithmic
   moment argument of BinaryShiftShortMixedEnergy, CentralSelberg.retained,
   to two prime ranges and a varying set of excluded primes. -/
open SelbergOptimal in
private lemma weightedNormalizer (S : BoundingSieve) (y r n d z : ℕ)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho r n p) :
    normalizer S z = ∑ t ∈ (good y d).powerset,
      if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, rho r n p / (1-rho r n p) else 0 := by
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
  have id : S.selbergTerms (idx t) = ∏ p ∈ t, rho r n p / (1-rho r n p) := by
    rw [BoundingSieve.selbergTerms_apply,fac t mt]
    unfold idx
    rw [S.nu_mult.map_prod_of_prime t primes,← prod_mul_distrib]
    apply prod_congr rfl
    intro p u
    rw [hn p (mem_powerset.mp mt u),div_eq_mul_inv]
  rw [id]

private lemma wt_pos (y r n d p : ℕ) (m : p ∈ good y d) :
    0 < rho r n p ∧ rho r n p < 1 := by
  have q : (3:ℝ) < p := by exact_mod_cast (mem_filter.mp m).2.1
  have pos : (0:ℝ) < p := by linarith
  unfold rho
  constructor
  · apply div_pos _ pos
    split_ifs <;> norm_num
  · apply (div_lt_one pos).mpr
    split_ifs <;> linarith

private lemma wt_mass (y r n d : ℕ) : 0 < mass y r n d := by
  apply prod_pos
  intro p m
  obtain ⟨a,b⟩ := wt_pos y r n d p m
  exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))

open SelbergOptimal in
private lemma retainHalf (S : BoundingSieve) (y r n d : ℕ) (hy : 2 ≤ y)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho r n p) :
    mass y r n d ≤ 2 * normalizer S (y^12) := by
  let T := (good y d).powerset
  let W := fun p => rho r n p / (1-rho r n p)
  let V := fun t : Finset ℕ => ∏ p ∈ t, W p
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have ppos (p : ℕ) (m : p ∈ good y d) : 0 < W p := by
    obtain ⟨a,b⟩ := wt_pos y r n d p m
    exact div_pos a (sub_pos.mpr b)
  have nonneg (t : Finset ℕ) (m : t ∈ T) : 0 ≤ V t :=
    prod_nonneg fun p u => (ppos p (mem_powerset.mp m u)).le
  have prime (t : Finset ℕ) (m : t ∈ T) (p : ℕ) (u : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp (mem_powerset.mp m u)).1
  have total : (∑ t ∈ T, V t) = mass y r n d := (prod_one_add _).symm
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
        have a := (wt_pos y r n d p m).2
        have b := ppos p m
        have one : (1:ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp m).1).one_le
        have ratio : W p / (1+W p) = rho r n p := by
          unfold W at b ⊢
          field_simp
          ring
        rw [ratio,div_eq_mul_inv (Real.log p)]
        unfold rho
        rw [div_eq_mul_inv,mul_assoc,mul_comm (p:ℝ)⁻¹]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.log_nonneg one) (by positivity))
        split_ifs <;> norm_num
      _ ≤ ∑ p ∈ y.primesLE, 3*(Real.log p / p) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p m _
        have one : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE m).one_le
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg one) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [CentralSelberg.weighted_harmonic y (by omega)]
  have upper : (∑ t ∈ T, V t * Real.log (idx t)) ≤ mass y r n d * (6*Real.log y) := by
    calc
      _ = ∑ t ∈ (good y d).powerset, (∏ p ∈ t, W p) * (∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t m => by rw [logIdx t m])
      _ = _ := moment
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (wt_mass _ _ _ _).le
  have tail : (∑ t ∈ T, if y^12 < idx t then V t else 0) =
      mass y r n d - normalizer S (y^12) := by
    rw [← total,weightedNormalizer S y r n d (y^12) hp hn,← sum_sub_distrib]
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
lemma sieveBound (S : BoundingSieve) (y r n d : ℕ) (hy : 2 ≤ y)
    (hp : S.prodPrimes = ∏ p ∈ good y d, p)
    (hn : ∀ p ∈ good y d, S.nu p = rho r n p)
    (hm : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ))
    (ht : 0 ≤ S.totalMass) :
    S.siftedSum ≤ 2 * S.totalMass / mass y r n d + (y:ℝ)^48 := by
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
  · rw [div_le_div_iff₀ (normalizer_pos S hz) (wt_mass _ _ _ _)]
    calc
      _ ≤ S.totalMass * (2 * normalizer S z) :=
        mul_le_mul_of_nonneg_left (retainHalf S y r n d hy hp hn) ht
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
lemma counted (n y t : ℕ) (δ a b : ℤ)
    (ab : (a = n ∧ b = (n:ℤ)-δ) ∨ (a = (n:ℤ)-δ ∧ b = n))
    (hy : 2 ≤ y) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x < n ∧
      (∀ p ∈ y.primesLE, ¬p ∣ x ∧ ¬(p:ℤ) ∣ (x:ℤ)-a) ∧
      ∀ p ∈ t.primesLE, ¬(p:ℤ) ∣ (x:ℤ)-b) :
    (T.card:ℝ) ≤ 2 * (n:ℝ) / mass y t n (disc n δ) + (y:ℝ)^48 := by
  obtain ⟨S,hp,hn,hm,eq,sub⟩ := buildSieve n y t δ a b ab
  have h := sieveBound S y t n (disc n δ) hy hp hn hm (eq.symm ▸ Nat.cast_nonneg n)
  rw [eq] at h
  exact (sub T hT).trans h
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

end
def localProd (y : ℕ) (b : ℤ) : ℝ :=
  ∏ p ∈ y.primesLE.filter (fun p => 3 < p), if (p:ℤ) ∣ b then 1+32/(p:ℝ) else 1


private def halfProd (y : ℕ) (b : ℤ) : ℝ :=
  ∏ p ∈ y.primesLE.filter (fun p => 3 < p), if (p:ℤ) ∣ b then costBoost p else 1

private lemma localProd_one (y : ℕ) (b : ℤ) : 1 ≤ localProd y b := by
  apply one_le_prod₀
  intro p _
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

private lemma powerBoost {p : ℕ} (hp : 3 < p) : costBoost p ^ 6 ≤ 1+32/(p:ℝ) := by
  have h : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith
  have e : costBoost p = (p:ℝ)/(p-1) := by
    unfold costBoost
    rw [show 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp, inv_div]
  let t := costBoost p
  have ht : t ≤ 4/3 := by rw [show t = _ from e,div_le_div_iff₀ hp1 (by norm_num)];linarith
  have he : t-1 = 1/((p:ℝ)-1) := by
    rw [show t = _ from e]
    field_simp
    ring
  have ht0 : 0 ≤ t := by rw [show t = _ from e]; positivity
  have bound : t^5+t^4+t^3+t^2+t+1 ≤ 20 := by
    calc
      _ ≤ ((4:ℝ)/3)^5+(4/3)^4+(4/3)^3+(4/3)^2+4/3+1 := by gcongr
      _ ≤ _ := by norm_num
  calc
    t^6 = 1 + (t-1)*(t^5+t^4+t^3+t^2+t+1) := by ring
    _ ≤ 1 + 1/((p:ℝ)-1)*20 := by rw [he];gcongr
    _ ≤ _ := by
      apply add_le_add_right
      field_simp
      linarith

private lemma half_le (y : ℕ) (b : ℤ) : halfProd y b ^ 6 ≤ localProd y b := by
  unfold halfProd localProd
  rw [← prod_pow]
  apply prod_le_prod₀
  · intro p _
    exact Even.pow_nonneg (by decide : Even 6) _
  · intro p hp
    split
    · exact powerBoost (mem_filter.mp hp).2
    · simp

private lemma half_one (y : ℕ) (b : ℤ) : 1 ≤ halfProd y b := by
  apply one_le_prod₀
  intro p hp
  split
  · exact costBoost_one p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
  · exact le_rfl

private lemma pen_split (x : ℝ) (n : ℕ) (δ : ℤ)
    (hx : 0 < x) (hl : 1 ≤ Real.log x) (hd : 0 < disc n δ)
    (hdx : Real.log (disc n δ) ≤ x) :
    penalty (disc n δ) ≤
      halfProd ⌊x⌋₊ δ * halfProd ⌊x⌋₊ ((n:ℤ)-δ) * Real.exp 2 := by
  let y := ⌊x⌋₊
  let S := y.primesLE.filter (fun p => 3 < p)
  let T := (disc n δ).primeFactors.filter (fun p => 3 < p)
  let B := T.filter (fun p => p ≤ y)
  have sub : B ⊆ S := by
    intro p m
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨c,d⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨b,Nat.prime_of_mem_primeFactors c⟩,d⟩
  let F := fun p : ℕ =>
    (if (p:ℤ) ∣ δ then costBoost p else 1) * (if (p:ℤ) ∣ (n:ℤ)-δ then costBoost p else 1)
  have fone (p : ℕ) (m : p ∈ S) : 1 ≤ F p := by
    have h := costBoost_one p (Nat.prime_of_mem_primesLE (mem_filter.mp m).1)
    unfold F
    exact one_le_mul_of_one_le_of_one_le (by split <;> simp [h]) (by split <;> simp [h])
  have small : (∏ p ∈ B, costBoost p) ≤ halfProd y δ * halfProd y ((n:ℤ)-δ) := by
    unfold halfProd
    rw [← prod_mul_distrib]
    refine le_trans (b := ∏ p ∈ B, F p) ?_
      (prod_le_prod_of_subset_of_one_le₀ sub
        (fun p m => zero_le_one.trans (fone p (sub m))) (fun p m _ => fone p m))
    apply prod_le_prod₀
    · intro p m
      exact zero_le_one.trans (costBoost_one _ (Nat.prime_of_mem_primesLE (mem_filter.mp (sub m)).1))
    intro p m
    have pp := Nat.prime_of_mem_primesLE (mem_filter.mp (sub m)).1
    have cb := costBoost_one p pp
    have dv := Nat.dvd_of_mem_primeFactors (mem_filter.mp (mem_filter.mp m).1).1
    obtain hv|hv := pp.dvd_mul.mp dv
    · have he : (p:ℤ) ∣ δ := by
        rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
        exact hv
      unfold F
      rw [ite_eq_left he]
      exact le_mul_of_one_le_right (zero_le_one.trans cb) (by split <;> simp [cb])
    · have he : (p:ℤ) ∣ (n:ℤ)-δ := by
        rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
        exact hv
      unfold F
      rw [ite_eq_left he]
      exact le_mul_of_one_le_left (zero_le_one.trans cb) (by split <;> simp [cb])
  have pos (p : ℕ) (m : p ∈ T) : 1 ≤ costBoost p :=
    costBoost_one p (Nat.prime_of_mem_primeFactors (mem_filter.mp m).1)
  have large : (∏ p ∈ T.filter (fun p => ¬p ≤ y), costBoost p) ≤ Real.exp 2 := by
    apply le_trans _ (costLargePart x (disc n δ) hx hl hd hdx)
    refine prod_le_prod_of_subset_of_one_le₀ (filter_subset_filter _ (filter_subset _ _))
      (fun p m => zero_le_one.trans (pos p (mem_filter.mp m).1)) ?_
    intro p m _
    exact costBoost_one p (Nat.prime_of_mem_primeFactors (mem_filter.mp m).1)
  change (∏ p ∈ T, costBoost p) ≤ _
  rw [← prod_filter_mul_prod_filter_not T (fun p => p ≤ y)]
  exact mul_le_mul small large
    (prod_nonneg (fun p m => zero_le_one.trans (pos p (mem_filter.mp m).1)))
    (mul_nonneg (zero_le_one.trans (half_one _ _)) (zero_le_one.trans (half_one _ _)))

lemma discLocal (n : ℕ) (δ : ℤ) (hδ : δ ≠ 0) (hd : δ.natAbs < n)
    (hl : 4 ≤ Real.log n) (hll : 1 ≤ Real.log (Real.log n)) :
    let y := ⌊(Real.log n)^2⌋₊
    penalty (disc n δ) ^ 3 ≤
      Real.exp 2 ^ 3 * (localProd y δ + localProd y ((n:ℤ)-δ)) := by
  intro y
  have hn : 2 ≤ n := by omega
  have hp : 0 < disc n δ := Nat.mul_pos (Int.natAbs_pos.mpr hδ) (Int.natAbs_pos.mpr (by omega))
  have htop : disc n δ ≤ n^3 := by
    have ha : ((n:ℤ)-δ).natAbs ≤ 2*n := by omega
    calc
      _ ≤ n*(2*n) := Nat.mul_le_mul hd.le ha
      _ ≤ n*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hn)
      _ = _ := by ring
  have hdlog : Real.log (disc n δ) ≤ (Real.log n)^2 := by
    refine (Real.log_le_log (by exact_mod_cast hp) (Nat.cast_le.mpr htop)).trans ?_
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    nlinarith
  have hlog : 1 ≤ Real.log ((Real.log n)^2) := by
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith only [hll]
  have px := pen_split ((Real.log n)^2) n δ (by nlinarith)
    hlog hp hdlog
  have pos : 0 ≤ penalty (disc n δ) :=
    prod_nonneg (fun p m => zero_le_one.trans
      (costBoost_one p (Nat.prime_of_mem_primeFactors (mem_filter.mp m).1)))
  let a := halfProd y δ
  let b := halfProd y ((n:ℤ)-δ)
  calc
    _ ≤ (a * b * Real.exp 2)^3 := pow_le_pow_left₀ pos px _
    _ = Real.exp 2 ^ 3 * (a^3*b^3) := by ring
    _ ≤ Real.exp 2 ^ 3 * (a^6 + b^6) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [sq_nonneg (a^3-b^3),sq_nonneg (a^3),sq_nonneg (b^3)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (half_le y δ)
      (half_le y ((n:ℤ)-δ))) (by positivity)

lemma ap_congr (m : ℕ) (hm : ∃ j : ℕ, m = 2^j) (σ b : ℤ) (hs : σ = 1 ∨ σ = -1)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p) (x y : ℕ)
    (hx : ∀ p ∈ T, (p:ℤ) ∣ b + σ * (x:ℤ) * (2*(m:ℤ)))
    (hy : ∀ p ∈ T, (p:ℤ) ∣ b + σ * (y:ℤ) * (2*(m:ℤ))) :
    x ≡ y [MOD ∏ p ∈ T, p] := by
  by_cases hxy : x = y
  · subst y; rfl
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd]
  have hsub : T ⊆ ((y:ℤ)-x).natAbs.primeFactors := by
    intro p hpt
    obtain ⟨hpp,hp3⟩ := hp p hpt
    refine Nat.mem_primeFactors.mpr ⟨hpp,?_,by omega⟩
    have h := dvd_sub (hy p hpt) (hx p hpt)
    have hσ : σ.natAbs = 1 := by rcases hs with rfl | rfl <;> rfl
    rw [show b + σ * (y:ℤ) * (2*(m:ℤ)) - (b + σ * (x:ℤ) * (2*(m:ℤ))) =
      σ * ((y:ℤ) - x) * (2*(m:ℤ)) by ring, Int.natCast_dvd, Int.natAbs_mul,
      Int.natAbs_mul, hσ, one_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
    have hn : ¬p ∣ 2 := fun h2 => (not_le_of_gt (by omega : 2 < p))
      (Nat.le_of_dvd (by omega) h2)
    rcases hpp.dvd_mul.mp h with e | e
    · exact e
    obtain ⟨k,hk⟩ := hm
    rw [hk] at e
    rcases hpp.dvd_mul.mp e with h2 | hk'
    · exact (hn h2).elim
    · exact (hn (hpp.dvd_of_dvd_pow hk')).elim
  exact (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)

lemma ap_card (m H : ℕ) (hm : ∃ j : ℕ, m = 2^j) (σ b : ℤ) (hs : σ = 1 ∨ σ = -1)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (A : Finset ℕ) (hb : ∀ x ∈ A, x ≤ H)
    (ha : ∀ x ∈ A, ∀ p ∈ T, (p:ℤ) ∣ b + σ * (x:ℤ) * (2*(m:ℤ))) :
    (A.card:ℝ) ≤ (H:ℝ) / ↑(∏ p ∈ T, p) + 1 := by
  let d := ∏ p ∈ T, p
  have hcard : A.card ≤ (range (H/d+1)).card := by
    refine card_le_card_of_injOn (fun x => x/d) ?_ ?_
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hb x hx)))
    · intro x hx y hy hd
      have hmod : x % d = y % d :=
        ap_congr m hm σ b hs T hp x y (ha x hx) (ha y hy)
      have he := Nat.mod_add_div x d
      change x / d = y / d at hd
      rw [hmod, hd, Nat.mod_add_div] at he
      exact he.symm
  rw [card_range] at hcard
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

lemma progression (m H y : ℕ) (hm : ∃ j : ℕ, m = 2^j)
    (σ b : ℤ) (hs : σ = 1 ∨ σ = -1) :
    let S := y.primesLE.filter (fun p => 3 < p)
    (∑ j ∈ Icc 1 H, ∏ p ∈ S, if (p:ℤ) ∣ b + σ * (j:ℤ) * (2*(m:ℤ)) then
       1 + 32/(p:ℝ) else 1) ≤
    (H:ℝ) * (∏ p ∈ S, (1 + 32/(p:ℝ)^2)) + ∏ p ∈ S, (1 + 32/(p:ℝ)) := by
  intro S
  let hit := fun j p : ℕ => (p:ℤ) ∣ b + σ * (j:ℤ) * (2*(m:ℤ))
  let w := fun p : ℕ => 32/(p:ℝ)
  let A := fun T : Finset ℕ => (Icc 1 H).filter fun j : ℕ => ∀ p ∈ T, hit j p
  have hex (j : ℕ) : (∏ p ∈ S, if (p:ℤ) ∣ b + σ * (j:ℤ) * (2*(m:ℤ)) then
       1 + 32/(p:ℝ) else 1) =
      ∑ T ∈ S.powerset, if ∀ p ∈ T, hit j p then ∏ p ∈ T, w p else 0 := by
    calc
      _ = ∏ p ∈ S, (1 + if hit j p then w p else 0) := by
        refine prod_congr rfl fun p _ => ?_
        by_cases h : hit j p
        · have hh : (p:ℤ) ∣ b + σ * (j:ℤ) * (2*(m:ℤ)) := h
          simp only [h, hh, ↓reduceIte, w]
        · have hh : ¬(p:ℤ) ∣ b + σ * (j:ℤ) * (2*(m:ℤ)) := h
          simp only [h, hh, ↓reduceIte, add_zero]
      _ = _ := by
        rw [prod_one_add]
        refine sum_congr rfl fun T _ => ?_
        split
        next h =>
          refine prod_congr rfl fun p hp => ?_
          simp only [h p hp, ↓reduceIte]
        next h =>
          push Not at h
          obtain ⟨p,hp,hj⟩ := h
          exact prod_eq_zero hp (by simp only [hj, ↓reduceIte])
  have hterm (T : Finset ℕ) (ht : T ∈ S.powerset) :
      (∑ j ∈ Icc 1 H, if ∀ p ∈ T, hit j p then ∏ p ∈ T, w p else 0) ≤
      (H:ℝ) * (∏ p ∈ T, 32/(p:ℝ)^2) + ∏ p ∈ T, w p := by
    have hp : ∀ p ∈ T, p.Prime ∧ 3 < p := by
      intro p h
      obtain ⟨hp',h3⟩ := mem_filter.mp (mem_powerset.mp ht h)
      exact ⟨Nat.prime_of_mem_primesLE hp',h3⟩
    have hcard := ap_card m H hm σ b hs T hp (A T)
      (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2)
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    have hw : 0 ≤ ∏ p ∈ T, w p := prod_nonneg fun p _ => by dsimp [w]; positivity
    apply le_trans (mul_le_mul_of_nonneg_right hcard hw)
    have he : (∏ p ∈ T, 32/(p:ℝ)^2) = (∏ p ∈ T, w p) / ↑(∏ p ∈ T, p) := by
      rw [Nat.cast_prod, ← prod_div_distrib]
      refine prod_congr rfl fun p _ => ?_
      dsimp only [w]
      ring
    rw [he]
    exact le_of_eq (by ring)
  simp_rw [hex]
  rw [sum_comm, prod_one_add, prod_one_add, mul_sum, ← sum_add_distrib]
  exact sum_le_sum hterm

section
open Filter

private lemma pbBern (x z : ℝ) (hx : 0 < x) (hz : 1 + 1/x ≤ z) :
    1 + 32/x ≤ z^32 := by
  have hn : -2 ≤ 1/x := by linarith [show 0 ≤ 1/x by positivity]
  calc
    _ = 1 + ((32:ℕ):ℝ) * (1/x) := by norm_num; ring
    _ ≤ (1 + 1/x)^32 := one_add_mul_le_pow hn 32
    _ ≤ z^32 := pow_le_pow_left₀ (by positivity) hz _

private lemma pbFirst (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE.filter (fun p => 3 < p), (1 + 32/(p:ℝ)^2)) ≤ (2:ℝ)^32 := by
  let S := y.primesLE.filter (fun p => 3 < p)
  have hs : S ⊆ y.primesLE := filter_subset _ _
  have hp (p : ℕ) (h : p ∈ S) : 2 ≤ p := (Nat.prime_of_mem_primesLE (hs h)).two_le
  have hnn (p : ℕ) (h : p ∈ S) : 0 ≤ costCorr p :=
    zero_le_one.trans (costCorr_one p (hp _ h))
  calc
    _ ≤ ∏ p ∈ S, (costCorr p)^32 := by
      refine prod_le_prod₀ (fun p _ => by positivity) ?_
      intro p h
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp p h
      have hx : 0 < (p:ℝ)^2 := by nlinarith
      have hxx : 0 < (p:ℝ)^2 - 1 := by nlinarith
      refine pbBern _ _ hx ?_
      unfold costCorr
      field_simp
      nlinarith
    _ = (∏ p ∈ S, costCorr p)^32 := prod_pow _ _ _
    _ ≤ _ := by
      apply pow_le_pow_left₀ (prod_nonneg hnn)
      exact (prod_le_prod_of_subset_of_one_le₀ hs hnn
        (fun p h _ => costCorr_one p (Nat.prime_of_mem_primesLE h).two_le)).trans (costCorr_le y hy)

private lemma pbSecond (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE.filter (fun p => 3 < p), (1 + 32/(p:ℝ))) ≤
      (4 * (1+4*Real.log y))^32 := by
  let S := y.primesLE.filter (fun p => 3 < p)
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp h).1
  have hsmall := costSmallPart y (∏ p ∈ S, p) hy
  have hf : S.filter (fun p => p ≤ y) = S :=
    filter_true_of_mem fun p h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).1
  rw [Nat.primeFactors_prod hp, hf] at hsmall
  calc
    _ ≤ ∏ p ∈ S, (costBoost p)^32 := by
      refine prod_le_prod₀ (fun p _ => by positivity) ?_
      intro p h
      have hx : 0 < (p:ℝ) := by exact_mod_cast (hp p h).pos
      refine pbBern _ _ hx ?_
      rw [costFactor p (hp p h),one_div]
      exact le_mul_of_one_le_right (by positivity) (costCorr_one p (hp p h).two_le)
    _ = (∏ p ∈ S, costBoost p)^32 := prod_pow _ _ _
    _ ≤ _ := pow_le_pow_left₀ (prod_nonneg fun p h =>
      zero_le_one.trans (costBoost_one p (hp p h))) hsmall _

lemma progBound : ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    let L := Real.log n
    let H := ⌈8 * Real.sqrt L⌉₊
    let y := ⌊L^2⌋₊
    ∀ m : ℕ, (∃ j : ℕ, m = 2^j) →
    ∀ σ b : ℤ, σ = 1 ∨ σ = -1 →
    (∑ j ∈ Icc 1 H, localProd y (b + σ * (j:ℤ) * (2*(m:ℤ)))) ≤ K * Real.sqrt L := by
  refine ⟨9*2^32 + (36*64)^32, by positivity, ?_⟩
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp lim
  apply eventually_atTop.mp
  filter_upwards [lim.eventually_ge_atTop 2,lim'.eventually_ge_atTop 1] with n hL hll
  intro L H y m hm σ b hσ
  change 2 ≤ L at hL
  change 1 ≤ Real.log L at hll
  have hL0 : 0 < L := by linarith
  have hs : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by linarith)
  have hH : (H:ℝ) ≤ 9 * Real.sqrt L := by
    have he : (H:ℝ) < 8 * Real.sqrt L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hy : 2 ≤ y := (Nat.le_floor_iff (by positivity : 0 ≤ L^2)).mpr (by norm_num; nlinarith)
  have hy0 : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hy1 : 1 ≤ (y:ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
  have hly : Real.log y ≤ 2 * Real.log L := by
    have h := Real.log_le_log hy0 (Nat.floor_le (by positivity : 0 ≤ L^2))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlog : 4 * (1 + 4 * Real.log y) ≤ (36*64) * L^((1:ℝ)/64) := by
    have h := Real.log_le_rpow_div hL0.le (by norm_num : (0:ℝ)<1/64)
    linarith only [h,hly,hll]
  have hpow : (L^((1:ℝ)/64))^32 = Real.sqrt L := by
    rw [← Real.rpow_mul_natCast hL0.le, Real.sqrt_eq_rpow]
    norm_num
  apply (progression m H y hm σ b hσ).trans
  rw [add_mul]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul hH (pbFirst y hy) (prod_nonneg fun _ _ => by positivity)
      (by positivity)).trans_eq
    ring
  · apply (pbSecond y hy).trans
    have hly0 := Real.log_nonneg hy1
    apply (pow_le_pow_left₀ (by positivity) hlog 32).trans_eq
    rw [mul_pow,hpow]
end
lemma average : ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
    let L := Real.log n
    let H := ⌈8 * Real.sqrt L⌉₊
    ∀ m : ℕ, 0 < m → (∃ j : ℕ, m = 2^j) →
    ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    let δ := fun j : ℕ => σ * (j:ℤ) * (2*(m:ℤ))
    (∑ j ∈ (Icc 1 H).filter (fun j => (δ j).natAbs < n),
        penalty (disc n (δ j)) ^ 3) ≤ K * Real.sqrt L := by
  obtain ⟨K,hK,N,hN⟩ := progBound
  refine ⟨Real.exp 2 ^ 3 * (K+K),by positivity,?_⟩
  apply Filter.eventually_atTop.mp
  have lim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Filter.Tendsto (fun n : ℕ => Real.log (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp lim
  filter_upwards [Filter.eventually_ge_atTop N,lim.eventually_ge_atTop 4,
    lim'.eventually_ge_atTop 1] with n hn hL hLL
  intro _ L H m hm hp σ hs δ
  let y := ⌊L^2⌋₊
  let S := (Icc 1 H).filter (fun j : ℕ => (δ j).natAbs < n)
  have h1 : (∑ j ∈ Icc 1 H, localProd y (δ j)) ≤ K * Real.sqrt L := by
    simpa only [zero_add] using hN n hn m hp σ 0 hs
  have h2 : (∑ j ∈ Icc 1 H, localProd y ((n:ℤ) - δ j)) ≤ K * Real.sqrt L := by
    have hs' : -σ = 1 ∨ -σ = -1 := by omega
    simpa only [neg_mul, sub_eq_add_neg] using hN n hn m hp (-σ) n hs'
  calc
    _ ≤ ∑ j ∈ S, Real.exp 2 ^ 3 * (localProd y (δ j) + localProd y ((n:ℤ)-δ j)) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hmem,habs⟩ := mem_filter.mp hj
      have ne : δ j ≠ 0 := by
        have : 0 < j := (mem_Icc.mp hmem).1
        have s0 : σ ≠ 0 := by omega
        unfold δ
        exact mul_ne_zero (mul_ne_zero s0 (by positivity)) (by positivity)
      exact discLocal n (δ j) ne habs hL hLL
    _ ≤ ∑ j ∈ Icc 1 H, Real.exp 2 ^ 3 * (localProd y (δ j) + localProd y ((n:ℤ)-δ j)) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro j _ _
      exact mul_nonneg (by positivity)
        (add_nonneg (zero_le_one.trans (localProd_one _ _)) (zero_le_one.trans (localProd_one _ _)))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,mul_assoc,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

section
open Filter

private def scBoost (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

private lemma scOne (p : ℕ) (hp : p.Prime) : 1 ≤ scBoost p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have u := inv_lt_one_of_one_lt₀ h
  unfold scBoost
  rw [le_inv_comm₀ (by norm_num) (by linarith)]
  simp only [inv_one]
  exact sub_le_self _ (by positivity)

private lemma scPen (d : ℕ) : 1 ≤ penalty d :=
  one_le_prod₀ fun p hp => scOne p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)

private def scEuler (y d : ℕ) := ∏ p ∈ good y d, scBoost p

private lemma scPos (y d : ℕ) : 0 < scEuler y d :=
  prod_pos fun p hp => zero_lt_one.trans_le (scOne p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))

private lemma scEulerBound (y d : ℕ) (hd : 0 < d) :
    Real.log ((y:ℝ)+1) ≤ scEuler y d * (3 * penalty d) := by
  let B := y.primesLE.filter fun p => ¬ (3 < p ∧ ¬ p ∣ d)
  let S := d.primeFactors.filter fun p => 3 < p
  have sub : B ⊆ insert 2 (insert 3 S) := by
    intro p hp
    obtain ⟨pm,pe⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primesLE pm
    have := pp.two_le
    rcases (show p = 2 ∨ p = 3 ∨ (3 < p ∧ p ∣ d) by omega) with h|h|⟨h,dv⟩
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_insert.mpr (.inl h))
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dv,hd.ne'⟩,h⟩))
  have prime (p : ℕ) (hp : p ∈ insert 2 (insert 3 S)) : p.Prime := by
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hm
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1
  have corr : (∏ p ∈ B, scBoost p) ≤ 3 * penalty d := by
    calc
      _ ≤ ∏ p ∈ insert 2 (insert 3 S), scBoost p :=
        prod_le_prod_of_subset_of_one_le₀ sub
          (fun p hp => zero_le_one.trans (scOne p (prime p (sub hp))))
          (fun p hp _ => scOne p (prime p hp))
      _ = _ := by
        rw [prod_insert (by simp [S]),prod_insert (by simp [S]),← mul_assoc,
          show scBoost 2 * scBoost 3 = 3 by norm_num [scBoost]]
        rfl
  apply (CentralSelberg.harmonic_product y).trans
  change (∏ p ∈ y.primesLE, scBoost p) ≤ _
  rw [← prod_filter_mul_prod_filter_not y.primesLE (fun p => 3 < p ∧ ¬ p ∣ d)]
  exact mul_le_mul_of_nonneg_left corr (scPos y d).le

private lemma scTot (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, scBoost p) = (n:ℝ) / n.totient := by
  have ht : (n.totient:ℝ) = (n:ℝ) * ∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  have a : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have b : (∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹)) ≠ 0 := by
    intro e
    rw [e,mul_zero] at ht
    exact a.ne' ht
  unfold scBoost
  rw [prod_inv_distrib,eq_div_iff a.ne',ht,mul_left_comm,inv_mul_cancel₀ b,mul_one]

private lemma scFactor (k p : ℕ) (hp : p.Prime) (hk : k < p) :
    scBoost p ^ k ≤ 1 + ((k:ℝ)/p) / (1 - (k:ℝ)/p) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h' : (0:ℝ) < p := by linarith
  have h₀ : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  have hρ : 0 < 1 - (k:ℝ)/p := sub_pos.mpr ((div_lt_one h').mpr (by exact_mod_cast hk))
  have hpK : 0 < (p:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have hB : 1 - (k:ℝ)/p ≤ (1 - (p:ℝ)⁻¹)^k := by
    simpa only [div_eq_mul_inv, mul_neg, sub_eq_add_neg] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith) k
  rw [scBoost, inv_pow]
  refine (one_div_le_one_div_of_le hρ hB |>.trans_eq ?_) |>.trans' (le_of_eq (one_div _).symm)
  field_simp
  ring

/- At primes dividing n exactly one root is lost, even in the shorter range. -/
private lemma scLocal (t n p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    scBoost p ^ 2 * (if p ≤ t then scBoost p else 1) ≤
      (if p ∣ n then scBoost p else 1) * (1 + rho t n p / (1-rho t n p)) := by
  let k : ℕ := (if p ≤ t then 3 else 2) - (if p ∣ n then 1 else 0)
  have hk : k < p := by unfold k; split_ifs <;> omega
  have rk : rho t n p = (k:ℝ)/p := by unfold k rho; split_ifs <;> norm_num
  have eq : scBoost p ^ 2 * (if p ≤ t then scBoost p else 1) =
      (if p ∣ n then scBoost p else 1) * scBoost p ^ k := by
    unfold k
    split_ifs <;> norm_num <;> ring
  rw [eq,rk]
  have hb := zero_lt_one.trans_le (scOne p hp)
  exact mul_le_mul_of_nonneg_left (scFactor k p hp hk) (by split <;> positivity)

private lemma scMass (y t n d : ℕ) (ht : t ≤ y) (hn : 0 < n) (hd : 0 < d) :
    0 < mass y t n d ∧ Real.log ((y:ℝ)+1)^2 * Real.log ((t:ℝ)+1) ≤
      (3 * penalty d)^3 * ((n:ℝ)/n.totient * mass y t n d) := by
  have eq : good t d = (good y d).filter (fun p => p ≤ t) := by
    ext p
    simp only [good, mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans ht,h.1.2⟩,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
  have pos : 0 < mass y t n d := by
    apply prod_pos
    intro p hp
    have h3 : (3:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
    have ph : (0:ℝ) < p := by linarith
    have rp : 0 < rho t n p ∧ rho t n p < 1 := by
      unfold rho
      rw [div_lt_one ph, lt_div_iff₀ ph]
      split_ifs <;> constructor <;> linarith
    exact add_pos zero_lt_one (div_pos rp.1 (sub_pos.mpr rp.2))
  let B := (good y d).filter (fun p => p ∣ n)
  have sub : B ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨m,hv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp m).1,hv,hn.ne'⟩
  have corr : (∏ p ∈ B, scBoost p) ≤ (n:ℝ)/n.totient := by
    rw [← scTot n hn]
    exact prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (scOne p (Nat.prime_of_mem_primeFactors (sub hp))))
      (fun p hp _ => scOne p (Nat.prime_of_mem_primeFactors hp))
  have bnd : scEuler y d ^2 * scEuler t d ≤ ((n:ℝ)/n.totient)*mass y t n d := by
    apply le_trans _ (mul_le_mul_of_nonneg_right corr pos.le)
    unfold scEuler mass B
    rw [eq, ← prod_pow, prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod₀
    · intro p hp
      have := zero_lt_one.trans_le (scOne p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
      split <;> positivity
    · intro p hp
      exact scLocal t n p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1) (mem_filter.mp hp).2.1
  have cost := scPen d
  refine ⟨pos,?_⟩
  calc
    _ ≤ (scEuler y d * (3*penalty d))^2 * (scEuler t d*(3*penalty d)) :=
      mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg (by simp)) (scEulerBound y d hd) _)
       (scEulerBound t d hd) (Real.log_nonneg (by simp)) (sq_nonneg _)
    _ = (3*penalty d)^3 * (scEuler y d^2*scEuler t d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bnd (by positivity)

private lemma scGrowth : ∀ᶠ n : ℕ in atTop, (Real.log n)^3 ≤ Real.sqrt n := by
  have a := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually a] with n hn
  have lr := Real.log_natCast_nonneg n
  simpa only [Real.norm_eq_abs, Real.rpow_ofNat, abs_of_nonneg (by positivity : 0≤(Real.log n)^3),
      ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _), one_mul] using hn

private lemma scCuts (n : ℕ) (hn : 0 < n) (hl : 128 ≤ Real.log n) (ℓ : ℝ)
    (hℓ : 0 ≤ ℓ) (hu : 4*ℓ ≤ Real.log n) :
    let L := Real.log n
    let y := ⌊Real.exp (L/128)⌋₊
    let t := ⌊Real.exp (ℓ/128)⌋₊
    2 ≤ y ∧ (y:ℝ)^4 ≤ n ∧ (t:ℝ) ≤ Real.exp ℓ ∧ t ≤ y ∧ L ≤ 128 * Real.log ((y:ℝ)+1) ∧
    ℓ ≤ 128 * Real.log ((t:ℝ)+1) ∧ (y:ℝ)^48 ≤ Real.sqrt n := by
  intro L y t
  let u := Real.exp (L/128)
  have up : 0 < u := Real.exp_pos _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hy : 2 ≤ y := by
    apply (Nat.le_floor_iff up.le).mpr
    norm_num
    change 128 ≤ L at hl
    unfold u
    linarith [Real.add_one_le_exp (L/128)]
  have hu128 : u^128 = n := by
    unfold u
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show 128 * (L/128) = L by ring]
    exact Real.exp_log hn0
  have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have low := pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le up.le : (y:ℝ) ≤ u) 128
  have high := pow_le_pow_left₀ up.le (Nat.lt_floor_add_one u).le 128
  rw [hu128] at low high
  refine ⟨hy,(pow_le_pow_right₀ hy1 (by decide : 4 ≤ 128)).trans low,?_,?_,?_,?_,?_⟩
  · exact (Nat.floor_le (Real.exp_pos (ℓ/128)).le).trans (Real.exp_le_exp.mpr (by linarith))
  · change 4*ℓ ≤ L at hu
    exact Nat.floor_mono (Real.exp_le_exp.mpr (show ℓ/128 ≤ L/128 by linarith))
  · simpa only [Real.log_pow,Nat.cast_ofNat,y,u,L] using Real.log_le_log hn0 high
  · have h : ℓ/128 ≤ Real.log ((t:ℝ)+1) :=
      (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) (Nat.lt_floor_add_one _).le)
    linarith
  · apply (Real.le_sqrt (by positivity) hn0.le).mpr
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hy1 (by decide : 48*2 ≤ 128)).trans low

lemma scales : ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
    let L := Real.log n
    let Y := ((n:ℝ) / L^2) * n / (Nat.totient n : ℝ)
    ∀ ℓ : ℝ, Real.sqrt L ≤ ℓ → 4*ℓ ≤ L →
    ∃ y t : ℕ, 2 ≤ y ∧ (y:ℝ)^4 ≤ n ∧ (t:ℝ) ≤ Real.exp ℓ ∧
      ∀ d : ℕ, 0 < d →
        (2 * (n:ℝ) / mass y t n d + (y:ℝ)^48) * ℓ ≤ K * Y * penalty d ^ 3 := by
  let K : ℝ := 2*128^3*3^3
  refine ⟨K+1,by unfold K; positivity, ?_⟩
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [lim.eventually_ge_atTop 128,scGrowth] with n hl hg
  intro hn L Y ℓ hs hu
  have hn0 : 0 < n := by omega
  have hL : 0 < L := by change 128 ≤ L at hl; linarith
  have hℓ := (Real.sqrt_nonneg L).trans hs
  let y := ⌊Real.exp (L/128)⌋₊
  let t := ⌊Real.exp (ℓ/128)⌋₊
  obtain ⟨hy2,hy4,hte,hty,hlogy,hlogt,hy48⟩ := scCuts n hn0 hl ℓ hℓ hu
  refine ⟨y,t,hy2,hy4,hte,?_⟩
  intro d hd
  obtain ⟨hm,bd⟩ := scMass y t n d hty hn0 hd
  have key : L^2*ℓ ≤ 128^3 * ((3*penalty d)^3 * ((n:ℝ)/n.totient * mass y t n d)) := by
    calc
      _ ≤ (128*Real.log ((y:ℝ)+1))^2*(128*Real.log ((t:ℝ)+1)) :=
        mul_le_mul (pow_le_pow_left₀ hL.le hlogy 2) hlogt hℓ (sq_nonneg _)
      _ = 128^3*(Real.log ((y:ℝ)+1)^2*Real.log ((t:ℝ)+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bd (by norm_num)
  have hφ : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn0
  have main : 2*(n:ℝ)/mass y t n d * ℓ ≤ K*Y*penalty d^3 := by
    calc
      _ = (2*(n:ℝ)/mass y t n d/L^2)*(L^2*ℓ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left key
        (by positivity : 0 ≤ 2*(n:ℝ)/mass y t n d/L^2)
      _ = K*Y*penalty d^3 := by unfold K Y; field_simp
  have hpn := scPen d
  have hfn : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have er : (y:ℝ)^48*ℓ ≤ Y*penalty d^3 := by
    calc
      _ ≤ (n:ℝ)/L^2 := by
        rw [le_div_iff₀ (by positivity),mul_assoc]
        have bound : ℓ*L^2 ≤ Real.sqrt n := by
          apply le_trans _ (show L^3 ≤ Real.sqrt n from hg)
          exact (mul_le_mul_of_nonneg_right (by linarith : ℓ ≤ L) (sq_nonneg L)).trans_eq (by ring)
        exact (mul_le_mul hy48 bound (by positivity) (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (by positivity))
      _ ≤ Y := by
        unfold Y
        rw [le_div_iff₀ hφ]
        exact mul_le_mul_of_nonneg_left hfn (by positivity)
      _ ≤ Y*penalty d^3 := le_mul_of_one_le_right (by unfold Y; positivity) (one_le_pow₀ hpn)
  rw [add_mul]
  exact (add_le_add main er).trans_eq (by ring)

end

lemma mLevel (n : ℕ) (hn : 1024 ≤ n) (hl : 1 ≤ Real.log n) :
    let L := Real.log n
    let H := ⌈8 * Real.sqrt L⌉₊
    let m := (Finset.range (n+1)).sup fun j : ℕ =>
      if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
    0 < m ∧ (∃ j : ℕ, m = 2^j) ∧ n ≤ H*(2*m) := by
  intro L H m
  let B := 8 * Real.sqrt L
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have n64 : (64:ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by omega)
  have l0 : 0 ≤ L := Real.log_natCast_nonneg n
  have sl : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hl
  have b1 : 1 ≤ B := by unfold B; linarith
  have b0 : 0 < B := zero_lt_one.trans_le b1
  have bn : B ≤ (n:ℝ) := by
    have ln : L ≤ (n:ℝ) := Real.log_le_self n0
    have bs : B^2 ≤ (n:ℝ)^2 := by
      unfold B
      nlinarith only [Real.sq_sqrt l0,ln,mul_le_mul_of_nonneg_right n64 n0]
    exact le_of_sq_le_sq bs n0
  let f := fun j : ℕ => if (2:ℝ)^j ≤ (n:ℝ)/B then (2:ℕ)^j else 0
  have z : 0 ∈ range (n+1) := mem_range.mpr (by omega)
  have fz : f 0 = 1 := by
    unfold f
    rw [pow_zero,ite_eq_left ((one_le_div b0).mpr bn),pow_zero]
  have mp : 0 < m := calc
    0 < f 0 := fz.symm ▸ Nat.zero_lt_one
    _ ≤ m := le_sup (f:=f) z
  obtain ⟨j,_,ej⟩ := exists_mem_eq_sup (range (n+1)) ⟨0,z⟩ f
  change m = f j at ej
  have hj : (2:ℝ)^j ≤ (n:ℝ)/B := by
    by_contra h
    unfold f at ej
    rw [ite_eq_right h] at ej
    exact mp.ne' ej
  unfold f at ej
  rw [ite_eq_left hj] at ej
  refine ⟨mp,⟨j,ej⟩,?_⟩
  have jn : j < n := by
    have q : (2:ℝ)^j ≤ n := hj.trans (div_le_self n0 b1)
    exact Nat.lt_two_pow_self.trans_le (by exact_mod_cast q)
  have big : (n:ℝ)/B < (2:ℝ)^(j+1) := by
    by_contra! h
    have hle : f (j+1) ≤ m := le_sup (f:=f) (mem_range.mpr (by omega))
    unfold f at hle
    rw [ite_eq_left h,pow_succ,← ej] at hle
    omega
  have hb : B ≤ (H:ℝ) := Nat.le_ceil B
  have cover : (n:ℝ) ≤ (H:ℝ) * (2 * (m:ℝ)) := by
    calc
      (n:ℝ) ≤ (2:ℝ)^(j+1) * B := ((div_lt_iff₀ b0).mp big).le
      _ ≤ (2:ℝ)^(j+1) * H := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by rw [ej,Nat.cast_pow,Nat.cast_ofNat,pow_succ]; ring
  exact_mod_cast cover

private lemma cover_dif {n m H x y : ℕ} (hb : n ≤ H*(2*m))
    (hxy : x < y) (hy : y < n) (he : x % (2*m) = y % (2*m)) :
    ∃ j : ℕ, j ∈ idx n m H 1 ∧ j ∈ idx n m H (-1) ∧
      (y:ℤ) = (x:ℤ) + (j:ℤ) * (2*(m:ℤ)) := by
  obtain ⟨j,eq⟩ := (Nat.modEq_iff_exists_eq_add hxy.le).mp
    (show x ≡ y [MOD 2*m] from he)
  rw [Nat.mul_comm (2*m)] at eq
  have hj : j*(2*m) < n := by omega
  have pos : 1 ≤ j := by
    by_contra! h
    rw [show j = 0 by omega,zero_mul] at eq
    omega
  have ht : j ≤ H := (Nat.lt_of_mul_lt_mul_right (hj.trans_le hb)).le
  have mem : j ∈ Icc 1 H := mem_Icc.mpr ⟨pos,ht⟩
  refine ⟨j,mem_filter.mpr ⟨mem,?_⟩,mem_filter.mpr ⟨mem,?_⟩,?_⟩
  · simpa [Int.natAbs_mul] using hj
  · simpa [Int.natAbs_mul] using hj
  · exact_mod_cast eq

private lemma cover_mate {m x : ℕ} {S T : Finset ℕ} (hm : 0 < m)
    (hist : ∀ i ∈ range (2*m), (S.filter fun x => x % (2*m) = i).card =
      (T.filter fun x => x % (2*m) = i).card)
    (hx : x ∈ S) (hn : x ∉ T) :
    ∃ y ∈ T, y ≠ x ∧ x % (2*m) = y % (2*m) := by
  have h : 0 < (S.filter fun z => z % (2*m) = x % (2*m)).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [hist _ (mem_range.mpr (Nat.mod_lt _ (by omega)))] at h
  obtain ⟨y,hy⟩ := card_pos.mp h
  obtain ⟨yt,eq⟩ := mem_filter.mp hy
  exact ⟨y,yt,fun e => hn (e ▸ yt),eq.symm⟩

lemma cover (n m H : ℕ) (ℓ : ℝ) (hm : 0 < m) (hb : n ≤ H*(2*m))
    (C : Finset ℕ) (hc : C ⊆ interval n) (hl : ∀ x ∈ C, ℓ < Real.log (n-x).minFac) :
    let B := (interval n).filter fun x => (n-x).Prime
    (∀ i ∈ range (2*m), (B.filter fun x => x % (2*m) = i).card =
      (C.filter fun x => x % (2*m) = i).card) →
    let D := ((interval n).filter fun x => n < x.minFac^4).filter fun x => ¬ (x ∈ B ↔ x ∈ C)
    (D.card:ℝ) ≤ hits n m H ℓ 1 + hits n m H ℓ (-1) := by
  intro B hist D
  let group := fun σ : ℤ =>
    (idx n m H σ).biUnion fun j : ℕ => rows n ℓ (σ * (j:ℤ) * (2*(m:ℤ)))
  have bound (σ : ℤ) : ((group σ).card:ℝ) ≤ hits n m H ℓ σ := by
    unfold group hits
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have sub : D ⊆ group 1 ∪ group (-1) := by
    intro x hx
    obtain ⟨xr,xd⟩ := mem_filter.mp hx
    have xi := (mem_filter.mp xr).1
    have mate : ∃ y ∈ interval n, y ≠ x ∧ x % (2*m) = y % (2*m) ∧
        (((n-x).Prime ∧ ℓ < Real.log (n-y).minFac) ∨
         ((n-y).Prime ∧ ℓ < Real.log (n-x).minFac)) := by
      by_cases xb : x ∈ B
      · have xn : x ∉ C := fun h => xd (iff_of_true xb h)
        obtain ⟨y,yc,ne,eq⟩ := cover_mate hm hist xb xn
        exact ⟨y,hc yc,ne,eq,Or.inl ⟨(mem_filter.mp xb).2,hl y yc⟩⟩
      · have xc : x ∈ C := by
          by_contra hn
          exact xd (iff_of_false xb hn)
        obtain ⟨y,yb,ne,eq⟩ := cover_mate hm (S:=C) (T:=B)
          (fun i hi => (hist i hi).symm) xc xb
        exact ⟨y,(mem_filter.mp yb).1,ne,eq,Or.inr ⟨(mem_filter.mp yb).2,hl x xc⟩⟩
    obtain ⟨y,yi,ne,eq,hp⟩ := mate
    rcases lt_or_gt_of_ne ne with lt | gt
    · have xn := (mem_filter.mp xi).2.2
      obtain ⟨j,_,hj,e⟩ := cover_dif hb lt (by omega) eq.symm
      apply mem_union_right
      refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨xr,y,yi,?_,hp⟩⟩
      rw [neg_one_mul,neg_mul,e]
      ring
    · have yn := (mem_filter.mp yi).2.2
      obtain ⟨j,hj,_,e⟩ := cover_dif hb gt (by omega) eq
      apply mem_union_left
      refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨xr,y,yi,?_,hp⟩⟩
      rw [one_mul,e]
  refine le_trans ?_ (add_le_add (bound 1) (bound (-1)))
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))

lemma rowBound (n y t : ℕ) (ℓ : ℝ) (δ : ℤ) (hy : 2 ≤ y)
    (hy4 : (y:ℝ)^4 ≤ n) (ht : (t:ℝ) ≤ Real.exp ℓ) :
    ((rows n ℓ δ).card:ℝ) ≤ 2 * (2*(n:ℝ) / mass y t n (disc n δ) + (y:ℝ)^48) := by
  have hy4' : y^4 ≤ n := by exact_mod_cast hy4
  have hyy : 2*y ≤ n := calc
    _ ≤ y*y := Nat.mul_le_mul_right _ hy
    _ = y^2 := (sq y).symm
    _ ≤ y^4 := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ n := hy4'
  have hprime (z : ℕ) (hz : 2*z < n) (hp : (n-z).Prime) : y < (n-z).minFac := by
    rw [hp.minFac_eq]
    omega
  have hrough (z : ℕ) (hz : ℓ < Real.log (n-z).minFac) : t < (n-z).minFac := by
    have hpos : (0:ℝ) < (n-z).minFac := by exact_mod_cast Nat.minFac_pos _
    have hh := ht.trans_lt (Real.exp_lt_exp.mpr hz)
    rw [Real.exp_log hpos] at hh
    exact_mod_cast hh
  have havoid (x z u : ℕ) (a : ℤ) (hz : z ≤ n) (he : (x:ℤ)-a = (z:ℤ)-n)
      (hu : u < (n-z).minFac) : ∀ p ∈ u.primesLE, ¬(p:ℤ) ∣ (x:ℤ)-a := by
    intro p hp hdiv
    obtain ⟨hpu,hpp⟩ := Nat.mem_primesLE.mp hp
    have hpd : p ∣ n-z := by
      rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hz, ← neg_sub, Int.dvd_neg, ← he]
      exact hdiv
    exact hu.not_ge ((Nat.minFac_le_of_dvd hpp.two_le hpd).trans hpu)
  let ok := fun (a b : ℤ) (x : ℕ) =>
    (∀ p ∈ y.primesLE, ¬p ∣ x ∧ ¬(p:ℤ) ∣ (x:ℤ)-a) ∧
    ∀ p ∈ t.primesLE, ¬(p:ℤ) ∣ (x:ℤ)-b
  let T := fun a b => (range n).filter (ok a b)
  have hT (a b : ℤ) (hab : (a = n ∧ b = (n:ℤ)-δ) ∨ (a = (n:ℤ)-δ ∧ b = n)) :
      ((T a b).card:ℝ) ≤ 2*(n:ℝ) / mass y t n (disc n δ) + (y:ℝ)^48 := by
    apply counted n y t δ a b hab hy
    intro x hx
    obtain ⟨hr,hx'⟩ := mem_filter.mp hx
    exact ⟨mem_range.mp hr,hx'⟩
  have hsub : rows n ℓ δ ⊆ T n ((n:ℤ)-δ) ∪ T ((n:ℤ)-δ) n := by
    intro x hx
    obtain ⟨hx',z,hz,he,hcases⟩ := mem_filter.mp hx
    obtain ⟨hxi,hxf⟩ := mem_filter.mp hx'
    have hxn := (mem_filter.mp hxi).2.2
    have hzn := (mem_filter.mp hz).2.2
    have hx0 : x ∈ range n := mem_range.mpr (by omega)
    have hpx : ∀ p ∈ y.primesLE, ¬p ∣ x := by
      intro p hp hd
      obtain ⟨hpy,hpp⟩ := Nat.mem_primesLE.mp hp
      have hle := (Nat.minFac_le_of_dvd hpp.two_le hd).trans hpy
      exact hxf.not_ge ((Nat.pow_le_pow_left hle 4).trans hy4')
    have ax (u : ℕ) := havoid x x u n (by omega) rfl
    have az (u : ℕ) := havoid x z u ((n:ℤ)-δ) (by omega) (by omega)
    rcases hcases with ⟨hp,hr⟩ | ⟨hp,hr⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hx0,fun p h => ⟨hpx p h,
        ax y (hprime x hxn hp) p h⟩,az t (hrough z hr)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx0,fun p h => ⟨hpx p h,
        az y (hprime z hzn hp) p h⟩,ax t (hrough x hr)⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [two_mul]
  apply le_trans (Nat.cast_le.mpr hc)
  rw [Nat.cast_add]
  exact add_le_add (hT _ _ (Or.inl ⟨rfl,rfl⟩)) (hT _ _ (Or.inr ⟨rfl,rfl⟩))
end
end SiftU3

theorem Conjectures.TriangleLogSaving.Gu03 : (open scoped Classical in
∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n : ℝ) / L^2
let Y := Z * n / (Nat.totient n : ℝ)
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let hist := fun (S T : Finset ℕ) => ∀ i ∈ Finset.range (2*m),
   (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card
let good := fun (l : ℝ) (C : Finset ℕ) =>
   C ⊆ I ∧ ∀ x ∈ C, l < Real.log (n-x).minFac
let R := I.filter fun x => n < x.minFac^4
∀ l : ℝ, Real.sqrt L ≤ l → 4*l ≤ L →
∀ C : Finset ℕ, good l C → hist B C →
let D := R.filter fun x => ¬ (x ∈ B ↔ x ∈ C)
(D.card:ℝ)*l ≤ K*Y*Real.sqrt L) := by
  obtain ⟨K,hK,N,hN⟩ := SiftU3.scales
  obtain ⟨J,hJ,M,hM⟩ := SiftU3.average
  refine ⟨4*K*J, by positivity, ?_⟩
  apply Filter.eventually_atTop.mp
  have lim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop N,Filter.eventually_ge_atTop M,
    lim.eventually_ge_atTop 1] with n hn hm hl
  intro hb _ L Z Y I B m hist good R ℓ hl1 hl2 C hc hg D
  let H := ⌈8 * Real.sqrt L⌉₊
  have hY : 0 ≤ Y := by unfold Y Z; positivity
  have hl0 : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans hl1
  obtain ⟨mp,mj,ml⟩ := SiftU3.mLevel n hb hl
  obtain ⟨y,t,hy,hy4,ht,hu⟩ := hN n hn hb ℓ hl1 hl2
  have hit (σ : ℤ) (hs : σ = 1 ∨ σ = -1) :
      SiftU3.hits n m H ℓ σ * ℓ ≤ 2*(K*Y)*(J*Real.sqrt L) := by
    let δ := fun j : ℕ => σ * (j:ℤ) * (2*(m:ℤ))
    unfold SiftU3.hits
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ SiftU3.idx n m H σ, 2*(K*Y)*SiftU3.penalty (SiftU3.disc n (δ j)) ^ 3 := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hj
        have ne : δ j ≠ 0 := by
          have hm0 : 0 < m := mp
          have hj0 : 0 < j := (Finset.mem_Icc.mp hi).1
          have hs0 : σ ≠ 0 := by omega
          unfold δ
          exact mul_ne_zero (mul_ne_zero hs0 (by positivity)) (by positivity)
        change (δ j).natAbs < n at hd
        have hd0 : 0 < SiftU3.disc n (δ j) :=
          Nat.mul_pos (Int.natAbs_pos.mpr ne) (Int.natAbs_pos.mpr (by omega))
        refine (mul_le_mul_of_nonneg_right
          (SiftU3.rowBound n y t ℓ (δ j) hy hy4 ht) hl0).trans ?_
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hu _ hd0) (by norm_num)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hM n hm hb m mp mj σ hs) (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (SiftU3.cover n m H ℓ mp ml C hc.1 hc.2 hg) hl0).trans ?_
  rw [add_mul]
  refine (add_le_add (hit 1 (Or.inl rfl)) (hit (-1) (Or.inr rfl))).trans_eq ?_
  ring

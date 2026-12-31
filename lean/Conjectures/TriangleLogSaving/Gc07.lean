import Mathlib
import Conjectures.TriangleLogSaving.Gf05

/- The two-scale weight argument below adapts the Apache-2.0 proofs in
   Conjectures.TriangleLogSaving.Gf05 (SiftGU) and the Selberg sieve of
   Conjectures.Goldbach.BinaryShiftShortMixedEnergy.
   Here the polynomial and the number of excluded classes vary at a cutoff. -/

open Finset Filter
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open SiftGU

namespace DualSieve319
noncomputable section

structure Data where
  small : Finset ℤ
  large : Finset ℤ
  cutoff : ℕ
  limit : ℕ

def lo (b : ℕ) := ∏ p ∈ b.primesLE, p
def hi (b y : ℕ) := ∏ p ∈ y.primesLE.filter fun p => b < p, p

def mix {R : Type} [CommRing R] (D : Data) (x : R) : R :=
  (hi D.cutoff D.limit : R) * poly D.small x + (lo D.cutoff : R) * poly D.large x

def meval (D : Data) (x : ℕ) : ℕ := (mix D (x : ℤ)).natAbs

lemma meval_dvd (D : Data) (j x : ℕ) :
    j ∣ meval D x ↔ mix D (x : ZMod j) = 0 := by
  unfold meval
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [mix,poly]

def mcount (D : Data) (j : ℕ) :=
  Nat.card {x : ZMod j // mix D x = 0}

lemma mcount_mul (D : Data) (m n : ℕ) (h : m.Coprime n) :
    mcount D (m*n) = mcount D m * mcount D n := by
  unfold mcount
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e := ZMod.chineseRemainder h
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change mix D x = 0 ↔ mix D (e x).1 = 0 ∧ mix D (e x).2 = 0
  have hx := e.injective.eq_iff (a := mix D x) (b := 0)
  simpa only [mix,poly,map_mul,map_natCast,Prod.fst_natCast,Prod.snd_natCast,Prod.fst_mul,Prod.snd_mul,map_prod,map_add,map_intCast,map_zero,Prod.ext_iff,
    Prod.fst_prod,Prod.snd_prod,Prod.fst_add,Prod.snd_add,Prod.fst_intCast,
    Prod.snd_intCast,Prod.fst_zero,Prod.snd_zero] using hx.symm

lemma mcount_one (D : Data) : mcount D 1 = 1 := by
  let e : {x : ZMod 1 // mix D x = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  unfold mcount
  rw [Nat.card_congr e, Nat.card_zmod]

def mdens (D : Data) : ArithmeticFunction ℝ where
  toFun j := (mcount D j : ℝ) / (j : ℝ)
  map_zero' := by simp

lemma mdens_eq (D : Data) (j : ℕ) :
    mdens D j = (mcount D j : ℝ) / (j : ℝ) := rfl

lemma mdens_mult (D : Data) :
    (mdens D).IsMultiplicative := by
  constructor
  · simp only [mdens_eq, mcount_one, Nat.cast_one, div_one]
  · intro m n hmn
    simp only [mdens_eq, mcount_mul D m n hmn, Nat.cast_mul, mul_div_mul_comm]
lemma mix_discrepancy (D : Data) (n j : ℕ) [NeZero j] :
    |(((Ico 0 n).filter fun x => j ∣ meval D x).card : ℝ) -
      mdens D j * ((Ico 0 n).card : ℝ)| ≤ (j : ℝ) := by
  let F := fun x : ZMod j => mix D x = 0
  have e : ((Ico 0 n).filter fun x => j ∣ meval D x) =
      ((Ico 0 n).filter fun x : ℕ => F (x : ZMod j)) :=
    filter_congr fun x _ => meval_dvd _ _ _
  have c : mcount D j = (univ.filter F).card := by
    rw [mcount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have B : (univ.filter F).card ≤ j := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  rw [e, mdens_eq, c, Nat.card_Ico, Nat.sub_zero]
  refine le_trans ?_ (Nat.cast_le.mpr B)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy j F 0 n

def used (D : Data) (p : ℕ) := if p ≤ D.cutoff then D.small else D.large

lemma divides_prod {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ S, Nat.Prime q) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  have he := Nat.primeFactors_prod hs
  have hmem := @Nat.mem_primeFactors (∏ q ∈ S, q) p
  rw [he] at hmem
  have hn : (∏ q ∈ S, q) ≠ 0 := (prod_pos fun q h => (hs q h).pos).ne'
  exact ⟨fun h => hmem.mpr ⟨hp,h,hn⟩, fun h => (hmem.mp h).2.1⟩

lemma mix_roots (D : Data) {p : ℕ} (hp : p ∈ D.limit.primesLE) (x : ZMod p) :
    mix D x = 0 ↔ ∃ a ∈ used D p, x = -(a : ZMod p) := by
  have h := (Nat.mem_primesLE.mp hp).2
  let : Fact p.Prime := ⟨h⟩
  have hil : ((lo D.cutoff:ℕ) : ZMod p) = 0 ↔ p ≤ D.cutoff := by
    rw [ZMod.natCast_eq_zero_iff,lo,divides_prod h (fun _ hm => Nat.prime_of_mem_primesLE hm),
      Nat.mem_primesLE,and_iff_left h]
  have hih : ((hi D.cutoff D.limit:ℕ) : ZMod p) = 0 ↔ D.cutoff < p := by
    rw [ZMod.natCast_eq_zero_iff,hi,divides_prod h
      (fun _ hm => Nat.prime_of_mem_primesLE (mem_filter.mp hm).1),mem_filter,and_iff_right hp]
  rw [← roots_local _ h]
  by_cases he : p ≤ D.cutoff
  · simp only [mix,hil.mpr he,zero_mul,add_zero,used,ite_eq_left he,
      mul_eq_zero,hih,not_lt.mpr he,false_or]
  · simp only [mix,hih.mpr (not_le.mp he),zero_mul,zero_add,used,ite_false,
      mul_eq_zero,hil,he,false_or]

lemma mix_density (D : Data) {p : ℕ} (hp : p ∈ D.limit.primesLE)
    (hd : ¬ p ∣ discr D.small) (hsub : D.large ⊆ D.small) :
    mdens D p = rho (used D p).card p := by
  let : Fact p.Prime := ⟨(Nat.mem_primesLE.mp hp).2⟩
  rw [mdens_eq,mcount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have e : (univ.filter fun x : ZMod p => mix D x = 0) =
      (used D p).image fun a : ℤ => -(a : ZMod p) := by
    ext x
    simp [mix_roots D hp,eq_comm]
  have sub : used D p ⊆ D.small := by unfold used; split <;> simp [hsub]
  rw [e,card_image_of_injOn ((negShiftInj hd).mono sub)]
  rfl

def mass2 (dims : ℕ → ℕ) (y r d : ℕ) :=
  ∏ p ∈ good y r d, (1 + rho (dims p) p / (1 - rho (dims p) p))

open SelbergOptimal in
private lemma weightedNormalizer (dims : ℕ → ℕ) (S : BoundingSieve) (y r d z : ℕ)
    (hp : S.prodPrimes = ∏ p ∈ good y r d, p)
    (hn : ∀ p ∈ good y r d, S.nu p = rho (dims p) p) :
    normalizer S z = ∑ t ∈ (good y r d).powerset,
      if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, rho (dims p) p / (1-rho (dims p) p) else 0 := by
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
  have id : S.selbergTerms (idx t) = ∏ p ∈ t, rho (dims p) p / (1-rho (dims p) p) := by
    rw [BoundingSieve.selbergTerms_apply,fac t mt]
    unfold idx
    rw [S.nu_mult.map_prod_of_prime t primes,← prod_mul_distrib]
    apply prod_congr rfl
    intro p u
    rw [hn p (mem_powerset.mp mt u),div_eq_mul_inv]
  rw [id]

private lemma wt_pos (dims : ℕ → ℕ) (y r d p : ℕ) (hdim : ∀ p, 0 < dims p ∧ dims p ≤ r) (m : p ∈ good y r d) :
    0 < rho (dims p) p ∧ rho (dims p) p < 1 := by
  have q : (dims p:ℝ) < p := by exact_mod_cast lt_of_le_of_lt (hdim p).2 (mem_filter.mp m).2.1
  have rp : 0 < (dims p:ℝ) := by exact_mod_cast (hdim p).1
  exact ⟨div_pos rp (rp.trans q),(div_lt_one (rp.trans q)).mpr q⟩

private lemma wt_mass (dims : ℕ → ℕ) (y r d : ℕ) (hdim : ∀ p, 0 < dims p ∧ dims p ≤ r) : 0 < mass2 dims y r d := by
  apply prod_pos
  intro p m
  obtain ⟨a,b⟩ := wt_pos dims y r d p hdim m
  exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))

open SelbergOptimal in
private lemma retainHalf (dims : ℕ → ℕ) (S : BoundingSieve) (y r d : ℕ) (hy : 2 ≤ y) (hdim : ∀ p, 0 < dims p ∧ dims p ≤ r)
    (hp : S.prodPrimes = ∏ p ∈ good y r d, p)
    (hn : ∀ p ∈ good y r d, S.nu p = rho (dims p) p) :
    mass2 dims y r d ≤ 2 * normalizer S (y^(4*r)) := by
  have hr : 0 < r := lt_of_lt_of_le (hdim 0).1 (hdim 0).2
  let T := (good y r d).powerset
  let W := fun p => rho (dims p) p / (1-rho (dims p) p)
  let V := fun t : Finset ℕ => ∏ p ∈ t, W p
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have ppos (p : ℕ) (m : p ∈ good y r d) : 0 < W p := by
    obtain ⟨a,b⟩ := wt_pos dims y r d p hdim m
    exact div_pos a (sub_pos.mpr b)
  have nonneg (t : Finset ℕ) (m : t ∈ T) : 0 ≤ V t :=
    prod_nonneg fun p u => (ppos p (mem_powerset.mp m u)).le
  have prime (t : Finset ℕ) (m : t ∈ T) (p : ℕ) (u : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp (mem_powerset.mp m u)).1
  have total : (∑ t ∈ T, V t) = mass2 dims y r d := (prod_one_add _).symm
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
      _ ≤ ∑ p ∈ good y r d, (r:ℝ)*(Real.log p / p) := by
        apply sum_le_sum
        intro p m
        have a := (wt_pos dims y r d p hdim m).2
        have b := ppos p m
        have ratio : W p / (1+W p) = rho (dims p) p := by
          unfold W at b ⊢
          field_simp
          ring
        rw [ratio,rho, div_mul_eq_mul_div, ← mul_div_assoc]
        have one : (1:ℝ) ≤ p := by exact_mod_cast (goodPrime m).one_le
        have hl := Real.log_nonneg one
        gcongr
        exact (hdim p).2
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
  have upper : (∑ t ∈ T, V t * Real.log (idx t)) ≤ mass2 dims y r d * (2*r*Real.log y) := by
    calc
      _ = ∑ t ∈ (good y r d).powerset, (∏ p ∈ t, W p) * (∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t m => by rw [logIdx t m])
      _ = _ := moment
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (wt_mass dims _ _ _ hdim).le
  have tail : (∑ t ∈ T, if y^(4*r) < idx t then V t else 0) =
      mass2 dims y r d - normalizer S (y^(4*r)) := by
    rw [← total,weightedNormalizer dims S y r d (y^(4*r)) hp hn,← sum_sub_distrib]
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
lemma sieveBound2 (dims : ℕ → ℕ) (S : BoundingSieve) (y r d : ℕ) (hy : 2 ≤ y) (hdim : ∀ p, 0 < dims p ∧ dims p ≤ r)
    (hp : S.prodPrimes = ∏ p ∈ good y r d, p)
    (hn : ∀ p ∈ good y r d, S.nu p = rho (dims p) p)
    (hm : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ))
    (ht : 0 ≤ S.totalMass) :
    S.siftedSum ≤ 2 * S.totalMass / mass2 dims y r d + (y:ℝ)^(16*r) := by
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
  · rw [div_le_div_iff₀ (normalizer_pos S hz) (wt_mass dims _ _ _ hdim)]
    calc
      _ ≤ S.totalMass * (2 * normalizer S z) :=
        mul_le_mul_of_nonneg_left (retainHalf dims S y r d hy hdim hp hn) ht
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


def dims (D : Data) (p : ℕ) := (used D p).card

lemma dim_bounds {D : Data} (hsub : D.large ⊆ D.small) (hr : 0 < D.large.card)
    (p : ℕ) : 0 < dims D p ∧ dims D p ≤ D.small.card := by
  have he := card_le_card hsub
  unfold dims used
  split <;> omega

lemma counted2 (D : Data) (n : ℕ) (hr : 0 < D.large.card) (hsub : D.large ⊆ D.small)
    (hy : 2 ≤ D.limit) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x < n ∧ avoids D.small D.cutoff x ∧ avoids D.large D.limit x) :
    (T.card:ℝ) ≤ 2 * n / mass2 (dims D) D.limit D.small.card (discr D.small)
      + (D.limit:ℝ)^(16*D.small.card) := by
  let d := discr D.small
  let P := ∏ p ∈ good D.limit D.small.card d, p
  have hP : Squarefree P := goodSquarefree _ _ _
  have loc (p) (hp : p ∈ good D.limit D.small.card d) : mdens D p = rho (dims D p) p :=
    mix_density D (mem_filter.mp hp).1 (mem_filter.mp hp).2.2 hsub
  have hpos (p) (h : p.Prime) (hp : p ∣ P) : 0 < mdens D p := by
    rw [loc p (goodMem h hp),rho]
    exact div_pos (by exact_mod_cast (dim_bounds hsub hr p).1) (by exact_mod_cast h.pos)
  have hlt (p) (h : p.Prime) (hp : p ∣ P) : mdens D p < 1 := by
    have hm := goodMem h hp
    rw [loc p hm,rho,div_lt_one (by exact_mod_cast h.pos : (0:ℝ) < p)]
    exact_mod_cast lt_of_le_of_lt (dim_bounds hsub hr p).2 (mem_filter.mp hm).2.1
  let S := PrimePairSieve.imageSieve (Ico 0 n) (meval D) P hP (mdens D) (mdens_mult D) hpos hlt
  have herr : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ) := by
    intro j hj
    let : NeZero j := ⟨ne_zero_of_dvd_ne_zero hP.ne_zero hj⟩
    unfold S
    rw [PrimePairSieve.imageSieve_rem]
    exact mix_discrepancy _ _ _
  have he : S.totalMass = n := by
    change (((Ico 0 n).card : ℝ)) = n
    rw [Nat.card_Ico,Nat.sub_zero]
  have hb := sieveBound2 (dims D) S D.limit D.small.card d hy (dim_bounds hsub hr) rfl loc herr
    (he.symm ▸ Nat.cast_nonneg n)
  rw [he] at hb
  refine le_trans ?_ hb
  unfold S
  rw [PrimePairSieve.imageSieve_siftedSum, Nat.cast_le]
  refine card_le_card (fun x hx => mem_filter.mpr ?_)
  obtain ⟨hxn,hs,hl⟩ := hT x hx
  refine ⟨mem_Ico.mpr ⟨Nat.zero_le _,hxn⟩,?_⟩
  apply Nat.Coprime.prod_left
  intro p hp
  have pm := (mem_filter.mp hp).1
  rw [(goodPrime hp).coprime_iff_not_dvd,meval_dvd,mix_roots D pm]
  rintro ⟨a,ha,e⟩
  have hno : ¬ (p:ℤ) ∣ (x:ℤ)+a := by
    unfold used at ha
    split at ha
    · rename_i hv
      exact hs a ha p (Nat.mem_primesLE.mpr ⟨hv,goodPrime hp⟩)
    · exact hl a ha p pm
  apply hno
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast]
  exact eq_neg_iff_add_eq_zero.mp e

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

lemma harmonicControl {r y d : ℕ} (hy : 2 ≤ y) (hd : 0 < d)
    {L : ℝ} (hc : cost (r.factorial*d) ≤ L) :
    (harmonic y r d)⁻¹ ≤ L / Real.log ((y:ℝ)+1) := by
  have h1 := harmonic_pos y r d
  have h2 : 0 < Real.log ((y:ℝ)+1) := Real.log_pos
    (by have : (2:ℝ) ≤ y := by exact_mod_cast hy
        linarith)
  rw [← one_div,div_le_div_iff₀ h1 h2,one_mul,mul_comm L]
  exact (harmonic_bound y r d hd).trans (mul_le_mul_of_nonneg_left hc h1.le)

lemma mass_lower (D : Data) (hsub : D.large ⊆ D.small) (hz : D.cutoff ≤ D.limit) (d : ℕ) :
    (harmonic D.limit D.small.card d)^D.large.card *
    (harmonic D.cutoff D.small.card d)^(D.small.card - D.large.card) ≤
    mass2 (dims D) D.limit D.small.card d := by
  have hgood : good D.cutoff D.small.card d =
      (good D.limit D.small.card d).filter fun p => p ≤ D.cutoff := by
    ext p
    simp only [good,mem_filter,Nat.mem_primesLE]
    grind
  have he := card_le_card hsub
  unfold harmonic mass2
  rw [hgood,←prod_pow,←prod_pow,prod_filter,←prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h := boost_pos p (goodPrime hp)
    split <;> positivity
  · intro p hp
    have hlt := (mem_filter.mp hp).2.1
    have hpr := goodPrime hp
    unfold dims used
    split
    · rename_i hh
      rw [←pow_add,Nat.add_sub_of_le he]
      exact factor_bound _ p hpr hlt
    · rw [mul_one]
      exact factor_bound _ p hpr (lt_of_le_of_lt he hlt)

lemma two_control (D : Data) (hsub : D.large ⊆ D.small) (hz : D.cutoff ≤ D.limit)
    (hz' : 2 ≤ D.cutoff) (d : ℕ) (hd : 0 < d)
    {L : ℝ} (hc : cost (D.small.card.factorial*d) ≤ L) :
    (mass2 (dims D) D.limit D.small.card d)⁻¹ ≤
      (L / Real.log ((D.limit:ℝ)+1))^D.large.card *
      (L / Real.log ((D.cutoff:ℝ)+1))^(D.small.card - D.large.card) := by
  have h := mass_lower D hsub hz d
  have h1 := harmonic_pos D.limit D.small.card d
  have h2 := harmonic_pos D.cutoff D.small.card d
  apply le_trans (inv_anti₀ (mul_pos (pow_pos h1 _) (pow_pos h2 _)) h)
  rw [mul_inv,← inv_pow,← inv_pow]
  have hu := harmonicControl (hz'.trans hz) hd hc
  have hv := harmonicControl hz' hd hc
  have hu' := le_trans (inv_nonneg.mpr h1.le) hu
  exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr h1.le) hu _)
    (pow_le_pow_left₀ (inv_nonneg.mpr h2.le) hv _) (by positivity) (pow_nonneg hu' _)

lemma log_negligible (r s C : ℝ) (hs : 0 < s) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^r ≤ C*x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hs).bound hC,eventually_ge_atTop (1:ℝ)]
    with x hx hx'
  have hlog := Real.log_nonneg hx'
  have hp : 0 < x := by linarith
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hlog r),
    abs_of_nonneg (Real.rpow_nonneg hp.le s)] using hx

lemma main_negligible (r : ℕ) (ε C : ℝ) (he : 0 < ε) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, 8*(C*Real.log L)^r ≤ L^ε := by
  filter_upwards [log_negligible r ε (1/(8*C^r)) he (by positivity)] with L h
  rw [Real.rpow_natCast] at h
  rw [mul_pow,←mul_assoc,mul_comm (8*C^r)]
  exact (le_div_iff₀ (by positivity : 0 < 8*C^r)).mp (by simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using h)

lemma main_arith {k l : ℕ} {n L K C ε py pz : ℝ}
    (hn : 0 < n) (hL : 1 < L) (hK : 1 ≤ K) (hc : 0 < C)
    (hy : L/K ≤ py) (hz : Real.sqrt L ≤ pz)
    (hsmall : 8*(K*C*Real.log L)^(k+l) ≤ L^ε) :
    4*n * ((C*Real.log L/py)^k * (C*Real.log L/pz)^l) *
      L^((k:ℝ)+(l:ℝ)/2-ε) ≤ n/2 := by
  have hLp : 0 < L := by linarith
  have hKp : 0 < K := by linarith
  have hll := Real.log_pos hL
  have hu : C*Real.log L/py ≤ K*C*Real.log L/L := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hy).trans_eq ?_
    field_simp
  have hv : C*Real.log L/pz ≤ K*C*Real.log L/Real.sqrt L := by
    rw [mul_assoc K C]
    exact div_le_div₀ (by positivity) (le_mul_of_one_le_left (by positivity) hK)
      (by positivity) hz
  have hu0 : 0 < py := lt_of_lt_of_le (by positivity) hy
  have hv0 : 0 < pz := lt_of_lt_of_le (by positivity) hz
  calc
    _ ≤ 4*n * ((K*C*Real.log L/L)^k * (K*C*Real.log L/Real.sqrt L)^l) *
        L^((k:ℝ)+(l:ℝ)/2-ε) := by gcongr
    _ = (4*n * (K*C*Real.log L)^(k+l)) / L^ε := by
      rw [Real.rpow_sub hLp, Real.rpow_add hLp, Real.rpow_natCast,
        show (l:ℝ)/2 = (1/2:ℝ)*l by ring, Real.rpow_mul_natCast hLp.le,
        ← Real.sqrt_eq_rpow, pow_add, div_pow, div_pow]
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < L^ε)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsmall hn.le]

lemma error_arith {r : ℕ} (hr : 0 < r) {n y μ : ℝ} (hn : 0 < n)
    (hy : 0 ≤ y) (hY : y ≤ Real.exp (Real.log n / (32*r)))
    (hS : (Real.log n)^μ ≤ (1/2:ℝ) * n^(1/2:ℝ)) :
    y^(16*r) * (Real.log n)^μ ≤ n/2 := by
  have h : y^(16*r) ≤ n^(1/2:ℝ) := by
    apply le_trans (pow_le_pow_left₀ hy hY _)
    rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hn]
    apply le_of_eq
    congr 1
    push_cast
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left hS (pow_nonneg hy (16*r))).trans ?_
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 1/2 * n^(1/2:ℝ))).trans_eq ?_
  rw [← Real.sqrt_eq_rpow, ← mul_assoc, mul_comm _ (1/(2:ℝ)), mul_assoc,
    Real.mul_self_sqrt hn.le]
  ring

def fast (r n : ℕ) := ⌊Real.exp (Real.log n / (32*r))⌋₊
def slow (n : ℕ) := ⌊Real.exp (Real.sqrt (Real.log n))⌋₊

lemma log_floor (x : ℝ) : x ≤ Real.log ((⌊Real.exp x⌋₊:ℝ)+1) := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos x) (Nat.lt_floor_add_one _).le

lemma cuts_info {n r : ℕ} (hr : 0 < r) (hn : 1024 ≤ n)
    (hg : 32*(r:ℝ) ≤ Real.sqrt (Real.log n)) :
    2 ≤ slow n ∧ slow n ≤ fast r n ∧ 4 * fast r n < n := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hK : (2:ℝ) ≤ 32*r := by linarith
  have hn' : (1024:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_pos (show (1:ℝ) < n by linarith)
  refine ⟨Nat.le_floor ?_,Nat.floor_mono (Real.exp_le_exp.mpr ?_), ?_⟩
  · have := Real.add_one_le_exp (Real.sqrt (Real.log n))
    push_cast
    linarith
  · rw [le_div_iff₀ (by positivity : 0 < 32*(r:ℝ))]
    exact (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hl.le)
  · have hb : (fast r n:ℝ) ≤ Real.exp (Real.log n/2) := by
      exact (Nat.floor_le (Real.exp_pos _).le).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hl.le (by norm_num) hK))
    have he : Real.exp (Real.log n/2)^2 = (n:ℝ) := by
      rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(Real.log n/2) = Real.log n by push_cast; ring,
        Real.exp_log (by linarith)]
    have hu := sq_nonneg (Real.exp (Real.log n/2)-8)
    have hv : 4 * (fast r n:ℝ) < (n:ℝ) := by nlinarith only [hu,he,hb,hn']
    exact_mod_cast hv

def strong (n : ℕ) (x : ℤ) := x.natAbs.Prime ∧ n ≤ 4*x.natAbs
def weak (n : ℕ) (x : ℤ) := Real.sqrt (Real.log n) < Real.log x.natAbs.minFac

lemma strong_excl {n y p : ℕ} {x : ℤ} (hx : strong n x) (hy : 4*y < n)
    (hp : p ∈ y.primesLE) : ¬ (p:ℤ) ∣ x := by
  obtain ⟨ha,hb⟩ := hx
  obtain ⟨hc,hd⟩ := Nat.mem_primesLE.mp hp
  intro h
  have eq := (Nat.prime_dvd_prime_iff_eq hd ha).mp (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h))
  omega

lemma weak_excl {n p : ℕ} {x : ℤ} (hx : weak n x)
    (hp : p ∈ (slow n).primesLE) : ¬ (p:ℤ) ∣ x := by
  obtain ⟨hc,hd⟩ := Nat.mem_primesLE.mp hp
  intro h
  have hm := Nat.minFac_le_of_dvd hd.two_le (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h))
  have h1 : (x.natAbs.minFac:ℝ) ≤ Real.exp (Real.sqrt (Real.log n)) :=
    le_trans (by exact_mod_cast hm.trans hc : (x.natAbs.minFac:ℝ) ≤ (slow n:ℝ))
      (Nat.floor_le (Real.exp_pos _).le)
  have hl := Real.log_le_log (show (0:ℝ) < x.natAbs.minFac by
    exact_mod_cast Nat.minFac_pos x.natAbs) h1
  rw [Real.log_exp] at hl
  exact hx.not_ge hl

lemma uniform (k l : ℕ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℤ, B ⊆ A → A.card = k+l → B.card = k →
      (∀ a ∈ A, |a| ≤ 2*(n:ℤ)) → ∀ T : Finset ℕ,
      (∀ x ∈ T, x ≤ n ∧ (∀ a ∈ A, strong n ((x:ℤ)+a) ∨ weak n ((x:ℤ)+a)) ∧
        (∀ a ∈ B, strong n ((x:ℤ)+a))) →
      (T.card:ℝ)*(Real.log n)^((k:ℝ)+(l:ℝ)/2-ε) ≤ n := by
  obtain ⟨C,hC,N,hN⟩ := costBound
  let r := k+l
  have hr : 0 < r := by unfold r; omega
  let K := 32*(r:ℝ)
  have hK : 1 ≤ K := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    unfold K
    linarith
  have hKp : 0 < K := by linarith
  have hKr : (r:ℝ) ≤ K := by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he1 := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (log_negligible ((k:ℝ)+(l:ℝ)/2-ε) (1/2) (1/2) (by norm_num) (by norm_num))
  have he2 := lim.eventually (main_negligible r ε (K*C) he (by positivity))
  have he3 := (Real.tendsto_sqrt_atTop.comp lim).eventually_ge_atTop K
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1024,lim.eventually_ge_atTop 6,
    he1,he2,he3] with n hn hn' hg hs hs' hroot
  intro A B hba ha hb hab T hT
  change K ≤ Real.sqrt (Real.log n) at hroot
  change 6 ≤ Real.log n at hg
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 1 < Real.log n := by linarith
  obtain ⟨hz,hzy,hy⟩ := cuts_info hr hn' hroot
  let D : Data := ⟨A,B,slow n,fast r n⟩
  have heT : ∀ x ∈ T, x < n+1 ∧ avoids A (slow n) x ∧ avoids B (fast r n) x := by
    intro x hx
    obtain ⟨hh,hw,hp⟩ := hT x hx
    refine ⟨Nat.lt_succ_of_le hh, ?_,fun a h p hm => strong_excl (hp a h) hy hm⟩
    intro a h p hm
    rcases hw a h with hf | hf
    · exact strong_excl hf hy (Nat.primesLE_mono hzy hm)
    · exact weak_excl hf hm
  have hb' : 0 < B.card := hb.symm ▸ hk
  have hc := counted2 D (n+1) hb' hba (hz.trans hzy) T heT
  have hd := discr_pos A
  have hac : (A.card:ℝ) ≤ Real.sqrt (Real.log n) := by rw [ha]; exact hKr.trans hroot
  have hcost := hN n hn _ (Nat.mul_pos (Nat.factorial_pos A.card) hd)
    (disc_bound n hn' hg A hac hab)
  have hu := two_control D hba hzy hz _ hd hcost
  rw [div_eq_mul_inv] at hc
  have hfac : (2:ℝ) * ((n+1:ℕ):ℝ) ≤ 4 * n := by
    exact_mod_cast (show 2*(n+1) ≤ 4*n by omega)
  have hmass := (wt_mass (dims D) D.limit _ (discr A) (dim_bounds (D:=D) hba hb')).le
  have hbound := hc.trans (add_le_add (mul_le_mul hfac hu (inv_nonneg.mpr hmass) (by positivity)) le_rfl)
  dsimp only [D] at hbound
  rw [hb,ha,Nat.add_sub_cancel_left] at hbound
  have hfin := mul_le_mul_of_nonneg_right hbound
    (Real.rpow_nonneg (by linarith : 0 ≤ Real.log n) ((k:ℝ)+(l:ℝ)/2-ε))
  rw [add_mul] at hfin
  have hm := main_arith (k:=k) (l:=l) (ε:=ε) hn0 hl hK hC
    (log_floor (Real.log n/K)) (log_floor (Real.sqrt (Real.log n))) hs'
  have her := error_arith hr hn0 (Nat.cast_nonneg (fast r n)) (Nat.floor_le (Real.exp_pos _).le) hs
  exact hfin.trans ((add_le_add hm her).trans_eq (by ring))

def strip (X : Finset ℤ) (s : ℤ) := X ∪ X.image (fun a => a+s)

def grid (n : ℕ) (s : ℤ) (X Y : Finset ℤ) :=
  X ∪ (strip X s ∪ Y).image (fun a => a-(n:ℤ))

def translates (X : Finset ℤ) (V : Finset ℕ) (x : ℕ) :=
  ∀ a ∈ X, ∃ p ∈ V, (x:ℤ)+a = (p:ℤ)

lemma rep_strip {s : ℤ} {x : ℕ} {X : Finset ℤ} {P Q : Finset ℕ}
    (hx : translates X P x)
    (hs : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) :
    translates (strip X s) (P ∪ Q) x := by
  intro a ha
  rcases mem_union.mp ha with h|h
  · obtain ⟨p,hp,he⟩ := hx _ h
    exact ⟨p,mem_union_left _ hp,he⟩
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨p,hp,he⟩ := hx b hb
    obtain ⟨q,hq,hq'⟩ := (hs ((p : ℤ)+s)).mp ⟨p,hp,rfl⟩
    exact ⟨q,mem_union_right _ hq,by omega⟩

lemma grid_size {n x : ℕ} {s : ℤ} {X Y : Finset ℤ} {P Q E : Finset ℕ}
    (hx : translates X P x) (hy : translates Y E x)
    (hs : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hpq : Disjoint P Q) (he : Disjoint E (P ∪ Q))
    (hb : ∀ p ∈ P ∪ Q, 2*p < n) (he' : ∀ p ∈ E, 2*p < n) :
    (grid n s X Y).card = 3*X.card + Y.card := by
  have hu := rep_strip hx hs
  have hd₁ : Disjoint X (X.image (fun a => a+s)) := by
    apply disjoint_left.mpr
    intro a ha h
    obtain ⟨p,hp,hp'⟩ := hx a ha
    obtain ⟨b,hb,hb'⟩ := mem_image.mp h
    obtain ⟨q,hq,hq'⟩ := hx b hb
    obtain ⟨u,hu,hu'⟩ := (hs (p:ℤ)).mp ⟨q,hq,by omega⟩
    exact (disjoint_left.mp hpq hp) (by rwa [show p = u by omega])
  have hd₂ : Disjoint (strip X s) Y := by
    apply disjoint_left.mpr
    intro a ha h
    obtain ⟨p,hp,hp'⟩ := hu a ha
    obtain ⟨q,hq,hq'⟩ := hy a h
    exact (disjoint_left.mp he hq) (by rwa [show q = p by omega])
  have hd₃ : Disjoint X ((strip X s ∪ Y).image (fun a => a-(n:ℤ))) := by
    apply disjoint_left.mpr
    intro a ha h
    obtain ⟨p,hp,hp'⟩ := hx a ha
    obtain ⟨b,hb',hba⟩ := mem_image.mp h
    rcases mem_union.mp hb' with hw|hw
    · obtain ⟨q,hq,hq'⟩ := hu b hw
      have := hb q hq
      omega
    · obtain ⟨q,hq,hq'⟩ := hy b hw
      have := he' q hq
      omega
  rw [grid,card_union_of_disjoint hd₃,card_image_of_injective _ (fun a b h => sub_left_inj.mp h),
    card_union_of_disjoint hd₂,strip,card_union_of_disjoint hd₁,
    card_image_of_injective _ (fun a b h => add_right_cancel h)]
  omega

lemma grid_size_bound {n x : ℕ} {s : ℤ} {X Y : Finset ℤ} {P Q E : Finset ℕ}
    (hxn : x ≤ n) (hx : translates X P x) (hy : translates Y E x)
    (hs : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hb : ∀ p ∈ P ∪ Q, 2*p < n) (he : ∀ p ∈ E, 2*p < n) :
    ∀ a ∈ grid n s X Y, |a| ≤ 2*(n:ℤ) := by
  intro a ha
  rw [abs_le]
  rcases mem_union.mp ha with h|h
  · obtain ⟨p,hp,hp'⟩ := hx a h
    have := hb p (mem_union_left _ hp)
    omega
  obtain ⟨b,hb',hba⟩ := mem_image.mp h
  rcases mem_union.mp hb' with hw|hw
  · obtain ⟨q,hq,hq'⟩ := rep_strip hx hs b hw
    have := hb q hq
    omega
  · obtain ⟨q,hq,hq'⟩ := hy b hw
    have := he q hq
    omega

lemma back {x n p : ℕ} {a : ℤ} (h : (x:ℤ)+a = (p:ℤ)) (hp : 2*p < n) :
    ((x:ℤ)+(a-n)).natAbs = n-p := by omega

end

end DualSieve319

open DualSieve319 Finset

theorem Conjectures.TriangleLogSaving.Gc07 : (open scoped Classical in
∀ m u v : ℕ, 0 < m → v ≤ u → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
∀ X Y J : Finset ℤ, X.card = m → Y.card = u → J.card = v → J ⊆ Y →
let hit := fun x : ℕ =>
 (∀ a ∈ X, ∃ p ∈ P, (x:ℤ)+a = (p:ℤ)) ∧
 (∀ a ∈ Y, ∃ p ∈ E, (x:ℤ)+a = (p:ℤ)) ∧
 (∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ))
let S := @Finset.filter ℕ hit (fun _ => Classical.propDecidable _) (Finset.Icc 0 n)
(S.card:ℝ)*L^((3:ℝ)*m+((u:ℝ)+v)/2-ε) ≤ n) := by
  intro m u v hm hv ε he
  obtain ⟨n₀,hn₀⟩ := Filter.eventually_atTop.mp
    (uniform (3*m+v) (u-v) (by omega) ε he)
  refine ⟨n₀,?_⟩
  intro n hn _hn _he L I A B U P Q _hp hpa hpq hq s _hs hs E X Y J hx hy hj hjy hit S
  by_cases hS : S.Nonempty
  · have mem (x : ℕ) (hx : x ∈ S) :
        x ≤ n ∧ translates X P x ∧ translates Y E x ∧ translates J B x := by
      simp only [S,mem_filter,mem_Icc] at hx
      exact ⟨hx.1.2,hx.2⟩
    have dpq : Disjoint P Q := by
      exact hq.symm.mono_left hpa
    have de : Disjoint E (P ∪ Q) := by
      refine disjoint_left.mpr ?_
      intro x hxx h
      apply (Finset.mem_sdiff.mp hxx).2
      rcases mem_union.mp h with hp|hp
      · exact mem_union_left _ (mem_union_right _ hp)
      · exact mem_union_right _ hp
    have bp (p : ℕ) (hp : p ∈ B) : 2*p < n := (mem_filter.mp (mem_filter.mp hp).1).2.2
    have b (p : ℕ) (hp : p ∈ P ∪ Q) : 2*p < n := bp p (hpq hp)
    have e (p : ℕ) (hp : p ∈ E) : 2*p < n :=
      (mem_filter.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2.2
    obtain ⟨t,ht⟩ := hS
    obtain ⟨htn,htx,hty,_⟩ := mem t ht
    have gsub : grid n s X J ⊆ grid n s X Y :=
      union_subset_union (fun _ h => h) (image_mono _ (union_subset_union (fun _ h => h) hjy))
    have gy : (grid n s X Y).card = 3*m+v+(u-v) := by
      rw [grid_size htx hty hs dpq de b e,hx,hy]
      omega
    have gj : (grid n s X J).card = 3*m+v := by
      have tj : translates J E t := fun a h => hty a (hjy h)
      rw [grid_size htx tj hs dpq de b e,hx,hj]
    have gu := hn₀ n hn _ _ gsub gy gj (grid_size_bound htn htx hty hs b e) S
    have mu : (3:ℝ)*m+((u:ℝ)+v)/2-ε =
        ((3*m+v:ℕ):ℝ)+((u-v:ℕ):ℝ)/2-ε := by
      rw [Nat.cast_sub hv]
      push_cast
      ring
    rw [mu]
    apply gu
    intro x hxS
    obtain ⟨hxn,hxt,hyt,hjt⟩ := mem x hxS
    have hp1 (a : ℤ) (ha : a ∈ X) : strong n ((x:ℤ)+a) := by
      obtain ⟨p,hp,he⟩ := hxt _ ha
      obtain ⟨hi,hpr⟩ := mem_filter.mp (hpa hp)
      unfold strong
      rw [he,Int.natAbs_natCast]
      exact ⟨hpr,(mem_filter.mp hi).2.1⟩
    have hp2 (a : ℤ) (ha : ∃ p ∈ B, (x:ℤ)+a = (p:ℤ)) :
        strong n ((x:ℤ)+(a-n)) := by
      obtain ⟨p,hp,he⟩ := ha
      have hi := bp _ hp
      unfold strong
      rw [back he hi]
      exact ⟨(mem_filter.mp hp).2,by omega⟩
    have hp3 (a : ℤ) (ha : a ∈ strip X s) : strong n ((x:ℤ)+(a-n)) := by
      obtain ⟨p,hp,he⟩ := rep_strip hxt hs a ha
      exact hp2 a ⟨p,hpq hp,he⟩
    refine ⟨hxn,?_,?_⟩
    · intro a ha
      rcases mem_union.mp ha with h|h
      · exact Or.inl (hp1 _ h)
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      rcases mem_union.mp hd with h|h
      · exact Or.inl (hp3 d h)
      obtain ⟨p,hp,he⟩ := hyt d h
      right
      unfold weak
      rw [back he (e p hp)]
      exact (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    · intro a ha
      rcases mem_union.mp ha with h|h
      · exact hp1 _ h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      rcases mem_union.mp hd with h|h
      · exact hp3 d h
      exact hp2 d (hjt d h)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,card_empty,Nat.cast_zero,zero_mul]
    exact Nat.cast_nonneg _

import Mathlib

/-!
  Refined signed logarithmic divisor weight.  This file certifies all
  normalized prime-multiplicity shapes with total multiplicity at most four,
  and identifies the genuine arithmetic divisor weight with the finite
  difference on distinct prime factors for every b > 1.  Finite-set expansions
  through four distinct factors are included.  The namespace
  MobiusRefinedWeightMajorant proves a unified finite positive-multiplicity
  majorant and its genuine natural-number divisor-weight specialization.
  This file contains no estimate on N - s*b being prime.
-/
namespace MobiusSignedLogWeightRefined
noncomputable section

def lambda1 : ℝ := -1633 / 192
def lambda2 : ℝ := 4805 / 192
def lambda3 : ℝ := -733 / 24
def lambda4 : ℝ := 625 / 48

def h (x : ℝ) : ℝ :=
  lambda1*x + lambda2*x^2 + lambda3*x^3 + lambda4*x^4
def one (a : ℝ) : ℝ := h 1 - h (1-a)
def two (a b : ℝ) : ℝ :=
  h 1 - h (1-a) - h (1-b) + h (1-a-b)
def three (a b c : ℝ) : ℝ :=
  h 1 - h (1-a) - h (1-b) - h (1-c) +
    h (1-a-b) + h (1-a-c) + h (1-b-c) - h (1-a-b-c)
def four (a b c d : ℝ) : ℝ :=
  three a b c - (h (1-d) - h (1-a-d) - h (1-b-d) - h (1-c-d) +
    h (1-a-b-d) + h (1-a-c-d) + h (1-b-c-d) - h (1-a-b-c-d))
def semi (y : ℝ) : ℝ := 1 + (241/384)*y - (625/384)*y^2

theorem prime_exact : one 1 = -1 := by
  norm_num [one, h, lambda1, lambda2, lambda3, lambda4]

theorem semiprime_exact (a b : ℝ) (hab : a+b=1) :
    two a b = semi ((1-2*a)^2) := by
  have hb : b=1-a := by linarith
  rw [hb]
  unfold two h lambda1 lambda2 lambda3 lambda4 semi
  ring

theorem semiprime_lower (a b : ℝ) (ha : 1/5≤a) (hb : 1/5≤b)
    (hab : a+b=1) : 1 ≤ two a b := by
  rw [semiprime_exact a b hab]
  have hbound : (1-2*a)^2 ≤ 9/25 := by nlinarith
  have hy := sq_nonneg (1-2*a)
  have hlin : 0 ≤ (241/384:ℝ) - (625/384)*(1-2*a)^2 := by nlinarith
  have hprod := mul_nonneg hy hlin
  unfold semi
  nlinarith

theorem semiprime_slack (a b : ℝ) (hab : a+b=1) :
    two a b ≤ 1+58081/960000 := by
  rw [semiprime_exact a b hab]
  have hs := sq_nonneg ((1-2*a)^2 - 241/1250)
  unfold semi
  nlinarith

theorem three_exact (a b c : ℝ) (habc : a+b+c=1) :
    three a b c = -27*a*b*c := by
  have hc : c=1-a-b := by linarith
  rw [hc]
  unfold three h lambda1 lambda2 lambda3 lambda4
  ring

theorem triple_product_upper (a b c : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hs : a+b+c=1) : 27*a*b*c≤1 := by
  have hp : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have hpc := mul_le_mul_of_nonneg_right hp hc
  have hf : 0≤(c-(a+b)/2)^2*(c+4*(a+b)) := by positivity
  have hs3 : (a+b+c)^3=1 := by rw [hs]; norm_num
  nlinarith [hpc, hf, hs3]

theorem triple_product_lower (a b c : ℝ) (ha : 1/5≤a) (hb : 1/5≤b)
    (hc : 1/5≤c) (hs : a+b+c=1) : 3/125≤a*b*c := by
  have h1 : 0≤(a-1/5)*(b-1/5) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0≤(a-1/5)*(c-1/5) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0≤(b-1/5)*(c-1/5) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0≤(a-1/5)*(b-1/5)*(c-1/5) := by positivity
  nlinarith

theorem three_signed_bounds (a b c : ℝ) (ha : 1/5≤a) (hb : 1/5≤b)
    (hc : 1/5≤c) (hs : a+b+c=1) :
    -1 ≤ three a b c ∧ three a b c ≤ -81/125 := by
  rw [three_exact a b c hs]
  have hu := triple_product_upper a b c (by linarith) (by linarith) (by linarith) hs
  have hl := triple_product_lower a b c ha hb hc hs
  constructor <;> nlinarith

theorem four_exact (a b c d : ℝ) : four a b c d = (625/2)*a*b*c*d := by
  unfold four three h lambda1 lambda2 lambda3 lambda4
  ring

theorem quadruple_product_lower (a b c d : ℝ)
    (ha : 1/5≤a) (hb : 1/5≤b) (hc : 1/5≤c) (hd : 1/5≤d)
    (hs : a+b+c+d=1) : 2/625≤a*b*c*d := by
  let u := a-1/5
  let v := b-1/5
  let w := c-1/5
  let z := d-1/5
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have hw : 0≤w := by dsimp [w]; linarith
  have hz : 0≤z := by dsimp [z]; linarith
  have hsum : u+v+w+z=1/5 := by dsimp [u,v,w,z]; linarith
  have hex : a*b*c*d = 2/625 +
      (u*v+u*w+u*z+v*w+v*z+w*z)/25 +
      (u*v*w+u*v*z+u*w*z+v*w*z)/5 + u*v*w*z := by
    have ha' : a=1/5+u := by dsimp [u]; ring
    have hb' : b=1/5+v := by dsimp [v]; ring
    have hc' : c=1/5+w := by dsimp [w]; ring
    have hd' : d=1/5+z := by dsimp [z]; ring
    have hz' : z=1/5-u-v-w := by linarith
    rw [ha',hb',hc',hd',hz']
    ring
  have hrest : 0≤ (u*v+u*w+u*z+v*w+v*z+w*z)/25 +
      (u*v*w+u*v*z+u*w*z+v*w*z)/5 + u*v*w*z := by positivity
  rw [hex]
  linarith

theorem four_lower (a b c d : ℝ)
    (ha : 1/5≤a) (hb : 1/5≤b) (hc : 1/5≤c) (hd : 1/5≤d)
    (hs : a+b+c+d=1) : 1≤four a b c d := by
  rw [four_exact]
  have hl := quadruple_product_lower a b c d ha hb hc hd hs
  nlinarith

theorem prime_power_values :
    one (1/2)=0 ∧ one (1/3)=193/7776 ∧ one (1/4)=273/4096 := by
  norm_num [one,h,lambda1,lambda2,lambda3,lambda4]

theorem repeated_two_exact (a b : ℝ) (hs : 2*a+b=1) :
    two a b = a*(1-2*a)*(10000*a^2-6296*a+1009)/96 := by
  have hb : b=1-2*a := by linarith
  rw [hb]
  unfold two h lambda1 lambda2 lambda3 lambda4
  ring

theorem repeated_three_exact (a b : ℝ) (hs : 3*a+b=1) :
    two a b = a*(1-3*a)*(27500*a^2-10092*a+1009)/96 := by
  have hb : b=1-3*a := by linarith
  rw [hb]
  unfold two h lambda1 lambda2 lambda3 lambda4
  ring

theorem double_double_exact (a b : ℝ) (hs : 2*a+2*b=1) :
    two a b = a*(1-2*a)*(2500*a^2-1250*a+361)/192 := by
  have hb : b=1/2-a := by linarith
  rw [hb]
  unfold two h lambda1 lambda2 lambda3 lambda4
  ring

theorem repeated_two_nonneg (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hs : 2*a+b=1) : 0≤two a b := by
  rw [repeated_two_exact a b hs]
  have hp : 0≤10000*a^2-6296*a+1009 := by nlinarith [sq_nonneg (a-787/2500)]
  have hlin : 0≤1-2*a := by linarith
  positivity

theorem repeated_three_nonneg (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hs : 3*a+b=1) : 0≤two a b := by
  rw [repeated_three_exact a b hs]
  have hp : 0≤27500*a^2-10092*a+1009 := by nlinarith [sq_nonneg (a-2523/13750)]
  have hlin : 0≤1-3*a := by linarith
  positivity

theorem double_double_nonneg (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hs : 2*a+2*b=1) : 0≤two a b := by
  rw [double_double_exact a b hs]
  have hp : 0≤2500*a^2-1250*a+361 := by nlinarith [sq_nonneg (a-1/4)]
  have hlin : 0≤1-2*a := by linarith
  positivity

theorem repeated_three_factor_exact (a b c : ℝ) (hs : 2*a+b+c=1) :
    three a b c = (625*a-108)*a*b*c/4 := by
  have hc : c=1-2*a-b := by linarith
  rw [hc]
  unfold three h lambda1 lambda2 lambda3 lambda4
  ring

theorem repeated_three_factor_nonneg (a b c : ℝ) (ha : 1/5≤a)
    (hb : 0≤b) (hc : 0≤c) (hs : 2*a+b+c=1) : 0≤three a b c := by
  rw [repeated_three_factor_exact a b c hs]
  have hlin : 0≤625*a-108 := by linarith
  have ha0 : 0≤a := by linarith
  positivity

theorem h_nonpositive (x : ℝ) (hx : 0≤x) (hx1 : x≤1) : h x≤-x := by
  have hq : 0≤2500*x^2-3364*x+1441 := by nlinarith [sq_nonneg (x-841/1250)]
  have hprod : x*(x-1)*(2500*x^2-3364*x+1441)≤0 := by
    have hxprod : x*(x-1)≤0 := mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hxprod hq
  unfold h lambda1 lambda2 lambda3 lambda4
  nlinarith

end
end MobiusSignedLogWeightRefined

open scoped BigOperators
namespace MobiusRefinedLogWeightArithmetic
noncomputable section
open MobiusSignedLogWeightRefined

def fd {ι : Type*} (S : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ)^T.card * h (1 - ∑ i ∈ T, x i)

theorem fd_insert {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x : ι → ℝ) (a : ι) (ha : a ∉ S) :
    fd (insert a S) x = fd S x -
      ∑ T ∈ S.powerset, (-1 : ℝ)^T.card * h (1 - (∑ i ∈ T, x i + x a)) := by
  unfold fd
  rw [Finset.sum_powerset_insert ha]
  have hsum :
      (∑ T ∈ S.powerset, (-1 : ℝ)^(insert a T).card *
        h (1 - ∑ i ∈ insert a T, x i)) =
        -(∑ T ∈ S.powerset, (-1 : ℝ)^T.card *
        h (1 - (∑ i ∈ T, x i + x a))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have haT : a ∉ T := by
      intro hat
      exact ha ((Finset.mem_powerset.mp hT) hat)
    have hTsum :
        (∑ i ∈ insert a T, x i) = x a + ∑ i ∈ T, x i := by
      rw [Finset.sum_insert haT]
    have harg :
        1 - (x a + ∑ i ∈ T, x i) = 1 - (∑ i ∈ T, x i + x a) := by ring
    rw [Finset.card_insert_of_notMem haT, hTsum, harg]
    simp only [pow_succ]
    ring
  rw [hsum]
  ring

theorem fd_singleton {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (a : ι) :
    fd {a} x = one (x a) := by
  rw [show ({a} : Finset ι) = insert a ∅ by simp]
  rw [fd_insert ∅ x a (by simp)]
  simp [fd, one, Finset.powerset_empty]

theorem fd_pair {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (a b : ι) (hab : a≠b) :
    fd {a,b} x = two (x a) (x b) := by
  rw [show ({a,b} : Finset ι) = insert a {b} by simp]
  rw [fd_insert {b} x a (by simp [hab])]
  rw [fd_singleton x b]
  have hp : ({b} : Finset ι).powerset = {∅, {b}} := by
    rw [show ({b} : Finset ι) = insert b ∅ by simp, Finset.powerset_insert]
    simp [Finset.powerset_empty]
  have hsum (f : Finset ι → ℝ) :
      (∑ T ∈ ({b} : Finset ι).powerset, f T) = f ∅ + f {b} := by
    rw [hp]
    simp
  rw [hsum]
  simp [fd, one, two, h, lambda1, lambda2, lambda3, lambda4, add_comm, add_left_comm, add_assoc]
  ring_nf

theorem two_comm (a b : ℝ) : two a b=two b a := by
  unfold two
  congr 1 <;> ring

theorem three_rotate (a b c : ℝ) : three a b c=three b c a := by
  unfold three
  congr 1 <;> ring

theorem three_swap (a b c : ℝ) : three a b c=three b a c := by
  unfold three
  congr 1 <;> ring

end
end MobiusRefinedLogWeightArithmetic

open scoped BigOperators
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusRefinedWeightBridgeAudit
noncomputable section
open MobiusSignedLogWeightRefined
open MobiusRefinedLogWeightArithmetic

/-- Möbius divisor sums only see squarefree divisors, and those are subsets of
    the distinct prime factors of the ambient integer. -/
theorem mobius_divisor_sum_eq_powerset_product (b : ℕ) (hb : b ≠ 0)
    (F : ℕ → ℝ) :
    (∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) * F d) =
      ∑ U ∈ (b.primeFactors.powerset : Finset (Finset ℕ)),
        (-1 : ℝ) ^ U.card * F (∏ q ∈ U, q) := by
  classical
  let P : ℕ := ∏ q ∈ b.primeFactors, q
  have hP : Squarefree P := by
    dsimp [P]
    exact Nat.squarefree_prod_primeFactors b
  have hPdvd : P ∣ b := by
    dsimp [P]
    exact Nat.prod_primeFactors_dvd b
  have hPfac : P.primeFactors = b.primeFactors := by
    dsimp [P]
    exact Nat.primeFactors_prod_primeFactors b
  have hsubset : P.divisors ⊆ b.divisors :=
    Nat.divisors_subset_of_dvd hb hPdvd
  have hreduce :
      (∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) * F d) =
        ∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) * F d := by
    symm
    apply Finset.sum_subset hsubset
    intro d hdB hdP
    have hdb : d ∣ b := Nat.dvd_of_mem_divisors hdB
    have hnotSq : ¬ Squarefree d := by
      intro hsq
      have hdp : d ∣ P := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq]
        dsimp [P]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdb hb)
      exact hdP (Nat.mem_divisors.mpr ⟨hdp, hP.ne_zero⟩)
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnotSq]
  rw [hreduce]
  apply Finset.sum_bij'
    (fun (d : ℕ) (_hd : d ∈ P.divisors) => d.primeFactors)
    (fun (U : Finset ℕ) (_hU : U ∈ (b.primeFactors.powerset : Finset (Finset ℕ))) =>
      ∏ q ∈ U, q)
  · intro d hd
    have hdp : d ∣ P := Nat.dvd_of_mem_divisors hd
    have hsub' : d.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hdp hP.ne_zero
    simpa [hPfac] using Finset.mem_powerset.mpr hsub'
  · intro U hU
    have hsub : U ⊆ b.primeFactors := Finset.mem_powerset.mp hU
    have hsprime : ∀ q ∈ U, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (hsub hq)
    have hdiv : (∏ q ∈ U, q) ∣ P := by
      dsimp [P]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact Nat.mem_divisors.mpr ⟨hdiv, hP.ne_zero⟩
  · intro d hd
    simp [Nat.prod_primeFactors_of_squarefree
      (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
  · intro U hU
    have hsub : U ⊆ b.primeFactors := Finset.mem_powerset.mp hU
    have hsprime : ∀ q ∈ U, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (hsub hq)
    simpa [Nat.primeFactors_prod hsprime]
  · intro d hd
    have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
    have hdSq : Squarefree d := hP.squarefree_of_dvd hdP
    have hcard : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
      have hc :=
        (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
          (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))).2 hdSq
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hc
      exact hc.symm
    rw [ArithmeticFunction.moebius_apply_of_squarefree hdSq, hcard]
    norm_cast
    rw [Nat.prod_primeFactors_of_squarefree hdSq]

/-- The logarithm of a natural quotient is the difference of logarithms. -/
theorem log_nat_quotient_normalization (b d : ℕ) (hb : 1 < b) (hdb : d ∣ b) :
    Real.log ((b / d : ℕ) : ℝ) / Real.log (b : ℝ) =
      1 - Real.log (d : ℝ) / Real.log (b : ℝ) := by
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hbpos : 0 < b := by omega
  have hbneNat : b ≠ 0 := Nat.ne_of_gt hbpos
  have hbne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbneNat
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdb hbpos
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
  rw [Nat.cast_div_charZero hdb, Real.log_div hbne hdne]
  field_simp [ne_of_gt hlogb]

/-- Logarithm of a product indexed by a finite set of natural factors. -/
theorem log_nat_product (U : Finset ℕ) (hprime : ∀ q ∈ U, q.Prime) :
    Real.log ((∏ q ∈ U, q : ℕ) : ℝ) = ∑ q ∈ U, Real.log (q : ℝ) := by
  rw [Nat.cast_prod]
  apply Real.log_prod
  intro q hq
  exact ne_of_gt (by exact_mod_cast (hprime q hq).pos)

/-- The genuine arithmetic divisor weight is exactly the finite difference on
    the distinct prime factors. This identity includes nonsquarefree b. -/
def arithmeticWeight (b : ℕ) : ℝ :=
  ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) *
    h (Real.log ((b / d : ℕ) : ℝ) / Real.log (b : ℝ))

def normalizedPrimeLog (b : ℕ) (q : ℕ) : ℝ :=
  Real.log (q : ℝ) / Real.log (b : ℝ)

theorem arithmeticWeight_eq_fd (b : ℕ) (hb : 1 < b) :
    arithmeticWeight b = fd b.primeFactors (normalizedPrimeLog b) := by
  classical
  have hb0 : b ≠ 0 := by omega
  unfold arithmeticWeight fd
  rw [mobius_divisor_sum_eq_powerset_product b hb0
    (fun d => h (Real.log ((b / d : ℕ) : ℝ) / Real.log (b : ℝ)))]
  apply Finset.sum_congr rfl
  intro U hU
  have hsub : U ⊆ b.primeFactors := Finset.mem_powerset.mp hU
  let d : ℕ := ∏ q ∈ U, q
  have hdiv : d ∣ b := by
    dsimp [d]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
      (Nat.prod_primeFactors_dvd b)
  have hsprime : ∀ q ∈ U, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (hsub hq)
  have hnorm := log_nat_quotient_normalization b d hb hdiv
  have hlogprod := log_nat_product U hsprime
  have hsumdiv :
      (∑ q ∈ U, Real.log (q : ℝ) / Real.log (b : ℝ)) =
        (∑ q ∈ U, Real.log (q : ℝ)) / Real.log (b : ℝ) := by
    rw [Finset.sum_div]
  have harg :
      Real.log ((b / d : ℕ) : ℝ) / Real.log (b : ℝ) =
        1 - ∑ q ∈ U, normalizedPrimeLog b q := by
    dsimp [d, normalizedPrimeLog]
    rw [hnorm, hlogprod, ← hsumdiv]
  rw [harg]


end
end MobiusRefinedWeightBridgeAudit



namespace MobiusRefinedWeightBridgeAudit
open MobiusSignedLogWeightRefined
open MobiusRefinedLogWeightArithmetic

lemma sum_powerset_singleton {ι : Type*} [DecidableEq ι] (a : ι)
    (f : Finset ι → ℝ) :
    (∑ T ∈ ({a} : Finset ι).powerset, f T) = f ∅ + f {a} := by
  classical
  rw [show ({a} : Finset ι) = insert a ∅ by simp,
    Finset.sum_powerset_insert (by simp)]
  simp [Finset.powerset_empty]

lemma sum_powerset_pair {ι : Type*} [DecidableEq ι] (a b : ι)
    (hab : a ≠ b) (f : Finset ι → ℝ) :
    (∑ T ∈ ({a,b} : Finset ι).powerset, f T) =
      f ∅ + f {a} + f {b} + f {a,b} := by
  classical
  have hset : ({a,b} : Finset ι) = insert a {b} := by simp [hab]
  rw [hset, Finset.sum_powerset_insert (by simp [hab])]
  rw [sum_powerset_singleton b f]
  rw [sum_powerset_singleton b (fun T => f (insert a T))]
  simp [hab, add_comm, add_left_comm, add_assoc]

lemma sum_powerset_triple {ι : Type*} [DecidableEq ι] (a b c : ι)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Finset ι → ℝ) :
    (∑ T ∈ ({a,b,c} : Finset ι).powerset, f T) =
      f ∅ + f {a} + f {b} + f {c} + f {a,b} + f {a,c} + f {b,c} + f {a,b,c} := by
  classical
  have hset : ({a,b,c} : Finset ι) = insert a {b,c} := by simp [hab, hac, hbc]
  rw [hset, Finset.sum_powerset_insert (by simp [hab, hac])]
  rw [sum_powerset_pair b c hbc f]
  rw [sum_powerset_pair b c hbc (fun T => f (insert a T))]
  simp [hab, hac, hbc, add_comm, add_left_comm, add_assoc]

theorem fd_three {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    fd {a,b,c} x = three (x a) (x b) (x c) := by
  classical
  have hset : ({a,b,c} : Finset ι) = insert a {b,c} := by simp [hab, hac, hbc]
  have ha : a ∉ ({b,c} : Finset ι) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hmem | hmem
    · exact hab hmem
    · exact hac hmem
  rw [hset, fd_insert {b,c} x a ha, fd_pair x b c hbc]
  have hsum := sum_powerset_pair b c hbc
    (fun T => (-1 : ℝ)^T.card * h (1 - (∑ i ∈ T, x i + x a)))
  rw [hsum]
  simp [three, two, Finset.card_insert_of_notMem, hbc, add_comm, add_left_comm, add_assoc]
  ring_nf

theorem fd_four {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    fd {a,b,c,d} x = four (x a) (x b) (x c) (x d) := by
  classical
  have hset : ({a,b,c,d} : Finset ι) = insert d {a,b,c} := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hd : d ∉ ({a,b,c} : Finset ι) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hmem | hmem | hmem
    · exact (Ne.symm had) hmem
    · exact (Ne.symm hbd) hmem
    · exact (Ne.symm hcd) hmem
  rw [hset, fd_insert {a,b,c} x d hd, fd_three x a b c hab hac hbc]
  have hshift := sum_powerset_triple a b c hab hac hbc
    (fun T => (-1 : ℝ)^T.card * h (1 - (∑ i ∈ T, x i + x d)))
  rw [hshift]
  simp [Finset.card_insert_of_notMem, hab, hac, hbc, add_comm, add_left_comm, add_assoc]
  unfold four
  ring_nf

end MobiusRefinedWeightBridgeAudit

namespace MobiusRefinedWeightMajorant
noncomputable section
open MobiusSignedLogWeightRefined MobiusRefinedLogWeightArithmetic
open MobiusRefinedWeightBridgeAudit

theorem one_multiplicity_lower (m : ℕ) (a : ℝ)
    (hm : 1 ≤ m) (hm4 : m ≤ 4) (hs : (m:ℝ)*a=1) :
    (if m=1 then (-1:ℝ) else 0) ≤ one a := by
  interval_cases m
  · have ha : a=1 := by norm_num at hs; linarith
    subst a
    simp [prime_exact]
  · have ha : a=1/2 := by norm_num at hs; linarith
    subst a
    norm_num [prime_power_values.1]
  · have ha : a=1/3 := by norm_num at hs; linarith
    subst a
    norm_num [prime_power_values.2.1]
  · have ha : a=1/4 := by norm_num at hs; linarith
    subst a
    norm_num [prime_power_values.2.2]

theorem two_multiplicity_lower (m n : ℕ) (a b : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hbudget : m+n ≤ 4)
    (ha : 1/5 ≤ a) (hb : 1/5 ≤ b) (hs : (m:ℝ)*a+(n:ℝ)*b=1) :
    (if m=1 ∧ n=1 then (1:ℝ) else 0) ≤ two a b := by
  have hcases : (m=1 ∧ n=1) ∨ (m=2 ∧ n=1) ∨ (m=1 ∧ n=2) ∨
      (m=3 ∧ n=1) ∨ (m=1 ∧ n=3) ∨ (m=2 ∧ n=2) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at hs ⊢
  · exact semiprime_lower a b ha hb hs
  · exact repeated_two_nonneg a b (by linarith) (by linarith) hs
  · rw [two_comm]
    exact repeated_two_nonneg b a (by linarith) (by linarith) (by linarith)
  · exact repeated_three_nonneg a b (by linarith) (by linarith) hs
  · rw [two_comm]
    exact repeated_three_nonneg b a (by linarith) (by linarith) (by linarith)
  · exact double_double_nonneg a b (by linarith) (by linarith) hs

theorem three_multiplicity_lower (m n k : ℕ) (a b c : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hbudget : m+n+k ≤ 4)
    (ha : 1/5 ≤ a) (hb : 1/5 ≤ b) (hc : 1/5 ≤ c)
    (hs : (m:ℝ)*a+(n:ℝ)*b+(k:ℝ)*c=1) :
    (if m=1 ∧ n=1 ∧ k=1 then (-1:ℝ) else 0) ≤ three a b c := by
  have hcases : (m=1 ∧ n=1 ∧ k=1) ∨ (m=2 ∧ n=1 ∧ k=1) ∨
      (m=1 ∧ n=2 ∧ k=1) ∨ (m=1 ∧ n=1 ∧ k=2) := by omega
  rcases hcases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num at hs ⊢
  · exact (three_signed_bounds a b c ha hb hc hs).1
  · exact repeated_three_factor_nonneg a b c ha (by linarith) (by linarith) hs
  · rw [three_swap]
    exact repeated_three_factor_nonneg b a c hb (by linarith) (by linarith) (by linarith)
  · rw [three_rotate, three_rotate]
    exact repeated_three_factor_nonneg c a b hc (by linarith) (by linarith) (by linarith)

/-- Finite exponent majorant: every positive multiplicity pattern with total
    multiplicity at most four is covered, including repeated factors. -/
theorem finite_multiplicity_majorant {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (e : ι → ℕ) (x : ι → ℝ)
    (he : ∀ q ∈ S, 1 ≤ e q) (hbudget : ∑ q ∈ S, e q ≤ 4)
    (hx : ∀ q ∈ S, 1/5 ≤ x q)
    (hs : ∑ q ∈ S, (e q:ℝ)*x q = 1) :
    (if ∀ q ∈ S, e q=1 then (-1:ℝ)^S.card else 0) ≤ fd S x := by
  classical
  have hcard : S.card ≤ 4 := by
    calc S.card = ∑ q ∈ S, 1 := by simp
         _ ≤ ∑ q ∈ S, e q := Finset.sum_le_sum he
         _ ≤ 4 := hbudget
  have hpos : 0 < S.card := by
    by_contra h
    have hS : S=∅ := Finset.card_eq_zero.mp (by omega)
    simp [hS] at hs
  have hc : S.card=1 ∨ S.card=2 ∨ S.card=3 ∨ S.card=4 := by omega
  rcases hc with hc | hc | hc | hc
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
    rw [fd_singleton x a]
    simpa using one_multiplicity_lower (e a) (x a)
      (he a (by simp)) (by simpa using hbudget) (by simpa using hs)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have hsa := he a (by simp)
    have hsb := he b (by simp)
    have hxa := hx a (by simp)
    have hxb := hx b (by simp)
    rw [fd_pair x a b hab]
    simpa [hab, and_assoc] using two_multiplicity_lower (e a) (e b) (x a) (x b)
      hsa hsb (by simpa [hab] using hbudget) hxa hxb (by simpa [hab] using hs)
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
    rw [fd_three x a b c hab hac hbc]
    simpa [hab,hac,hbc,and_assoc,pow_succ] using three_multiplicity_lower
      (e a) (e b) (e c) (x a) (x b) (x c)
      (he a (by simp)) (he b (by simp)) (he c (by simp))
      (by simpa [hab,hac,hbc,add_assoc] using hbudget)
      (hx a (by simp)) (hx b (by simp)) (hx c (by simp))
      (by simpa [hab,hac,hbc,add_assoc] using hs)
  · obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp hc
    have heq : e a=1 ∧ e b=1 ∧ e c=1 ∧ e d=1 := by
      have hbudget' : e a+e b+e c+e d ≤ 4 := by
        simpa [hab,hac,had,hbc,hbd,hcd,add_assoc] using hbudget
      have ha := he a (by simp)
      have hb := he b (by simp)
      have hc := he c (by simp)
      have hd := he d (by simp)
      omega
    rcases heq with ⟨hea,heb,hec,hed⟩
    rw [fd_four x a b c d hab hac had hbc hbd hcd]
    have hsum : x a+x b+x c+x d=1 := by
      simpa [hab,hac,had,hbc,hbd,hcd,hea,heb,hec,hed,add_assoc] using hs
    simpa [hab,hac,had,hbc,hbd,hcd,hea,heb,hec,hed,pow_succ] using
      four_lower (x a) (x b) (x c) (x d)
        (hx a (by simp)) (hx b (by simp)) (hx c (by simp)) (hx d (by simp)) hsum

end
end MobiusRefinedWeightMajorant

namespace MobiusRefinedWeightMajorant
noncomputable section
open MobiusSignedLogWeightRefined MobiusRefinedLogWeightArithmetic
open MobiusRefinedWeightBridgeAudit

theorem factorization_normalized_log_sum (b : ℕ) (hb : 1 < b) :
    ∑ q ∈ b.primeFactors, (b.factorization q : ℝ) * normalizedPrimeLog b q = 1 := by
  have hlog : Real.log (b:ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hb))
  have hsum : (∑ q ∈ b.primeFactors, (b.factorization q:ℝ)*Real.log (q:ℝ)) =
      Real.log (b:ℝ) := by
    simpa [Finsupp.sum] using (Real.log_nat_eq_sum_factorization b).symm
  calc
    _ = (∑ q ∈ b.primeFactors, (b.factorization q:ℝ)*Real.log (q:ℝ)) /
        Real.log (b:ℝ) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro q hq
          simp [normalizedPrimeLog, mul_div_assoc]
    _ = 1 := by rw [hsum]; exact div_self hlog

theorem moebius_eq_factorization_sign (b : ℕ) (hb : b ≠ 0) :
    (ArithmeticFunction.moebius b : ℝ) =
      if ∀ q ∈ b.primeFactors, b.factorization q = 1
      then (-1:ℝ)^b.primeFactors.card else 0 := by
  classical
  by_cases hsq : Squarefree b
  · have hall : ∀ q ∈ b.primeFactors, b.factorization q=1 := by
      intro q hq
      exact Nat.factorization_eq_one_of_squarefree hsq
        (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    rw [if_pos hall, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    have hcard : ArithmeticFunction.cardFactors b = b.primeFactors.card := by
      rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum]
      calc
        _ = ∑ q ∈ b.primeFactors, 1 := by
          apply Finset.sum_congr rfl
          intro q hq
          exact hall q hq
        _ = b.primeFactors.card := by simp
    rw [hcard]
    norm_cast
  · have hnot : ¬ ∀ q ∈ b.primeFactors, b.factorization q=1 := by
      intro hall
      apply hsq
      apply Nat.squarefree_of_factorization_le_one hb
      intro q
      by_cases hq : q ∈ b.primeFactors
      · rw [hall q hq]
      · have hz : b.factorization q=0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa using hq
        rw [hz]
        omega
    rw [if_neg hnot, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

/-- The genuine quartic Möbius divisor weight majorizes μ for every integer
    with at most four prime factors counted with multiplicity and all
    normalized prime logarithms at least 1/5. -/
theorem arithmeticWeight_majorant (b : ℕ) (hb : 1 < b)
    (hbudget : ArithmeticFunction.cardFactors b ≤ 4)
    (hx : ∀ q ∈ b.primeFactors, 1/5 ≤ normalizedPrimeLog b q) :
    (ArithmeticFunction.moebius b : ℝ) ≤ arithmeticWeight b := by
  have hb0 : b ≠ 0 := by omega
  rw [arithmeticWeight_eq_fd b hb, moebius_eq_factorization_sign b hb0]
  apply finite_multiplicity_majorant b.primeFactors b.factorization (normalizedPrimeLog b)
  · intro q hq
    exact Nat.succ_le_of_lt ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      hb0 (Nat.dvd_of_mem_primeFactors hq))
  · simpa [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum] using hbudget
  · exact hx
  · exact factorization_normalized_log_sum b hb

theorem arithmeticWeight_majorant_of_log_bound (b : ℕ) (hb : 1 < b)
    (hbudget : ArithmeticFunction.cardFactors b ≤ 4)
    (hx : ∀ q ∈ b.primeFactors, Real.log (b:ℝ) ≤ 5*Real.log (q:ℝ)) :
    (ArithmeticFunction.moebius b : ℝ) ≤ arithmeticWeight b := by
  apply arithmeticWeight_majorant b hb hbudget
  intro q hq
  unfold normalizedPrimeLog
  have hlog : 0 < Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast hb)
  apply (le_div_iff₀ hlog).2
  have h := hx q hq
  linarith

end
end MobiusRefinedWeightMajorant




namespace MobiusFiniteMoments
noncomputable section
open Finset

def diff {ι : Type*} (S : Finset ι) (x : ι → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ U ∈ S.powerset, (-1:ℝ)^U.card * (t - ∑ i ∈ U, x i)^j

theorem diff_empty {ι : Type*} (x : ι → ℝ) (j : ℕ) (t : ℝ) :
    diff (∅ : Finset ι) x j t = t^j := by
  simp [diff]

theorem diff_insert {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι) (ha : a∉S) (x : ι → ℝ) (j : ℕ) (t : ℝ) :
    diff (insert a S) x j t = diff S x j t - diff S x j (t-x a) := by
  unfold diff
  rw [Finset.sum_powerset_insert ha]
  have hs :
      (∑ U ∈ S.powerset, (-1:ℝ)^(insert a U).card *
        (t - ∑ i ∈ insert a U, x i)^j) =
      -(∑ U ∈ S.powerset, (-1:ℝ)^U.card *
        (t-x a - ∑ i ∈ U, x i)^j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    have haU : a∉U := fun h => ha (Finset.mem_powerset.mp hU h)
    rw [Finset.card_insert_of_notMem haU, Finset.sum_insert haU, pow_succ]
    congr 1 <;> ring
  rw [hs]
  ring

theorem pow_shift (y a : ℝ) (j : ℕ) :
    (y+a)^j-y^j = ∑ k ∈ Finset.range j,
      (j.choose k:ℝ)*a^(j-k)*y^k := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
  have h : (∑ k ∈ Finset.range j, y^k*a^(j-k)*(j.choose k:ℝ)) =
      ∑ k ∈ Finset.range j, (j.choose k:ℝ)*a^(j-k)*y^k := by
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h]
  ring

theorem diff_insert_binomial {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι) (ha : a∉S) (x : ι → ℝ) (j : ℕ) (t : ℝ) :
    diff (insert a S) x j t = ∑ k ∈ Finset.range j,
      (j.choose k:ℝ)*x a^(j-k)*diff S x k (t-x a) := by
  rw [diff_insert S a ha]
  unfold diff
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ U ∈ S.powerset, ∑ k ∈ Finset.range j,
          (j.choose k:ℝ)*x a^(j-k)*
            ((-1:ℝ)^U.card*(t-x a-∑ i ∈ U, x i)^k) := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [← mul_sub]
      have hp := pow_shift (t-x a-∑ i ∈ U, x i) (x a) j
      have hy : t-∑ i ∈ U, x i = (t-x a-∑ i ∈ U, x i)+x a := by ring
      rw [hy, hp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]

theorem diff_bounds {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x : ι → ℝ) (hx : ∀ i∈S, 0≤x i) :
    ∀ (j : ℕ) (t : ℝ), (∑ i∈S, x i)≤t →
      0≤diff S x j t ∧ diff S x j t≤t^j := by
  induction S using Finset.induction_on with
  | empty =>
    intro j t ht
    simp only [diff_empty, Finset.sum_empty] at *
    exact ⟨pow_nonneg ht j, le_rfl⟩
  | @insert a S ha ih =>
    intro j t ht
    have hxa : 0≤x a := hx a (by simp)
    have hxS : ∀ i∈S, 0≤x i := fun i hi => hx i (by simp [hi])
    have htS : (∑ i∈S, x i)≤t-x a := by
      rw [Finset.sum_insert ha] at ht
      linarith
    have hnon : 0≤diff (insert a S) x j t := by
      rw [diff_insert_binomial S a ha]
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hxa _))
        (ih hxS k (t-x a) htS).1
    constructor
    · exact hnon
    · rw [diff_insert S a ha]
      have hn := (ih hxS j (t-x a) htS).1
      have hu := (ih hxS j t (by linarith)).2
      linarith

end
end MobiusFiniteMoments

namespace MobiusGeneralizedMangoldt
noncomputable section
open MobiusSignedLogWeightRefined MobiusRefinedWeightBridgeAudit
open MobiusRefinedWeightMajorant MobiusFiniteMoments

/-- Genuine normalized generalized Mangoldt divisor moment. -/
def normalizedMoment (b j : ℕ) : ℝ :=
  ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) *
    (Real.log ((b/d : ℕ) : ℝ) / Real.log (b : ℝ))^j

theorem normalizedMoment_eq_diff (b j : ℕ) (hb : 1 < b) :
    normalizedMoment b j = diff b.primeFactors (normalizedPrimeLog b) j 1 := by
  classical
  have hb0 : b ≠ 0 := by omega
  unfold normalizedMoment diff
  rw [mobius_divisor_sum_eq_powerset_product b hb0
    (fun d => (Real.log ((b/d : ℕ) : ℝ) / Real.log (b : ℝ))^j)]
  apply Finset.sum_congr rfl
  intro U hU
  have hsub : U ⊆ b.primeFactors := Finset.mem_powerset.mp hU
  let d : ℕ := ∏ q ∈ U, q
  have hdiv : d ∣ b := by
    dsimp [d]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
      (Nat.prod_primeFactors_dvd b)
  have hsprime : ∀ q ∈ U, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (hsub hq)
  have hnorm := log_nat_quotient_normalization b d hb hdiv
  have hlogprod := log_nat_product U hsprime
  have hsumdiv :
      (∑ q ∈ U, Real.log (q : ℝ) / Real.log (b : ℝ)) =
        (∑ q ∈ U, Real.log (q : ℝ)) / Real.log (b : ℝ) := by
    rw [Finset.sum_div]
  have harg :
      Real.log ((b/d : ℕ) : ℝ) / Real.log (b : ℝ) =
        1 - ∑ q ∈ U, normalizedPrimeLog b q := by
    dsimp [d, normalizedPrimeLog]
    rw [hnorm, hlogprod, ←hsumdiv]
  rw [harg]

theorem normalizedPrimeLog_nonneg (b : ℕ) (hb : 1 < b)
    (q : ℕ) (hq : q ∈ b.primeFactors) :
    0 ≤ normalizedPrimeLog b q := by
  unfold normalizedPrimeLog
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hq).one_lt.le))
    (Real.log_pos (by exact_mod_cast hb)).le

theorem normalizedPrimeLog_sum_le_one (b : ℕ) (hb : 1 < b) :
    (∑ q ∈ b.primeFactors, normalizedPrimeLog b q) ≤ 1 := by
  have hb0 : b ≠ 0 := by omega
  calc
    _ ≤ ∑ q ∈ b.primeFactors,
        (b.factorization q : ℝ)*normalizedPrimeLog b q := by
      apply Finset.sum_le_sum
      intro q hq
      have he : 1 ≤ (b.factorization q : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt
          ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
            hb0 (Nat.dvd_of_mem_primeFactors hq))
      have hx := normalizedPrimeLog_nonneg b hb q hq
      nlinarith
    _ = 1 := factorization_normalized_log_sum b hb

/-- Every normalized divisor moment lies in [0,1].  No roughness or bound
on the number of prime factors is needed. -/
theorem normalizedMoment_bounds (b j : ℕ) (hb : 1 < b) :
    0 ≤ normalizedMoment b j ∧ normalizedMoment b j ≤ 1 := by
  rw [normalizedMoment_eq_diff b j hb]
  simpa only [one_pow] using diff_bounds b.primeFactors
    (normalizedPrimeLog b) (normalizedPrimeLog_nonneg b hb)
    j 1 (normalizedPrimeLog_sum_le_one b hb)

theorem arithmeticWeight_eq_normalizedMoments (b : ℕ) :
    arithmeticWeight b =
      lambda1*normalizedMoment b 1 + lambda2*normalizedMoment b 2 +
      lambda3*normalizedMoment b 3 + lambda4*normalizedMoment b 4 := by
  unfold arithmeticWeight normalizedMoment
  simp only [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  unfold h
  ring

end
end MobiusGeneralizedMangoldt



/-! Finite polynomial certificate for quadratic removal of log(b) denominators.
The arithmetic identification of the variables and support counting are separate. -/
namespace MobiusDenominatorQuadratic

noncomputable section

def rem (j : ℕ) (u : ℝ) : ℝ :=
  1 - (1-u)^j * (1 + (j:ℝ)*u + ((j:ℝ)*((j:ℝ)+1)/2)*u^2)

theorem rem_one (u : ℝ) : rem 1 u = u^3 := by
  unfold rem
  norm_num
  ring

theorem rem_two (u : ℝ) : rem 2 u = u^3 * (1 + 3*(1-u)) := by
  unfold rem
  norm_num
  ring

theorem rem_three (u : ℝ) :
    rem 3 u = u^3 * (1 + 3*(1-u) + 6*(1-u)^2) := by
  unfold rem
  norm_num
  ring

theorem rem_four (u : ℝ) :
    rem 4 u = u^3 * (1 + 3*(1-u) + 6*(1-u)^2 + 10*(1-u)^3) := by
  unfold rem
  norm_num
  ring

theorem rem_bounds_one (u : ℝ) (hu0 : 0≤u) :
    0 ≤ rem 1 u ∧ rem 1 u ≤ u^3 := by
  rw [rem_one]
  exact ⟨by positivity, le_rfl⟩

theorem rem_bounds_two (u : ℝ) (hu0 : 0≤u) (hu1 : u≤1) :
    0 ≤ rem 2 u ∧ rem 2 u ≤ 4*u^3 := by
  constructor
  · rw [rem_two]
    have hv : 0≤1-u := by linarith
    positivity
  · have h : 0≤3*u^4 := by positivity
    rw [rem_two]
    nlinarith

theorem rem_bounds_three (u : ℝ) (hu0 : 0≤u) (hu1 : u≤1) :
    0 ≤ rem 3 u ∧ rem 3 u ≤ 10*u^3 := by
  constructor
  · rw [rem_three]
    have hv : 0≤1-u := by linarith
    positivity
  · have h : 0 ≤ u^4 * (15-6*u) :=
      mul_nonneg (by positivity) (by linarith)
    rw [rem_three]
    nlinarith

theorem rem_bounds_four (u : ℝ) (hu0 : 0≤u) (hu1 : u≤1) :
    0 ≤ rem 4 u ∧ rem 4 u ≤ 20*u^3 := by
  constructor
  · rw [rem_four]
    have hv : 0≤1-u := by linarith
    positivity
  · have hv : 0 ≤ 45-36*u+10*u^2 := by nlinarith [sq_nonneg u]
    have h : 0 ≤ u^4 * (45-36*u+10*u^2) := mul_nonneg (by positivity) hv
    rw [rem_four]
    nlinarith

theorem normalized_difference (j : ℕ) (u v : ℝ) :
    v - v*(1-u)^j*(1+(j:ℝ)*u+((j:ℝ)*((j:ℝ)+1)/2)*u^2) =
      v * rem j u := by
  unfold rem
  ring

theorem scale_rem_bound (v r C : ℝ) (hv0 : 0≤v) (hv1 : v≤1)
    (hr0 : 0≤r) (hrC : r≤C) : 0≤v*r ∧ v*r≤C := by
  constructor
  · exact mul_nonneg hv0 hr0
  · calc v*r ≤ 1*r := mul_le_mul_of_nonneg_right hv1 hr0
         _ = r := one_mul r
         _ ≤ C := hrC

theorem signed_error_bound (u e1 e2 e3 e4 : ℝ)
    (he1 : 0≤e1 ∧ e1≤u^3) (he2 : 0≤e2 ∧ e2≤4*u^3)
    (he3 : 0≤e3 ∧ e3≤10*u^3) (he4 : 0≤e4 ∧ e4≤20*u^3) :
    -(20091/64:ℝ)*u^3 ≤
       (-1633/192:ℝ)*e1 + (4805/192:ℝ)*e2 - (733/24:ℝ)*e3 + (625/48:ℝ)*e4 ∧
    (-1633/192:ℝ)*e1 + (4805/192:ℝ)*e2 - (733/24:ℝ)*e3 + (625/48:ℝ)*e4
      ≤ (17305/48:ℝ)*u^3 := by
  constructor <;> nlinarith [he1.1, he1.2, he2.1, he2.2, he3.1, he3.2, he4.1, he4.2]


end
end MobiusDenominatorQuadratic

namespace MobiusGeneralizedMangoldt
noncomputable section
open MobiusSignedLogWeightRefined MobiusRefinedWeightBridgeAudit
open MobiusDenominatorQuadratic

/-- The usual generalized Mangoldt divisor sum, with no normalization. -/
def generalizedMangoldt (b j : ℕ) : ℝ :=
  ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) *
    Real.log ((b/d : ℕ) : ℝ)^j

theorem normalizedMoment_eq_generalizedMangoldt (b j : ℕ) :
    normalizedMoment b j = generalizedMangoldt b j / Real.log (b:ℝ)^j := by
  unfold normalizedMoment generalizedMangoldt
  simp_rw [div_pow, ←mul_div_assoc]
  rw [Finset.sum_div]

theorem generalizedMangoldt_eq_scaledMoment (b j : ℕ) (hb : 1 < b) :
    generalizedMangoldt b j = Real.log (b:ℝ)^j * normalizedMoment b j := by
  have hl : Real.log (b:ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hb))
  rw [normalizedMoment_eq_generalizedMangoldt]
  field_simp

theorem generalizedMangoldt_bounds (b j : ℕ) (hb : 1 < b) :
    0 ≤ generalizedMangoldt b j ∧
      generalizedMangoldt b j ≤ Real.log (b:ℝ)^j := by
  rw [generalizedMangoldt_eq_scaledMoment b j hb]
  have hl : 0 ≤ Real.log (b:ℝ)^j :=
    pow_nonneg (Real.log_pos (by exact_mod_cast hb)).le j
  have hv := normalizedMoment_bounds b j hb
  constructor
  · exact mul_nonneg hl hv.1
  · simpa using mul_le_mul_of_nonneg_left hv.2 hl

def fixedDenominatorMoment (b j : ℕ) (L : ℝ) : ℝ :=
  generalizedMangoldt b j / L^j

def quadraticPolynomial (j : ℕ) (u : ℝ) : ℝ :=
  1 + (j:ℝ)*u + ((j:ℝ)*((j:ℝ)+1)/2)*u^2

def quadraticWeight (b : ℕ) (L u : ℝ) : ℝ :=
  lambda1*fixedDenominatorMoment b 1 L*quadraticPolynomial 1 u +
  lambda2*fixedDenominatorMoment b 2 L*quadraticPolynomial 2 u +
  lambda3*fixedDenominatorMoment b 3 L*quadraticPolynomial 3 u +
  lambda4*fixedDenominatorMoment b 4 L*quadraticPolynomial 4 u

theorem fixedDenominatorMoment_eq_scaled (b j : ℕ) (hb : 1 < b)
    (L u : ℝ) (hL : L ≠ 0) (hscale : Real.log (b:ℝ) = (1-u)*L) :
    fixedDenominatorMoment b j L = normalizedMoment b j*(1-u)^j := by
  unfold fixedDenominatorMoment
  rw [generalizedMangoldt_eq_scaledMoment b j hb, hscale, mul_pow]
  field_simp

theorem arithmeticWeight_sub_quadratic (b : ℕ) (hb : 1 < b)
    (L u : ℝ) (hL : L ≠ 0) (hscale : Real.log (b:ℝ) = (1-u)*L) :
    arithmeticWeight b - quadraticWeight b L u =
      lambda1*(normalizedMoment b 1*rem 1 u) +
      lambda2*(normalizedMoment b 2*rem 2 u) +
      lambda3*(normalizedMoment b 3*rem 3 u) +
      lambda4*(normalizedMoment b 4*rem 4 u) := by
  rw [arithmeticWeight_eq_normalizedMoments]
  unfold quadraticWeight
  simp_rw [fixedDenominatorMoment_eq_scaled b _ hb L u hL hscale]
  unfold quadraticPolynomial rem
  ring

/-- The genuine arithmetic weight satisfies the same signed cubic error
certificate as the four abstract moments. -/
theorem arithmeticWeight_quadratic_error (b : ℕ) (hb : 1 < b)
    (L u : ℝ) (hL : L ≠ 0) (hscale : Real.log (b:ℝ) = (1-u)*L)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    -(20091/64:ℝ)*u^3 ≤ arithmeticWeight b - quadraticWeight b L u ∧
      arithmeticWeight b - quadraticWeight b L u ≤ (17305/48:ℝ)*u^3 := by
  have hv1 := normalizedMoment_bounds b 1 hb
  have hv2 := normalizedMoment_bounds b 2 hb
  have hv3 := normalizedMoment_bounds b 3 hb
  have hv4 := normalizedMoment_bounds b 4 hb
  have hr1 := rem_bounds_one u hu0
  have hr2 := rem_bounds_two u hu0 hu1
  have hr3 := rem_bounds_three u hu0 hu1
  have hr4 := rem_bounds_four u hu0 hu1
  have he1 := scale_rem_bound (normalizedMoment b 1) (rem 1 u) (u^3)
    hv1.1 hv1.2 hr1.1 hr1.2
  have he2 := scale_rem_bound (normalizedMoment b 2) (rem 2 u) (4*u^3)
    hv2.1 hv2.2 hr2.1 hr2.2
  have he3 := scale_rem_bound (normalizedMoment b 3) (rem 3 u) (10*u^3)
    hv3.1 hv3.2 hr3.1 hr3.2
  have he4 := scale_rem_bound (normalizedMoment b 4) (rem 4 u) (20*u^3)
    hv4.1 hv4.2 hr4.1 hr4.2
  rw [arithmeticWeight_sub_quadratic b hb L u hL hscale]
  have hc := signed_error_bound u (normalizedMoment b 1*rem 1 u)
      (normalizedMoment b 2*rem 2 u) (normalizedMoment b 3*rem 3 u)
      (normalizedMoment b 4*rem 4 u) he1 he2 he3 he4
  dsimp [lambda1, lambda2, lambda3, lambda4]
  constructor <;> nlinarith [hc.1, hc.2]

theorem arithmeticWeight_quadratic_abs_error (b : ℕ) (hb : 1 < b)
    (L u : ℝ) (hL : L ≠ 0) (hscale : Real.log (b:ℝ) = (1-u)*L)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |arithmeticWeight b - quadraticWeight b L u| ≤ (17305/48:ℝ)*u^3 := by
  have he := arithmeticWeight_quadratic_error b hb L u hL hscale hu0 hu1
  have hu3 : 0 ≤ u^3 := pow_nonneg hu0 3
  apply abs_le.mpr
  constructor <;> nlinarith [he.1, he.2]

/-- Canonical parameter: the scaling identity and u in [0,1] now follow
from the concrete relation 0 < log b ≤ L. -/
theorem canonical_quadratic_error (b : ℕ) (hb : 1 < b) (L : ℝ)
    (hL : 0 < L) (hlog : Real.log (b:ℝ) ≤ L) :
    |arithmeticWeight b - quadraticWeight b L (1-Real.log (b:ℝ)/L)| ≤
      (17305/48:ℝ)*(1-Real.log (b:ℝ)/L)^3 := by
  apply arithmeticWeight_quadratic_abs_error b hb L _ (ne_of_gt hL)
  · field_simp
    ring
  · have hdiv := (div_le_one hL).2 hlog
    linarith
  · have hdiv : 0 ≤ Real.log (b:ℝ)/L :=
      div_nonneg (Real.log_pos (by exact_mod_cast hb)).le hL.le
    linarith

/-- Uniform finite-support error.  Injectivity and cardinality of an
arithmetic support can be supplied separately by the global argument. -/
theorem sum_arithmeticWeight_quadratic_abs_error {ι : Type*}
    (S : Finset ι) (b : ι → ℕ) (L u : ι → ℝ) (U : ℝ)
    (hb : ∀ i ∈ S, 1 < b i) (hL : ∀ i ∈ S, L i ≠ 0)
    (hscale : ∀ i ∈ S, Real.log (b i:ℝ) = (1-u i)*L i)
    (hu0 : ∀ i ∈ S, 0 ≤ u i) (hu1 : ∀ i ∈ S, u i ≤ 1)
    (huU : ∀ i ∈ S, u i ≤ U) :
    |∑ i ∈ S, (arithmeticWeight (b i)-quadraticWeight (b i) (L i) (u i))| ≤
      (S.card:ℝ)*(17305/48:ℝ)*U^3 := by
  calc
    _ ≤ ∑ i ∈ S, |arithmeticWeight (b i)-quadraticWeight (b i) (L i) (u i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (17305/48:ℝ)*U^3 := by
      apply Finset.sum_le_sum
      intro i hi
      have he := arithmeticWeight_quadratic_abs_error (b i) (hb i hi)
        (L i) (u i) (hL i hi) (hscale i hi) (hu0 i hi) (hu1 i hi)
      have hp : (u i)^3 ≤ U^3 := pow_le_pow_left₀ (hu0 i hi) (huU i hi) 3
      nlinarith
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end
end MobiusGeneralizedMangoldt
namespace MobiusBonferroniSignedRemainder
noncomputable section
open Finset

def trunc (t J : ℕ) : ℝ :=
  ∑ j ∈ range (J+1), (-1:ℝ)^j * (t.choose j:ℝ)

def rough (t : ℕ) : ℝ := if t = 0 then 1 else 0

def remainder (t J : ℕ) : ℝ :=
  if t = 0 then 0 else ((t-1).choose J:ℝ)

theorem trunc_succ_count (n J : ℕ) :
    trunc (n+1) J = (-1:ℝ)^J * (n.choose J:ℝ) := by
  induction J with
  | zero => simp [trunc]
  | succ J ih =>
    rw [trunc, show J+1+1 = (J+1)+1 by omega, sum_range_succ]
    change trunc (n+1) J + (-1:ℝ)^(J+1) * ((n+1).choose (J+1):ℝ) = _
    rw [ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem exact_remainder (t J : ℕ) :
    trunc t J = rough t + (-1:ℝ)^J * remainder t J := by
  cases t with
  | zero =>
    classical
    unfold trunc
    rw [Finset.sum_eq_single 0]
    · simp [rough, remainder]
    · intro j hj hne
      have hjpos : 0 < j := Nat.pos_of_ne_zero hne
      simp [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
    · simp [rough, remainder]
  | succ n => simpa [rough, remainder] using trunc_succ_count n J

theorem remainder_nonneg (t J : ℕ) : 0 ≤ remainder t J := by
  unfold remainder
  split_ifs <;> positivity

theorem even_upper (t j : ℕ) : rough t ≤ trunc t (2*j) := by
  rw [exact_remainder]
  have hp : (-1:ℝ)^(2*j) = 1 := by simp [pow_mul]
  rw [hp, one_mul]
  exact le_add_of_nonneg_right (remainder_nonneg t (2*j))

theorem odd_lower (t j : ℕ) : trunc t (2*j+1) ≤ rough t := by
  rw [exact_remainder]
  have hp : (-1:ℝ)^(2*j+1) = -1 := by simp [pow_add, pow_mul]
  rw [hp, neg_one_mul]
  linarith [remainder_nonneg t (2*j+1)]

theorem exact_if_count_le (t J : ℕ) (h : t ≤ J) :
    trunc t J = rough t := by
  rw [exact_remainder]
  have hr : remainder t J = 0 := by
    by_cases ht : t = 0
    · simp [remainder, ht]
    · have hh : t-1 < J := by omega
      simp [remainder, ht, Nat.choose_eq_zero_of_lt hh]
  simp [hr]

/-- An exact identity; no size estimate for the weighted remainder is assumed. -/
theorem weighted_exact {α : Type*} (S : Finset α)
    (w : α → ℝ) (t : α → ℕ) (J : ℕ) :
    (∑ x ∈ S, w x * rough (t x)) =
      (∑ x ∈ S, w x * trunc (t x) J) -
      (-1:ℝ)^J * (∑ x ∈ S, w x * remainder (t x) J) := by
  calc
    (∑ x ∈ S, w x * rough (t x)) =
        ∑ x ∈ S, w x * (trunc (t x) J - (-1:ℝ)^J * remainder (t x) J) := by
      apply sum_congr rfl
      intro x hx
      rw [exact_remainder]
      ring
    _ = (∑ x ∈ S, w x * trunc (t x) J) -
        (-1:ℝ)^J * (∑ x ∈ S, w x * remainder (t x) J) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib]
      congr 1
      calc
          (∑ x ∈ S, w x * ((-1:ℝ)^J * remainder (t x) J)) =
              ∑ x ∈ S, (-1:ℝ)^J * (w x * remainder (t x) J) := by
                apply sum_congr rfl
                intro x hx
                ring
          _ = (-1:ℝ)^J * (∑ x ∈ S, w x * remainder (t x) J) := by
                rw [Finset.mul_sum]

/-- Safe use of upper/lower Bonferroni bounds for weights of either sign. -/
theorem signed_majorant (w : ℝ) (t j k : ℕ) :
    w * rough t ≤ max w 0 * trunc t (2*j) - max (-w) 0 * trunc t (2*k+1) := by
  have hw : w = max w 0 - max (-w) 0 := by
    rcases le_total 0 w with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  calc
    w * rough t = max w 0 * rough t - max (-w) 0 * rough t := by
      calc
        w * rough t = (max w 0 - max (-w) 0) * rough t :=
          congrArg (fun z : ℝ => z * rough t) hw
        _ = _ := by ring
    _ ≤ max w 0 * trunc t (2*j) - max (-w) 0 * trunc t (2*k+1) := by
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left (even_upper t j) (le_max_right _ _)
      · exact mul_le_mul_of_nonneg_left (odd_lower t k) (le_max_right _ _)

theorem signed_sum_majorant {α : Type*} (S : Finset α)
    (w : α → ℝ) (t : α → ℕ) (j k : ℕ) :
    (∑ x ∈ S, w x * rough (t x)) ≤
      (∑ x ∈ S, max (w x) 0 * trunc (t x) (2*j)) -
      (∑ x ∈ S, max (-w x) 0 * trunc (t x) (2*k+1)) := by
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x hx
  exact signed_majorant (w x) (t x) j k

end
end MobiusBonferroniSignedRemainder


namespace MobiusQuarticSupportBonferroni
noncomputable section
open Finset
open MobiusFiniteMoments MobiusGeneralizedMangoldt MobiusRefinedWeightBridgeAudit
open MobiusSignedLogWeightRefined MobiusBonferroniSignedRemainder

/-- Taking more distinct finite differences than the degree annihilates a monomial. -/
theorem diff_eq_zero_of_lt_card {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) (j : ℕ) (t : ℝ) (h : j < S.card) :
    diff S x j t = 0 := by
  induction S using Finset.induction_on generalizing j t with
  | empty => simp at h
  | @insert a S ha ih =>
    rw [diff_insert_binomial S a ha]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k < j := Finset.mem_range.mp hk
    have hc : k < S.card := by
      rw [Finset.card_insert_of_notMem ha] at h
      omega
    rw [ih k (t-x a) hc, mul_zero]

/-- The genuine normalized generalized Mangoldt moment has at most j distinct factors. -/
theorem normalizedMoment_eq_zero_of_lt_primeFactors_card
    (b j : ℕ) (hb : 1 < b) (h : j < b.primeFactors.card) :
    normalizedMoment b j = 0 := by
  rw [normalizedMoment_eq_diff b j hb]
  exact diff_eq_zero_of_lt_card _ _ _ _ h

/-- The quartic weight vanishes beyond four DISTINCT prime factors,
even if b is not squarefree. -/
theorem arithmeticWeight_eq_zero_of_four_lt_primeFactors_card
    (b : ℕ) (hb : 1 < b) (h : 4 < b.primeFactors.card) :
    arithmeticWeight b = 0 := by
  rw [arithmeticWeight_eq_normalizedMoments]
  have h1 := normalizedMoment_eq_zero_of_lt_primeFactors_card b 1 hb (by omega)
  have h2 := normalizedMoment_eq_zero_of_lt_primeFactors_card b 2 hb (by omega)
  have h3 := normalizedMoment_eq_zero_of_lt_primeFactors_card b 3 hb (by omega)
  have h4 := normalizedMoment_eq_zero_of_lt_primeFactors_card b 4 hb h
  simp [h1,h2,h3,h4]

theorem generalizedMangoldt_eq_zero_of_four_lt_primeFactors_card
    (b j : ℕ) (hb : 1 < b) (h : 4 < b.primeFactors.card)
    (hj : j ≤ 4) :
    generalizedMangoldt b j = 0 := by
  rw [generalizedMangoldt_eq_scaledMoment b j hb,
    normalizedMoment_eq_zero_of_lt_primeFactors_card b j hb (by omega)]
  simp

/-- The quadratic fixed-denominator correction is also supported on at most
four distinct prime factors, for every value of its real parameters. -/
theorem quadraticWeight_eq_zero_of_four_lt_primeFactors_card
    (b : ℕ) (hb : 1 < b) (L u : ℝ) (h : 4 < b.primeFactors.card) :
    quadraticWeight b L u = 0 := by
  unfold quadraticWeight fixedDenominatorMoment quadraticPolynomial
  rw [generalizedMangoldt_eq_zero_of_four_lt_primeFactors_card b 1 hb h (by omega),
    generalizedMangoldt_eq_zero_of_four_lt_primeFactors_card b 2 hb h (by omega),
    generalizedMangoldt_eq_zero_of_four_lt_primeFactors_card b 3 hb h (by omega),
    generalizedMangoldt_eq_zero_of_four_lt_primeFactors_card b 4 hb h (by omega)]
  ring

/-- The number of distinct selected screening primes dividing b. -/
def screeningCount (Q : Finset ℕ) (b : ℕ) : ℕ :=
  (Q.filter (fun q => q ∣ b)).card

theorem screeningCount_le_primeFactors_card (Q : Finset ℕ) (b : ℕ)
    (hb : b ≠ 0) (hQ : ∀ q ∈ Q, q.Prime) :
    screeningCount Q b ≤ b.primeFactors.card := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqQ,hqb⟩ := Finset.mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr ⟨hQ q hqQ,hqb,hb⟩

/-- Environment Bonferroni becomes EXACT after multiplication by the quartic weight.
No roughness, no squarefreeness, and no multiplicity bound are assumed. -/
theorem weighted_screening_exact_four (Q : Finset ℕ) (b : ℕ)
    (hb : 1 < b) (hQ : ∀ q ∈ Q, q.Prime) :
    arithmeticWeight b * rough (screeningCount Q b) =
      arithmeticWeight b * trunc (screeningCount Q b) 4 := by
  by_cases hc : b.primeFactors.card ≤ 4
  · rw [exact_if_count_le _ _
      ((screeningCount_le_primeFactors_card Q b (by omega) hQ).trans hc)]
  · rw [arithmeticWeight_eq_zero_of_four_lt_primeFactors_card b hb (by omega)]
    simp

/-- The weighted Bonferroni remainder vanishes pointwise. -/
theorem weighted_screening_remainder_eq_zero (Q : Finset ℕ) (b : ℕ)
    (hb : 1 < b) (hQ : ∀ q ∈ Q, q.Prime) :
    arithmeticWeight b * remainder (screeningCount Q b) 4 = 0 := by
  by_cases hc : b.primeFactors.card ≤ 4
  · have ht : screeningCount Q b ≤ 4 :=
      (screeningCount_le_primeFactors_card Q b (by omega) hQ).trans hc
    have hr : remainder (screeningCount Q b) 4 = 0 := by
      unfold remainder
      split_ifs with hzero
      · rfl
      · have hh : screeningCount Q b - 1 < 4 := by omega
        simp [hzero, Nat.choose_eq_zero_of_lt hh]
    rw [hr]
    ring
  · rw [arithmeticWeight_eq_zero_of_four_lt_primeFactors_card b hb (by omega)]
    ring

theorem sum_weighted_screening_exact_four {α : Type*}
    (S : Finset α) (b : α → ℕ) (Q : α → Finset ℕ)
    (hb : ∀ i ∈ S, 1 < b i)
    (hQ : ∀ i ∈ S, ∀ q ∈ Q i, q.Prime) :
    (∑ i ∈ S, arithmeticWeight (b i) * rough (screeningCount (Q i) (b i))) =
      ∑ i ∈ S, arithmeticWeight (b i) * trunc (screeningCount (Q i) (b i)) 4 := by
  apply Finset.sum_congr rfl
  intro i hi
  exact weighted_screening_exact_four (Q i) (b i) (hb i hi) (hQ i hi)

theorem quadraticWeight_screening_exact_four (Q : Finset ℕ) (b : ℕ)
    (hb : 1 < b) (hQ : ∀ q ∈ Q, q.Prime) (L u : ℝ) :
    quadraticWeight b L u * rough (screeningCount Q b) =
      quadraticWeight b L u * trunc (screeningCount Q b) 4 := by
  by_cases hc : b.primeFactors.card ≤ 4
  · have ht : screeningCount Q b ≤ 4 :=
      (screeningCount_le_primeFactors_card Q b (by omega) hQ).trans hc
    rw [exact_if_count_le _ _ ht]
  · rw [quadraticWeight_eq_zero_of_four_lt_primeFactors_card b hb L u (by omega)]
    simp

end
end MobiusQuarticSupportBonferroni

theorem Conjectures.Goldbach.ArithmeticWeightMajorant :
    (∀ (b : ℕ), 1 < b → ArithmeticFunction.cardFactors b ≤ 4 → let h : ℝ → ℝ := fun x => (-1633/192 : ℝ)*x + (4805/192 : ℝ)*x^2 + (-733/24 : ℝ)*x^3 + (625/48 : ℝ)*x^4
  let arithmeticWeight : ℕ → ℝ := fun b => ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) * h (Real.log ((b / d : ℕ) : ℝ) / Real.log (b : ℝ))
  let normalizedPrimeLog : ℕ → ℕ → ℝ := fun b q => Real.log (q : ℝ) / Real.log (b : ℝ)
  (∀ q ∈ b.primeFactors, 1/5 ≤ normalizedPrimeLog b q) → (ArithmeticFunction.moebius b : ℝ) ≤ arithmeticWeight b) := by
  intro b hb hbudget
  dsimp only
  intro hx
  exact MobiusRefinedWeightMajorant.arithmeticWeight_majorant b hb hbudget hx

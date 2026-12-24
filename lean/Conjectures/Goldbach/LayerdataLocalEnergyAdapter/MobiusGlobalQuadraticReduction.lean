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


open scoped BigOperators

namespace MobiusRoughQuotientSupport

lemma base_pow_length_le_prod (s : ℕ) (L : List ℕ)
    (hL : ∀ q ∈ L, s ≤ q) : s ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    have hq : s ≤ q := hL q (by simp)
    have ht : ∀ r ∈ L, s ≤ r := fun r hr => hL r (by simp [hr])
    calc
      s ^ L.length * s ≤ L.prod * q := Nat.mul_le_mul (ih ht) hq
      _ = q * L.prod := Nat.mul_comm _ _

theorem cardFactors_le_four_of_rough {s b : ℕ}
    (hs : 1 ≤ s) (hb : 1 < b) (hsize : b < s ^ 5)
    (hrough : ∀ q, q.Prime → q ∣ b → s < q) :
    1 ≤ ArithmeticFunction.cardFactors b ∧ ArithmeticFunction.cardFactors b ≤ 4 := by
  have hb0 : b ≠ 0 := by omega
  have hbase : s ^ ArithmeticFunction.cardFactors b ≤ b := by
    rw [ArithmeticFunction.cardFactors_apply]
    have h := base_pow_length_le_prod s b.primeFactorsList (fun q hq =>
      Nat.le_of_lt (hrough q (Nat.prime_of_mem_primeFactorsList hq)
        (Nat.dvd_of_mem_primeFactorsList hq)))
    simpa [Nat.prod_primeFactorsList hb0] using h
  have hpos : 0 < ArithmeticFunction.cardFactors b :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hb
  refine ⟨hpos, ?_⟩
  by_contra hnot
  have hfive : 5 ≤ ArithmeticFunction.cardFactors b := by omega
  have hp : s^5 ≤ s^ArithmeticFunction.cardFactors b := Nat.pow_le_pow_right hs hfive
  omega

theorem normalized_prime_log_gt_fifth {s b q : ℕ}
    (hb : 1 < b) (hsize : b < s^5) (hsq : s < q) :
    (1/5 : ℝ) < Real.log (q : ℝ) / Real.log (b : ℝ) := by
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb
  have hqpos : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have hp : s^5 < q^5 := Nat.pow_lt_pow_left hsq (by omega)
  have hlt : (b : ℝ) < (q : ℝ)^5 := by exact_mod_cast (lt_trans hsize hp)
  have hlog : Real.log (b : ℝ) < 5 * Real.log (q : ℝ) := by
    have h := Real.log_lt_log (by linarith : (0 : ℝ) < b) hlt
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  apply (lt_div_iff₀ (Real.log_pos hbR)).mpr
  linarith

theorem rough_quotient_of_nonzero_moebius {s b : ℕ}
    (hs : s.Prime) (hfac : (s*b).minFac = s)
    (hmu : ArithmeticFunction.moebius (s*b) ≠ 0) :
    ∀ q, q.Prime → q ∣ b → s < q := by
  have hsf : Squarefree (s*b) := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
  have hnot : ¬ s ∣ b := by
    intro hdiv
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf) s hs (Nat.mul_dvd_mul_left s hdiv)
  intro q hq hqd
  have hle : s ≤ q := by
    rw [← hfac]
    exact Nat.minFac_le_of_dvd hq.two_le (dvd_mul_of_dvd_right hqd s)
  have hne : s ≠ q := by
    intro he
    exact hnot (by simpa [he] using hqd)
  omega

theorem frozen_nonzero_quotient_support {N s p b : ℕ}
    (hs : s.Prime) (hN : N < s^6) (hNs : s^5 ≤ N)
    (hp : 0 < p) (hpN : p < N) (hcentral : 3*p < 2*N)
    (hlarge : 1 < N-p) (hfac : (N-p).minFac = s)
    (hprod : N-p = s*b) (hmu : ArithmeticFunction.moebius (N-p) ≠ 0) :
    1 < b ∧ b < s^5 ∧
    (1 ≤ ArithmeticFunction.cardFactors b ∧ ArithmeticFunction.cardFactors b ≤ 4) ∧
    (∀ q, q.Prime → q ∣ b → (1/5 : ℝ) < Real.log (q : ℝ) / Real.log (b : ℝ)) := by
  have hspos := hs.pos
  have hrough : ∀ q, q.Prime → q ∣ b → s < q := by
    apply rough_quotient_of_nonzero_moebius hs
    · simpa [← hprod] using hfac
    · simpa [← hprod] using hmu
  have hthree : 3*s ≤ s^5 := by
    have hfour : 3 ≤ s^4 := by
      have hpow := Nat.pow_le_pow_left hs.two_le 4
      norm_num at hpow
      omega
    calc
      3*s ≤ s^4*s := Nat.mul_le_mul_right s hfour
      _ = s^5 := by ring
  have hb : 1 < b := by
    by_contra h
    have hle : b ≤ 1 := by omega
    have hqle : N-p ≤ s := by nlinarith [Nat.mul_le_mul_left s hle]
    have hwindow : N < 3*(N-p) := by omega
    omega
  have hlt : s*b < s*(s^5) := by
    have hsub : N-p < N := by omega
    calc
      s*b = N-p := hprod.symm
      _ < N := hsub
      _ < s^6 := hN
      _ = s*(s^5) := by ring
  have hsize : b < s^5 := (Nat.mul_lt_mul_left hspos).mp hlt
  refine ⟨hb, hsize, cardFactors_le_four_of_rough hs.one_le hb hsize hrough, ?_⟩
  intro q hq hqb
  exact normalized_prime_log_gt_fifth hb hsize (hrough q hq hqb)


end MobiusRoughQuotientSupport



/-! Exact finite reduction for the frozen least-factor-strip statement.
The analytic weight estimate and the arithmetic majorant are explicit hypotheses.
No asymptotic prime-counting assertion is assumed implicitly. -/

open scoped BigOperators

namespace MobiusWeightedFiberReduction

def centralPrimes (N : ℕ) : Finset ℕ :=
  ((Finset.range N).filter Nat.Prime).filter
    (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)

def layers (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)

def fiber (N s : ℕ) : Finset ℕ :=
  (centralPrimes N).filter (fun p => (N-p).minFac = s)

def activeFiber (N s : ℕ) : Finset ℕ :=
  (fiber N s).filter (fun p => ArithmeticFunction.moebius (N-p) ≠ 0)

noncomputable def signedLayer (N s : ℕ) : ℝ :=
  -(∑ p ∈ fiber N s, (ArithmeticFunction.moebius (N-p) : ℝ))

noncomputable def weightLayer (W : ℕ → ℝ) (N s : ℕ) : ℝ :=
  ∑ p ∈ activeFiber N s, W ((N-p)/s)

def roughMass (N : ℕ) : ℕ :=
  ((centralPrimes N).filter (fun p => N < (N-p).minFac^5)).card

theorem sum_positive_parts_le_iff {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (T : ι → ℝ) (B : ℝ) :
    (∑ s ∈ F, max 0 (T s)) ≤ B ↔
      ∀ E : Finset ι, E ⊆ F → (∑ s ∈ E, T s) ≤ B := by
  classical
  constructor
  · intro h E hEF
    calc
      (∑ s ∈ E, T s) ≤ ∑ s ∈ E, max 0 (T s) :=
        Finset.sum_le_sum (fun s _ => le_max_right _ _)
      _ ≤ ∑ s ∈ F, max 0 (T s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hEF (by intros; positivity)
      _ ≤ B := h
  · intro h
    have heq : (∑ s ∈ F.filter (fun s => 0 < T s), T s) =
        ∑ s ∈ F, max 0 (T s) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases ht : 0 < T s
      · simp [ht, max_eq_right (le_of_lt ht)]
      · simp [ht, max_eq_left (le_of_not_gt ht)]
    rw [← heq]
    exact h _ (Finset.filter_subset _ _)

theorem fiber_factor {N s p : ℕ} (hp : p ∈ fiber N s) :
    N-p = s*((N-p)/s) := by
  have hfac := (Finset.mem_filter.mp hp).2
  have hd : s ∣ N-p := by
    rw [← hfac]
    exact Nat.minFac_dvd _
  exact (Nat.mul_div_cancel' hd).symm

theorem active_sign {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ activeFiber N s) :
    -(ArithmeticFunction.moebius (N-p) : ℝ) =
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) := by
  have hsPrime : s.Prime := (Finset.mem_filter.mp hs).2.1
  obtain ⟨hpf, hmu⟩ := Finset.mem_filter.mp hp
  have hprod := fiber_factor hpf
  have hsf : Squarefree (s*((N-p)/s)) := by
    rw [← hprod]
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
  have hnd : ¬ s ∣ (N-p)/s := by
    intro hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf) s hsPrime
      (Nat.mul_dvd_mul_left s hd)
  have hsign : ArithmeticFunction.moebius (s*((N-p)/s)) =
      -ArithmeticFunction.moebius ((N-p)/s) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hsPrime.coprime_iff_not_dvd.mpr hnd),
      ArithmeticFunction.moebius_apply_prime hsPrime]
    ring
  rw [← hprod] at hsign
  rw [hsign]
  simp

theorem signedLayer_eq_active {N s : ℕ} (hs : s ∈ layers N) :
    signedLayer N s = ∑ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) := by
  have hfilter : (∑ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius (N-p) : ℝ)) =
      ∑ p ∈ fiber N s, (ArithmeticFunction.moebius (N-p) : ℝ) := by
    dsimp [activeFiber]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : ArithmeticFunction.moebius (N-p) = 0 <;> simp [h]
  unfold signedLayer
  rw [← hfilter, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun p hp => active_sign hs hp)

theorem signedLayer_le_weight (W : ℕ → ℝ) {N s : ℕ}
    (hs : s ∈ layers N)
    (hmajor : ∀ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) ≤ W ((N-p)/s)) :
    signedLayer N s ≤ weightLayer W N s := by
  rw [signedLayer_eq_active hs]
  exact Finset.sum_le_sum hmajor

theorem frozen_loss_le_of_weight_average (W : ℕ → ℝ) (N : ℕ)
    (hmajor : ∀ s ∈ layers N, ∀ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) ≤ W ((N-p)/s))
    (haverage : ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, weightLayer W N s) ≤ (roughMass N : ℝ)/6) :
    (∑ s ∈ layers N, max 0 (signedLayer N s)) ≤ (roughMass N : ℝ)/6 := by
  apply (sum_positive_parts_le_iff _ _ _).mpr
  intro E hEF
  calc
    (∑ s ∈ E, signedLayer N s) ≤ ∑ s ∈ E, weightLayer W N s := by
      apply Finset.sum_le_sum
      intro s hs
      exact signedLayer_le_weight W (hEF hs) (hmajor s (hEF hs))
    _ ≤ (roughMass N : ℝ)/6 := haverage E hEF

theorem frozen_statement_of_eventual_weight_average (W : ℕ → ℝ)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀)
    (hmajor : ∀ N ≥ N₀, Even N → ∀ s ∈ layers N, ∀ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) ≤ W ((N-p)/s))
    (haverage : ∀ N ≥ N₀, Even N → ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, weightLayer W N s) ≤ (roughMass N : ℝ)/6) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N ≥ N₁, Even N →
      let P := (Finset.range N).filter Nat.Prime
      let I := P.filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
      let M := (I.filter (fun p => N < (N-p).minFac^5)).card
      let F := (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)
      (∑ s ∈ F, max 0 (-(∑ p ∈ I.filter (fun p => (N-p).minFac = s),
        (ArithmeticFunction.moebius (N-p) : ℝ)))) ≤ (M : ℝ)/6 := by
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN heven
  exact frozen_loss_le_of_weight_average W N (hmajor N hN heven)
    (haverage N hN heven)


end MobiusWeightedFiberReduction

/-! Strict support integration. Assumes the majorant, rough quotient support,
and finite weighted-fiber reduction are already loaded. -/

open scoped BigOperators

namespace MobiusStrictSupport

open MobiusWeightedFiberReduction
open MobiusRefinedWeightBridgeAudit

def strictFiber (N s : ℕ) : Finset ℕ :=
  (fiber N s).filter (fun p => ¬ s ∣ (N-p)/s)

noncomputable def strictWeightLayer (N s : ℕ) : ℝ :=
  ∑ p ∈ strictFiber N s, arithmeticWeight ((N-p)/s)

theorem rough_quotient_of_not_dvd {s b : ℕ}
    (hfac : (s*b).minFac = s) (hnot : ¬ s ∣ b) :
    ∀ q, q.Prime → q ∣ b → s < q := by
  intro q hq hqd
  have hle : s ≤ q := by
    rw [← hfac]
    exact Nat.minFac_le_of_dvd hq.two_le (dvd_mul_of_dvd_right hqd s)
  have hne : s ≠ q := by
    intro he
    exact hnot (by simpa [he] using hqd)
  omega

theorem frozen_strict_quotient_support {N s p b : ℕ}
    (hs : s.Prime) (hN : N < s^6) (hNs : s^5 ≤ N)
    (hp : 0 < p) (hpN : p < N) (hcentral : 3*p < 2*N)
    (hfac : (N-p).minFac = s) (hprod : N-p = s*b)
    (hnot : ¬ s ∣ b) :
    1 < b ∧ b < s^5 ∧ (∀ q, q.Prime → q ∣ b → s < q) ∧
    (1 ≤ ArithmeticFunction.cardFactors b ∧ ArithmeticFunction.cardFactors b ≤ 4) ∧
    (∀ q, q.Prime → q ∣ b →
      (1/5 : ℝ) < Real.log (q : ℝ) / Real.log (b : ℝ)) := by
  have hspos := hs.pos
  have hrough : ∀ q, q.Prime → q ∣ b → s < q := by
    apply rough_quotient_of_not_dvd _ hnot
    simpa [← hprod] using hfac
  have hthree : 3*s ≤ s^5 := by
    have hfour : 3 ≤ s^4 := by
      have hpow := Nat.pow_le_pow_left hs.two_le 4
      norm_num at hpow
      omega
    calc
      3*s ≤ s^4*s := Nat.mul_le_mul_right s hfour
      _ = s^5 := by ring
  have hb : 1 < b := by
    by_contra h
    have hle : b ≤ 1 := by omega
    have hqle : N-p ≤ s := by nlinarith [Nat.mul_le_mul_left s hle]
    have hwindow : N < 3*(N-p) := by omega
    omega
  have hlt : s*b < s*(s^5) := by
    have hsub : N-p < N := by omega
    calc
      s*b = N-p := hprod.symm
      _ < N := hsub
      _ < s^6 := hN
      _ = s*(s^5) := by ring
  have hsize : b < s^5 := (Nat.mul_lt_mul_left hspos).mp hlt
  refine ⟨hb, hsize, hrough,
    MobiusRoughQuotientSupport.cardFactors_le_four_of_rough hs.one_le hb hsize hrough, ?_⟩
  intro q hq hqb
  exact MobiusRoughQuotientSupport.normalized_prime_log_gt_fifth hb hsize
    (hrough q hq hqb)

theorem strictFiber_support {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ strictFiber N s) :
    let b := (N-p)/s
    1 < b ∧ b < s^5 ∧ (∀ q, q.Prime → q ∣ b → s < q) ∧
    (1 ≤ ArithmeticFunction.cardFactors b ∧ ArithmeticFunction.cardFactors b ≤ 4) ∧
    (∀ q, q.Prime → q ∣ b →
      (1/5 : ℝ) < Real.log (q : ℝ) / Real.log (b : ℝ)) := by
  obtain ⟨hpf, hnot⟩ := Finset.mem_filter.mp hp
  obtain ⟨hcentral, hfac⟩ := Finset.mem_filter.mp hpf
  obtain ⟨hprimeRange, hwindow⟩ := Finset.mem_filter.mp hcentral
  obtain ⟨hprange, hpprime⟩ := Finset.mem_filter.mp hprimeRange
  have hsl := (Finset.mem_filter.mp hs).2
  exact frozen_strict_quotient_support hsl.1 hsl.2.1 hsl.2.2 hpprime.pos
    (Finset.mem_range.mp hprange) hwindow.2.1 hfac (fiber_factor hpf) hnot

theorem strict_sign {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ strictFiber N s) :
    -(ArithmeticFunction.moebius (N-p) : ℝ) =
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) := by
  have hsPrime : s.Prime := (Finset.mem_filter.mp hs).2.1
  obtain ⟨hpf, hnot⟩ := Finset.mem_filter.mp hp
  have hprod := fiber_factor hpf
  have hsign : ArithmeticFunction.moebius (s*((N-p)/s)) =
      -ArithmeticFunction.moebius ((N-p)/s) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hsPrime.coprime_iff_not_dvd.mpr hnot),
      ArithmeticFunction.moebius_apply_prime hsPrime]
    ring
  rw [← hprod] at hsign
  rw [hsign]
  simp

theorem fiber_repeated_factor_mu_zero {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) (hdiv : s ∣ (N-p)/s) :
    ArithmeticFunction.moebius (N-p) = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsf
  have hsPrime : s.Prime := (Finset.mem_filter.mp hs).2.1
  have hsqdiv : s*s ∣ N-p := by
    rw [fiber_factor hp]
    exact Nat.mul_dvd_mul_left s hdiv
  exact (Nat.squarefree_iff_prime_squarefree.mp hsf) s hsPrime hsqdiv

theorem signedLayer_eq_strict {N s : ℕ} (hs : s ∈ layers N) :
    signedLayer N s = ∑ p ∈ strictFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) := by
  have hfilter : (∑ p ∈ strictFiber N s,
      (ArithmeticFunction.moebius (N-p) : ℝ)) =
      ∑ p ∈ fiber N s, (ArithmeticFunction.moebius (N-p) : ℝ) := by
    dsimp [strictFiber]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hnot : ¬ s ∣ (N-p)/s
    · simp [hnot]
    · have hdiv : s ∣ (N-p)/s := not_not.mp hnot
      simp [hnot, fiber_repeated_factor_mu_zero hs hp hdiv]
  unfold signedLayer
  rw [← hfilter, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun p hp => strict_sign hs hp)

theorem strict_arithmetic_majorant {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ strictFiber N s) :
    (ArithmeticFunction.moebius ((N-p)/s) : ℝ) ≤
      arithmeticWeight ((N-p)/s) := by
  obtain ⟨hb, hsize, hrough, hbudget, hlogs⟩ := strictFiber_support hs hp
  apply MobiusRefinedWeightMajorant.arithmeticWeight_majorant _ hb hbudget.2
  intro q hq
  exact le_of_lt (hlogs q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq))

theorem signedLayer_le_strictWeight {N s : ℕ} (hs : s ∈ layers N) :
    signedLayer N s ≤ strictWeightLayer N s := by
  rw [signedLayer_eq_strict hs]
  exact Finset.sum_le_sum (fun p hp => strict_arithmetic_majorant hs hp)

theorem frozen_loss_le_of_strict_weight_average (N : ℕ)
    (haverage : ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, strictWeightLayer N s) ≤ (roughMass N : ℝ)/6) :
    (∑ s ∈ layers N, max 0 (signedLayer N s)) ≤ (roughMass N : ℝ)/6 := by
  apply (sum_positive_parts_le_iff _ _ _).mpr
  intro E hEF
  calc
    (∑ s ∈ E, signedLayer N s) ≤ ∑ s ∈ E, strictWeightLayer N s := by
      apply Finset.sum_le_sum
      intro s hs
      exact signedLayer_le_strictWeight (hEF hs)
    _ ≤ (roughMass N : ℝ)/6 := haverage E hEF

theorem frozen_statement_of_eventual_strict_weight_average
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀)
    (haverage : ∀ N ≥ N₀, Even N → ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, strictWeightLayer N s) ≤ (roughMass N : ℝ)/6) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N ≥ N₁, Even N →
      let P := (Finset.range N).filter Nat.Prime
      let I := P.filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
      let M := (I.filter (fun p => N < (N-p).minFac^5)).card
      let F := (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)
      (∑ s ∈ F, max 0 (-(∑ p ∈ I.filter (fun p => (N-p).minFac = s),
        (ArithmeticFunction.moebius (N-p) : ℝ)))) ≤ (M : ℝ)/6 := by
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN heven
  exact frozen_loss_le_of_strict_weight_average N (haverage N hN heven)


end MobiusStrictSupport

namespace MobiusFrozenCoprimality
open MobiusWeightedFiberReduction

theorem central_prime_not_dvd {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) : ¬ p ∣ N := by
  obtain ⟨hpc,hfac⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpr,hcentral⟩ := Finset.mem_filter.mp hpc
  obtain ⟨hpN,hprime⟩ := Finset.mem_filter.mp hpr
  have hpNlt : p < N := Finset.mem_range.mp hpN
  have hp0 := hprime.pos
  have hsp := (Finset.mem_filter.mp hs).2.1
  have hsN := (Finset.mem_filter.mp hs).2.2.2
  intro hd
  obtain ⟨k,hk⟩ := hd
  have hk2 : k = 2 := by
    have hkhi : k < 3 := by nlinarith [hcentral.1]
    have hklo : 1 < k := by nlinarith
    omega
  have hN2 : N = 2*p := by nlinarith [hk]
  have hsub : N-p = p := by omega
  have hse : s = p := by simpa [hsub, hprime.minFac_eq] using hfac.symm
  have hlarge : 2*p < p^5 := by
    have hfour : 2 < p^4 := by
      have h := Nat.pow_le_pow_left hprime.two_le 4
      norm_num at h
      omega
    calc
      2*p < p^4*p := Nat.mul_lt_mul_of_pos_right hfour hp0
      _ = p^5 := by ring
  rw [hse,hN2] at hsN
  omega

theorem complement_coprime {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) : N.Coprime (N-p) := by
  have hpc := (Finset.mem_filter.mp hp).1
  have hpr := (Finset.mem_filter.mp hpc).1
  obtain ⟨hpN,hprime⟩ := Finset.mem_filter.mp hpr
  apply (Nat.coprime_self_sub_right (Nat.le_of_lt (Finset.mem_range.mp hpN))).2
  exact (hprime.coprime_iff_not_dvd.mpr (central_prime_not_dvd hs hp)).symm

theorem all_divisors_coprime {N s p k : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) (hk : k ∣ N-p) : N.Coprime k :=
  (complement_coprime hs hp).of_dvd_right hk

theorem divisor_modulus_coprime {N s p d : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) (hd : d ∣ (N-p)/s) : N.Coprime (s*d) := by
  apply all_divisors_coprime hs hp
  rw [fiber_factor hp]
  exact Nat.mul_dvd_mul_left s hd

end MobiusFrozenCoprimality

namespace MobiusDenominatorGeometry
open MobiusWeightedFiberReduction
noncomputable section

def layerLog (N s : ℕ) : ℝ := Real.log (N:ℝ)-Real.log (s:ℝ)
def defect (N p : ℕ) : ℝ := Real.log (N:ℝ)-Real.log ((N-p:ℕ):ℝ)
def relativeDefect (N s p : ℕ) : ℝ := defect N p / layerLog N s

theorem layer_log_bounds {N s : ℕ} (hs : s ∈ layers N) :
    0 < Real.log (N:ℝ) ∧ (4/5:ℝ)*Real.log (N:ℝ) ≤ layerLog N s ∧
      0 < layerLog N s := by
  obtain ⟨hsp,hNsix,hNs⟩ := (Finset.mem_filter.mp hs).2
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hsp.pos
  have hN1 : 1 < N := by
    have h := Nat.pow_le_pow_left hsp.two_le 5
    norm_num at h
    omega
  have hNlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hpow : (s:ℝ)^5 ≤ (N:ℝ) := by exact_mod_cast hNs
  have hlog : 5*Real.log (s:ℝ) ≤ Real.log (N:ℝ) := by
    have h := Real.log_le_log (pow_pos hsR 5) hpow
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  unfold layerLog
  exact ⟨hNlog, by linarith, by linarith⟩

theorem central_defect_bounds {N s p : ℕ} (hp : p ∈ fiber N s) :
    0 < defect N p ∧ defect N p < Real.log 3 := by
  obtain ⟨hpc,hfac⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpr,hcentral⟩ := Finset.mem_filter.mp hpc
  obtain ⟨hpN,hprime⟩ := Finset.mem_filter.mp hpr
  have hpNlt := Finset.mem_range.mp hpN
  have hp0 := hprime.pos
  have hm0 : (0:ℝ) < ((N-p:ℕ):ℝ) := by exact_mod_cast (by omega : 0<N-p)
  have hmN : (((N-p:ℕ):ℝ)) < (N:ℝ) := by exact_mod_cast (by omega : N-p<N)
  have h3m : (N:ℝ) < 3*((N-p:ℕ):ℝ) := by exact_mod_cast (by omega : N<3*(N-p))
  have hlog1 := Real.log_lt_log hm0 hmN
  have hlog2 := Real.log_lt_log (lt_trans hm0 hmN) h3m
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) (ne_of_gt hm0)] at hlog2
  unfold defect
  constructor <;> linarith

theorem quotient_log_eq {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) (hb : 1 < (N-p)/s) :
    Real.log ((((N-p)/s:ℕ):ℝ)) = layerLog N s - defect N p := by
  have hspos : (0:ℝ)<s := by exact_mod_cast ((Finset.mem_filter.mp hs).2.1.pos)
  have hbpos : (0:ℝ)<(((N-p)/s:ℕ):ℝ) := by exact_mod_cast (by omega : 0<(N-p)/s)
  have hprodR : (((N-p:ℕ):ℝ)) = (s:ℝ)*(((N-p)/s:ℕ):ℝ) := by
    exact_mod_cast (fiber_factor hp)
  have hlog : Real.log (((N-p:ℕ):ℝ)) =
      Real.log (s:ℝ)+Real.log ((((N-p)/s:ℕ):ℝ)) := by
    rw [hprodR, Real.log_mul (ne_of_gt hspos) (ne_of_gt hbpos)]
  unfold layerLog defect
  linarith

theorem relative_defect_bounds {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) (hb : 1 < (N-p)/s) :
    0 < relativeDefect N s p ∧ relativeDefect N s p < 1 ∧
    relativeDefect N s p ≤ 5*Real.log 3/(4*Real.log (N:ℝ)) := by
  obtain ⟨hNlog,hLlow,hLpos⟩ := layer_log_bounds hs
  obtain ⟨hzpos,hzhi⟩ := central_defect_bounds hp
  have hbLog : 0 < Real.log ((((N-p)/s:ℕ):ℝ)) := Real.log_pos (by exact_mod_cast hb)
  have hqlog := quotient_log_eq hs hp hb
  have hu0 : 0 < relativeDefect N s p := div_pos hzpos hLpos
  have hu1 : relativeDefect N s p < 1 := by
    apply (div_lt_one hLpos).2
    linarith
  have huL : relativeDefect N s p * layerLog N s = defect N p := by
    unfold relativeDefect
    exact div_mul_cancel₀ _ (ne_of_gt hLpos)
  have hmul := mul_le_mul_of_nonneg_left hLlow (le_of_lt hu0)
  refine ⟨hu0,hu1,?_⟩
  apply (le_div_iff₀ (by positivity : (0:ℝ)<4*Real.log (N:ℝ))).2
  nlinarith

theorem normalized_log_ratio {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) (hb : 1 < (N-p)/s) :
    Real.log ((((N-p)/s:ℕ):ℝ)) / layerLog N s = 1-relativeDefect N s p := by
  rw [quotient_log_eq hs hp hb]
  unfold relativeDefect
  rw [sub_div, div_self (ne_of_gt (layer_log_bounds hs).2.2)]

end
end MobiusDenominatorGeometry


namespace MobiusWeightedFiberReduction
/-! The only input is the exact least-factor label in `fiber`.
No primality-distribution, parity, asymptotic, or coprimality hypothesis is used. -/

/-- The support over an arbitrary finite set of layer labels. -/
def supportOn (N : ℕ) (E : Finset ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  E.sigma (fun s => fiber N s)

/-- The requested total support of the frozen least-factor strip. -/
def fiberSupport (N : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (layers N).sigma (fun s => fiber N s)

theorem fiberSupport_eq_supportOn (N : ℕ) :
    fiberSupport N = supportOn N (layers N) := rfl

/-- Different layer labels cannot share a prime: each is the same `minFac`. -/
theorem supportOn_snd_injOn (N : ℕ) (E : Finset ℕ) :
    Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => x.2) (supportOn N E : Set _) := by
  rintro ⟨s, p⟩ hx ⟨t, q⟩ hy hpq
  have hp : p ∈ fiber N s := (Finset.mem_sigma.mp hx).2
  have hq : q ∈ fiber N t := (Finset.mem_sigma.mp hy).2
  have hps : (N-p).minFac = s := (Finset.mem_filter.mp hp).2
  have hqt : (N-q).minFac = t := (Finset.mem_filter.mp hq).2
  dsimp at hpq
  subst q
  have hst : s = t := hps.symm.trans hqt
  exact congrArg (fun a : ℕ => (⟨a, p⟩ : Σ _ : ℕ, ℕ)) hst

theorem fiberSupport_snd_injOn (N : ℕ) :
    Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => x.2) (fiberSupport N : Set _) :=
  supportOn_snd_injOn N (layers N)

theorem supportOn_card_le_centralPrimes (N : ℕ) (E : Finset ℕ) :
    (supportOn N E).card ≤ (centralPrimes N).card := by
  apply Finset.card_le_card_of_injOn (fun x : (Σ _ : ℕ, ℕ) => x.2)
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
  · exact supportOn_snd_injOn N E

theorem centralPrimes_card_le (N : ℕ) :
    (centralPrimes N).card ≤ N := by
  calc
    (centralPrimes N).card ≤ (Finset.range N).card := by
      apply Finset.card_le_card
      intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    _ = N := Finset.card_range N

theorem supportOn_card_le (N : ℕ) (E : Finset ℕ) :
    (supportOn N E).card ≤ N :=
  (supportOn_card_le_centralPrimes N E).trans (centralPrimes_card_le N)

theorem sum_fiber_card_le_centralPrimes (N : ℕ) (E : Finset ℕ) :
    (∑ s ∈ E, (fiber N s).card) ≤ (centralPrimes N).card := by
  simpa only [supportOn, Finset.card_sigma] using supportOn_card_le_centralPrimes N E

theorem sum_fiber_card_le (N : ℕ) (E : Finset ℕ) :
    (∑ s ∈ E, (fiber N s).card) ≤ N :=
  (sum_fiber_card_le_centralPrimes N E).trans (centralPrimes_card_le N)

/-- A selected-layer version with the hypothesis used by the main reduction.
The more general theorem above does not need `E ⊆ layers N`. -/
theorem selected_sum_fiber_card_le (N : ℕ) (E : Finset ℕ)
    (_hE : E ⊆ layers N) : (∑ s ∈ E, (fiber N s).card) ≤ N :=
  sum_fiber_card_le N E

theorem fiberSupport_card_eq_sum (N : ℕ) :
    (fiberSupport N).card = ∑ s ∈ layers N, (fiber N s).card := by
  exact Finset.card_sigma _ _

theorem fiberSupport_card_le_centralPrimes (N : ℕ) :
    (fiberSupport N).card ≤ (centralPrimes N).card :=
  supportOn_card_le_centralPrimes N (layers N)

theorem sum_layers_fiber_card_le (N : ℕ) :
    (∑ s ∈ layers N, (fiber N s).card) ≤ N :=
  sum_fiber_card_le N (layers N)

/-- Any further restriction of each fiber inherits the same global budget. -/
theorem sum_subfiber_card_le_centralPrimes (N : ℕ) (E : Finset ℕ)
    (G : ℕ → Finset ℕ) (hG : ∀ s ∈ E, G s ⊆ fiber N s) :
    (∑ s ∈ E, (G s).card) ≤ (centralPrimes N).card := by
  calc
    (∑ s ∈ E, (G s).card) ≤ ∑ s ∈ E, (fiber N s).card := by
      exact Finset.sum_le_sum (fun s hs => Finset.card_le_card (hG s hs))
    _ ≤ (centralPrimes N).card := sum_fiber_card_le_centralPrimes N E

theorem sum_subfiber_card_le (N : ℕ) (E : Finset ℕ)
    (G : ℕ → Finset ℕ) (hG : ∀ s ∈ E, G s ⊆ fiber N s) :
    (∑ s ∈ E, (G s).card) ≤ N :=
  (sum_subfiber_card_le_centralPrimes N E G hG).trans (centralPrimes_card_le N)

theorem sum_activeFiber_card_le_centralPrimes (N : ℕ) (E : Finset ℕ) :
    (∑ s ∈ E, (activeFiber N s).card) ≤ (centralPrimes N).card := by
  apply sum_subfiber_card_le_centralPrimes N E (activeFiber N)
  intro s _
  exact Finset.filter_subset _ _

theorem sum_activeFiber_card_le (N : ℕ) (E : Finset ℕ) :
    (∑ s ∈ E, (activeFiber N s).card) ≤ N :=
  (sum_activeFiber_card_le_centralPrimes N E).trans (centralPrimes_card_le N)

/-- In particular, arbitrary strict predicates can be imposed on active support. -/
theorem sum_filtered_activeFiber_card_le (N : ℕ) (E : Finset ℕ)
    (Q : ℕ → ℕ → Prop) [∀ s, DecidablePred (Q s)] :
    (∑ s ∈ E, ((activeFiber N s).filter (Q s)).card) ≤ N := by
  apply sum_subfiber_card_le N E (fun s => (activeFiber N s).filter (Q s))
  intro s _
  exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

/-- The exact finite error budget needed for uniform per-term denominator errors. -/
theorem sum_subfiber_abs_error_le (N : ℕ) (E : Finset ℕ)
    (G : ℕ → Finset ℕ) (hG : ∀ s ∈ E, G s ⊆ fiber N s)
    (err : ℕ → ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ s ∈ E, ∀ p ∈ G s, |err s p| ≤ ε) :
    (∑ s ∈ E, ∑ p ∈ G s, |err s p|) ≤ (N : ℝ) * ε := by
  calc
    (∑ s ∈ E, ∑ p ∈ G s, |err s p|)
        ≤ ∑ s ∈ E, ∑ _p ∈ G s, ε := by
      exact Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (fun p hp => herr s hs p hp))
    _ = (∑ s ∈ E, ((G s).card : ℝ)) * ε := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ (N : ℝ) * ε := by
      apply mul_le_mul_of_nonneg_right _ hε
      exact_mod_cast sum_subfiber_card_le N E G hG

/-- Signed errors are also bounded without cancelling different layers. -/
theorem abs_sum_subfiber_error_le (N : ℕ) (E : Finset ℕ)
    (G : ℕ → Finset ℕ) (hG : ∀ s ∈ E, G s ⊆ fiber N s)
    (err : ℕ → ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ s ∈ E, ∀ p ∈ G s, |err s p| ≤ ε) :
    |∑ s ∈ E, ∑ p ∈ G s, err s p| ≤ (N : ℝ) * ε := by
  calc
    |∑ s ∈ E, ∑ p ∈ G s, err s p| ≤ ∑ s ∈ E, |∑ p ∈ G s, err s p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ E, ∑ p ∈ G s, |err s p| := by
      exact Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (N : ℝ) * ε := sum_subfiber_abs_error_le N E G hG err ε hε herr


end MobiusWeightedFiberReduction


namespace MobiusGlobalQuadraticReduction
noncomputable section
open MobiusWeightedFiberReduction MobiusStrictSupport
open MobiusRefinedWeightBridgeAudit MobiusGeneralizedMangoldt MobiusDenominatorGeometry

def errorScale (N : ℕ) : ℝ :=
  (17305/48:ℝ) * (5*Real.log 3/(4*Real.log (N:ℝ)))^3

def globalError (N : ℕ) : ℝ := (N:ℝ)*errorScale N

def correctedWeightLayer (N s : ℕ) : ℝ :=
  ∑ p ∈ strictFiber N s,
    quadraticWeight ((N-p)/s) (layerLog N s) (relativeDefect N s p)

theorem strict_pointwise_error {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ strictFiber N s) :
    |arithmeticWeight ((N-p)/s) -
      quadraticWeight ((N-p)/s) (layerLog N s) (relativeDefect N s p)| ≤ errorScale N := by
  have hb : 1 < (N-p)/s := (strictFiber_support hs hp).1
  have hpf : p ∈ fiber N s := (Finset.mem_filter.mp hp).1
  obtain ⟨hNlog,hLlow,hLpos⟩ := layer_log_bounds hs
  obtain ⟨hu0,hu1,huB⟩ := relative_defect_bounds hs hpf hb
  have hscale : Real.log ((((N-p)/s:ℕ):ℝ)) =
      (1-relativeDefect N s p)*layerLog N s := by
    have h := normalized_log_ratio hs hpf hb
    exact (div_eq_iff (ne_of_gt hLpos)).mp h
  have herr := arithmeticWeight_quadratic_error ((N-p)/s) hb
    (layerLog N s) (relativeDefect N s p) (ne_of_gt hLpos) hscale hu0.le hu1.le
  have hu3 : 0 ≤ (relativeDefect N s p)^3 := pow_nonneg hu0.le 3
  have hu3B : (relativeDefect N s p)^3 ≤
      (5*Real.log 3/(4*Real.log (N:ℝ)))^3 := pow_le_pow_left₀ hu0.le huB 3
  have hconst : (20091/64:ℝ) ≤ (17305/48:ℝ) := by norm_num
  apply abs_le.mpr
  unfold errorScale
  constructor
  · have hc := mul_le_mul_of_nonneg_right hconst hu3
    have hm := mul_le_mul_of_nonneg_left hu3B (by norm_num : (0:ℝ) ≤ 17305/48)
    linarith [herr.1]
  · exact herr.2.trans (mul_le_mul_of_nonneg_left hu3B (by norm_num))

theorem errorScale_nonneg_of_layer {N s : ℕ} (hs : s ∈ layers N) :
    0 ≤ errorScale N := by
  have hNlog := (layer_log_bounds hs).1
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold errorScale
  positivity

theorem strict_total_quadratic_error (N : ℕ) (E : Finset ℕ) (hE : E ⊆ layers N) :
    |(∑ s ∈ E, strictWeightLayer N s) -
      (∑ s ∈ E, correctedWeightLayer N s)| ≤ globalError N := by
  by_cases hNE : E.Nonempty
  · obtain ⟨s,hs⟩ := hNE
    have hε := errorScale_nonneg_of_layer (hE hs)
    have h := abs_sum_subfiber_error_le N E (strictFiber N)
      (by intro t ht; exact Finset.filter_subset _ _)
      (fun t p => arithmeticWeight ((N-p)/t) -
        quadraticWeight ((N-p)/t) (layerLog N t) (relativeDefect N t p))
      (errorScale N) hε (by intro t ht p hp; exact strict_pointwise_error (hE ht) hp)
    simpa only [strictWeightLayer, correctedWeightLayer, Finset.sum_sub_distrib, globalError] using h
  · have hEempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNE
    subst E
    have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg N
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    simp only [Finset.sum_empty, sub_self, abs_zero]
    unfold globalError errorScale
    positivity

theorem frozen_loss_of_corrected_average (N : ℕ)
    (haverage : ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, correctedWeightLayer N s) ≤ (roughMass N:ℝ)/6 - globalError N) :
    (∑ s ∈ layers N, max 0 (signedLayer N s)) ≤ (roughMass N:ℝ)/6 := by
  apply frozen_loss_le_of_strict_weight_average N
  intro E hE
  have herror := (abs_le.mp (strict_total_quadratic_error N E hE)).2
  have havg := haverage E hE
  linarith

theorem globalError_eq_explicit (N : ℕ) :
    globalError N = ((17305/48:ℝ)*(5*Real.log 3/4)^3)*(N:ℝ)/Real.log (N:ℝ)^3 := by
  unfold globalError errorScale
  ring

def denominatorConstant : ℝ := (17305/48:ℝ)*(5*Real.log 3/4)^3

/-- Explicit absorption of the cubic denominator error by a fixed mass margin. -/
theorem globalError_le_margin (N : ℕ) (c δ : ℝ)
    (hlog : 0 < Real.log (N:ℝ)) (hδ : 0 ≤ δ)
    (hmass : c*(N:ℝ)/Real.log (N:ℝ)^2 ≤ (roughMass N:ℝ))
    (hthreshold : denominatorConstant ≤ δ*c*Real.log (N:ℝ)) :
    globalError N ≤ δ*(roughMass N:ℝ) := by
  rw [globalError_eq_explicit]
  change denominatorConstant*(N:ℝ)/Real.log (N:ℝ)^3 ≤ _
  calc
    denominatorConstant*(N:ℝ)/Real.log (N:ℝ)^3 ≤
        (δ*c*Real.log (N:ℝ))*(N:ℝ)/Real.log (N:ℝ)^3 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg N))
        (pow_nonneg hlog.le 3)
    _ = δ*(c*(N:ℝ)/Real.log (N:ℝ)^2) := by
      field_simp [ne_of_gt hlog]
      <;> ring
    _ ≤ δ*(roughMass N:ℝ) := mul_le_mul_of_nonneg_left hmass hδ

theorem frozen_loss_of_fixed_margin (N : ℕ) (c δ : ℝ)
    (hlog : 0 < Real.log (N:ℝ)) (hδ : 0 ≤ δ)
    (hmass : c*(N:ℝ)/Real.log (N:ℝ)^2 ≤ (roughMass N:ℝ))
    (hthreshold : denominatorConstant ≤ δ*c*Real.log (N:ℝ))
    (haverage : ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, correctedWeightLayer N s) ≤ (1/6-δ)*(roughMass N:ℝ)) :
    (∑ s ∈ layers N, max 0 (signedLayer N s)) ≤ (roughMass N:ℝ)/6 := by
  apply frozen_loss_of_corrected_average N
  intro E hE
  have he := globalError_le_margin N c δ hlog hδ hmass hthreshold
  have ha := haverage E hE
  nlinarith

theorem frozen_statement_of_eventual_corrected_average
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀)
    (haverage : ∀ N ≥ N₀, Even N → ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, correctedWeightLayer N s) ≤ (roughMass N:ℝ)/6-globalError N) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N ≥ N₁, Even N →
      let P := (Finset.range N).filter Nat.Prime
      let I := P.filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
      let M := (I.filter (fun p => N < (N-p).minFac^5)).card
      let F := (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)
      (∑ s ∈ F, max 0 (-(∑ p ∈ I.filter (fun p => (N-p).minFac = s),
        (ArithmeticFunction.moebius (N-p):ℝ)))) ≤ (M:ℝ)/6 := by
  refine ⟨N₀,hN₀,?_⟩
  intro N hN heven
  exact frozen_loss_of_corrected_average N (haverage N hN heven)

end
end MobiusGlobalQuadraticReduction


import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.CutInvariance

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### Binomial -/
section PortBinomial
/-! The binomial convolution and polynomial used in Appendix A. -/


namespace AsymptoticSierksma

open Finset Polynomial

/-- Split a subset at its `(k+1)`st element.  This is the ordinary natural-number
identity underlying the residue-slice calculation, with no primality hypothesis. -/
theorem binomial_slice_nat (t k l : ℕ) :
    ∑ x ∈ range t, x.choose k * (t - 1 - x).choose l = t.choose (k + l + 1) := by
  induction t generalizing k l with
  | zero => simp
  | succ t ih =>
    cases l with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
      rw [sum_range_succ]
      have h : ∑ x ∈ range t, x.choose k = t.choose (k + 1) := by
        simpa using ih k 0
      rw [h]
      simpa [Nat.add_comm] using (Nat.choose_succ_succ t k).symm
    | succ l =>
      rw [sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have split : ∀ x ∈ range t,
          x.choose k * (t - x).choose (l + 1) =
            x.choose k * (t - 1 - x).choose l +
              x.choose k * (t - 1 - x).choose (l + 1) := by
        intro x hx
        have hx' : x < t := mem_range.mp hx
        have ht : t - x = (t - 1 - x) + 1 := by omega
        rw [ht, Nat.choose_succ_succ, mul_add]
      rw [sum_congr rfl split, sum_add_distrib, ih, ih]
      simpa [Nat.add_assoc] using (Nat.choose_succ_succ t (k + l + 1)).symm

/-- The binomial polynomial `X(X−1)⋯(X−k+1)/k!` over `𝔽ₚ`.
Its use below is restricted to `k<p`, so the factorial denominator is nonzero. -/
noncomputable def binomialPoly (p k : ℕ) : Polynomial (ZMod p) :=
  C ((k.factorial : ZMod p)⁻¹) * descPochhammer (ZMod p) k

theorem factorial_cast_ne_zero (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, (Fact.out : p.Prime).dvd_factorial,
    not_le]
  exact hk

/-- Evaluation of the binomial polynomial agrees with the natural binomial
coefficient, including the case `m<k`. -/
theorem binomialPoly_eval_nat (p k m : ℕ) [Fact p.Prime] (hk : k < p) :
    (binomialPoly p k).eval (m : ZMod p) = (m.choose k : ZMod p) := by
  rw [binomialPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (factorial_cast_ne_zero p k hk), one_mul]

/-- The degree is the degree prescribed in the paper, with no degree reduction
modulo the relation `X^p=X`. -/
theorem binomialPoly_natDegree (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    (binomialPoly p k).natDegree = k := by
  rw [binomialPoly, natDegree_C_mul (inv_ne_zero (factorial_cast_ne_zero p k hk)),
    descPochhammer_natDegree]

theorem binomialPoly_leadingCoeff (p k : ℕ) [Fact p.Prime] :
    (binomialPoly p k).leadingCoeff = (k.factorial : ZMod p)⁻¹ := by
  rw [binomialPoly, leadingCoeff_mul, leadingCoeff_C,
    (monic_descPochhammer (ZMod p) k).leadingCoeff, mul_one]

/-- The finite residue-slice convolution, now as an equality in `𝔽ₚ`. -/
theorem binomialPoly_slice (p t k l : ℕ) [Fact p.Prime]
    (hk : k < p) (hl : l < p) (hkl : k + l + 1 < p) :
    (∑ x ∈ range t,
      (binomialPoly p k).eval (x : ZMod p) *
        (binomialPoly p l).eval ((t - 1 - x : ℕ) : ZMod p)) =
      (binomialPoly p (k + l + 1)).eval (t : ZMod p) := by
  simp_rw [binomialPoly_eval_nat p k _ hk, binomialPoly_eval_nat p l _ hl,
    binomialPoly_eval_nat p (k + l + 1) _ hkl]
  simpa only [Nat.cast_sum, Nat.cast_mul] using
    congrArg (fun n : ℕ => (n : ZMod p)) (binomial_slice_nat t k l)

/-- The same slice formula with subtraction performed in the field, as in the
test polynomial `binom X k * binom (-Y−1) l` from Appendix A. -/
theorem binomialPoly_slice_sub (p t k l : ℕ) [Fact p.Prime]
    (hk : k < p) (hl : l < p) (hkl : k + l + 1 < p) :
    (∑ x ∈ range t,
      (binomialPoly p k).eval (x : ZMod p) *
        (binomialPoly p l).eval ((t : ZMod p) - x - 1)) =
      (binomialPoly p (k + l + 1)).eval (t : ZMod p) := by
  rw [← binomialPoly_slice p t k l hk hl hkl]
  apply sum_congr rfl
  intro x hx
  have hx' : x < t := mem_range.mp hx
  have ht : (t : ZMod p) - x - 1 = ((t - 1 - x : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : x ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t),
      Nat.cast_one]
    ring
  rw [ht]

end AsymptoticSierksma
end PortBinomial

/-! ### BinomialTest -/
section PortBinomialTest
/-! The nonzero leading-coefficient test at the end of Appendix A's
fixed-polynomial argument. -/


namespace AsymptoticSierksma

open Polynomial

/-- The finite-field weighted binomial test extracts the leading coefficient
of a polynomial of degree at most `p−2`. -/
theorem weighted_binomial_sum (p : ℕ) [Fact p.Prime] (hp : 2 ≤ p)
    (R : Polynomial (ZMod p)) (hR : R.natDegree ≤ p - 2) :
    (∑ t : ZMod p, (t + 1) * R.eval t *
      (binomialPoly p (p - 2 - R.natDegree)).eval t) =
      -R.leadingCoeff * ((p - 2 - R.natDegree).factorial : ZMod p)⁻¹ := by
  have hk : p - 2 - R.natDegree < p := by omega
  have hd : R.natDegree + (binomialPoly p (p - 2 - R.natDegree)).natDegree =
      p - 2 := by rw [binomialPoly_natDegree p _ hk]; omega
  have hprod : (R * binomialPoly p (p - 2 - R.natDegree)).natDegree ≤ p - 2 := by
    calc
      _ ≤ R.natDegree + (binomialPoly p (p - 2 - R.natDegree)).natDegree :=
        natDegree_mul_le
      _ = p - 2 := hd
  calc
    _ = ∑ t : ZMod p, (t + 1) *
        (R * binomialPoly p (p - 2 - R.natDegree)).eval t := by
      simp only [eval_mul, mul_assoc]
    _ = -(R * binomialPoly p (p - 2 - R.natDegree)).coeff (p - 2) :=
      weighted_sum_eval p hp 1 _ hprod
    _ = -R.leadingCoeff * ((p - 2 - R.natDegree).factorial : ZMod p)⁻¹ := by
      have hc := coeff_mul_degree_add_degree R (binomialPoly p (p - 2 - R.natDegree))
      rw [hd] at hc
      rw [hc, binomialPoly_leadingCoeff, neg_mul]

/-- In particular the test cannot vanish on a nonzero fixed polynomial.
This is uniform in the prime and in the polynomial, not a computation for
individual sample primes. -/
theorem weighted_binomial_sum_ne_zero (p : ℕ) [Fact p.Prime] (hp : 2 ≤ p)
    (R : Polynomial (ZMod p)) (hR : R.natDegree ≤ p - 2) (hR0 : R ≠ 0) :
    (∑ t : ZMod p, (t + 1) * R.eval t *
      (binomialPoly p (p - 2 - R.natDegree)).eval t) ≠ 0 := by
  rw [weighted_binomial_sum p hp R hR]
  exact mul_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hR0))
    (inv_ne_zero (factorial_cast_ne_zero p _ (by omega)))

end AsymptoticSierksma
end PortBinomialTest

/-! ### ResidueSlice -/
section PortResidueSlice
open scoped BigOperators
namespace AsymptoticSierksma

/-- Reflection within the part of the residue interval strictly above `x`. -/
def residueReflect (p : ℕ) (x y : Fin p) (h : x.val < y.val) : Fin p :=
  ⟨p + x.val - y.val, by omega⟩

theorem residueReflect_gt (p : ℕ) (x y : Fin p) (h : x.val < y.val) :
    x.val < (residueReflect p x y h).val := by
  simp only [residueReflect]
  omega

theorem residueReflect_cast (p : ℕ) [NeZero p] (x y : Fin p) (h : x.val < y.val) :
    (x.val : ZMod p) - (residueReflect p x y h).val = (y.val : ZMod p) := by
  simp only [residueReflect]
  rw [Nat.cast_sub (by omega : y.val ≤ p + x.val), Nat.cast_add, ZMod.natCast_self]
  ring

/-- The change of variables `t = x-y` on the strict upper residue triangle.
Residues `t` are represented in `[0,p)`, and the resulting inner range is
exactly `0 ≤ x < t`. -/
theorem residue_slice_sum {K : Type*} [AddCommMonoid K] (p : ℕ) [NeZero p]
    (f : ZMod p → ZMod p → K) :
    (∑ x : Fin p, ∑ y : Fin p, if x.val < y.val then f x.val y.val else 0) =
      ∑ t : Fin p, ∑ x ∈ Finset.range t.val, f (x : ZMod p) ((x : ZMod p) - t.val) := by
  classical
  have hx (x : Fin p) :
      (∑ y : Fin p, if x.val < y.val then f x.val y.val else 0) =
        ∑ t : Fin p, if x.val < t.val then f x.val ((x.val : ZMod p) - t.val) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun y hy => residueReflect p x y (Finset.mem_filter.mp hy).2)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact residueReflect_gt p x y (Finset.mem_filter.mp hy).2
    · intro y hy z hz heq
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simp only [residueReflect] at hv
      omega
    · intro t ht
      let y := residueReflect p x t (Finset.mem_filter.mp ht).2
      have hy : x.val < y.val := residueReflect_gt p x t (Finset.mem_filter.mp ht).2
      refine ⟨y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hy, ?_⟩
      apply Fin.ext
      simp only [residueReflect, y]
      omega
    · intro y hy
      rw [residueReflect_cast]
  simp_rw [hx]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < t.val then f (x : ZMod p) ((x : ZMod p) - t.val) else 0)]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range p).filter (fun x => x < t.val) = Finset.range t.val := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]

end AsymptoticSierksma
end PortResidueSlice

/-! ### FixedTest -/
section PortFixedTest
/-! The explicit polynomial which detects a nonzero translation-fixed
element in the radical of Appendix A's pairing. -/


noncomputable section

namespace AsymptoticSierksma

open scoped BigOperators
open Polynomial Finset

/-- The product of two univariate coefficient vectors, viewed in the degree box. -/
def boxProduct (p : ℕ) (R S : Polynomial (ZMod p)) : PolyBox p :=
  fun ij => R.coeff ij.1.val * S.coeff ij.2.val

theorem eval_boxProduct (p : ℕ) [Fact p.Prime] (R S : Polynomial (ZMod p))
    (hR : R.natDegree < (p - 1) / 2) (hS : S.natDegree < (p - 1) / 2)
    (x y : ZMod p) : evalBox p (boxProduct p R S) x y = R.eval x * S.eval y := by
  have hR' : R.eval x = ∑ i : Fin ((p - 1) / 2), R.coeff i.val * x ^ i.val := by
    nth_rw 1 [← ofFn_comp_toFn_eq_id_of_natDegree_lt hR]
    rw [eval_ofFn_sum]
    rfl
  have hS' : S.eval y = ∑ j : Fin ((p - 1) / 2), S.coeff j.val * y ^ j.val := by
    nth_rw 1 [← ofFn_comp_toFn_eq_id_of_natDegree_lt hS]
    rw [eval_ofFn_sum]
    rfl
  rw [hR', hS']
  simp only [evalBox, boxProduct, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

/-- Appendix A's explicit test polynomial
`binom X (a−1) * binom (−Y−1) (a−1−j)`, represented by its coefficients. -/
def fixedTestBox (p j : ℕ) : PolyBox p :=
  boxProduct p (binomialPoly p ((p - 1) / 2 - 1))
    ((binomialPoly p ((p - 1) / 2 - 1 - j)).comp (-X - 1))

theorem eval_fixedTestBox (p j : ℕ) [Fact p.Prime] (hp : 2 < p)
    (x y : ZMod p) :
    evalBox p (fixedTestBox p j) x y =
      (binomialPoly p ((p - 1) / 2 - 1)).eval x *
        (binomialPoly p ((p - 1) / 2 - 1 - j)).eval (-y - 1) := by
  have ha : 0 < (p - 1) / 2 := by omega
  have hk : (p - 1) / 2 - 1 < p := by omega
  have hl : (p - 1) / 2 - 1 - j < p := by omega
  have hR : (binomialPoly p ((p - 1) / 2 - 1)).natDegree < (p - 1) / 2 := by
    rw [binomialPoly_natDegree p _ hk]
    omega
  have hS : ((binomialPoly p ((p - 1) / 2 - 1 - j)).comp (-X - 1)).natDegree <
      (p - 1) / 2 := by
    have hdeg : (-X - (1 : Polynomial (ZMod p))).natDegree ≤ 1 := by
      calc
        _ ≤ max (-X : Polynomial (ZMod p)).natDegree (1 : Polynomial (ZMod p)).natDegree :=
          natDegree_sub_le _ _
        _ ≤ 1 := by simp
    calc
      _ ≤ (binomialPoly p ((p - 1) / 2 - 1 - j)).natDegree *
          (-X - (1 : Polynomial (ZMod p))).natDegree := natDegree_comp_le
      _ ≤ ((p - 1) / 2 - 1 - j) * 1 := by
        rw [binomialPoly_natDegree p _ hl]
        exact Nat.mul_le_mul_left _ hdeg
      _ < (p - 1) / 2 := by omega
  rw [fixedTestBox, eval_boxProduct p _ _ hR hS, eval_comp]
  simp

/-- Restrict the ordinary polynomial to `Y=0`. -/
def rootPolynomial (p : ℕ) (P : PolyBox p) : Polynomial (ZMod p) :=
  Polynomial.ofFn ((p - 1) / 2)
    (fun i => ∑ j : Fin ((p - 1) / 2), P (i,j) * (0 : ZMod p) ^ j.val)

theorem rootPolynomial_eval (p : ℕ) [Fact p.Prime] (P : PolyBox p) (x : ZMod p) :
    (rootPolynomial p P).eval x = evalBox p P x 0 := by
  rw [rootPolynomial, eval_ofFn_sum]
  simp only [evalBox, sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

theorem rootPolynomial_natDegree (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P : PolyBox p) : (rootPolynomial p P).natDegree < (p - 1) / 2 := by
  exact ofFn_natDegree_lt (by omega) _

/-- A nonzero polynomial whose evaluations depend only on `X−Y` has a
nonzero ordinary restriction to `Y=0`. -/
theorem rootPolynomial_ne_zero_of_fixed (p : ℕ) [Fact p.Prime]
    (P : PolyBox p) (hP0 : P ≠ 0)
    (hP : ∀ x y, evalBox p P x y = evalBox p P (x-y) 0) :
    rootPolynomial p P ≠ 0 := by
  intro hR
  apply hP0
  apply evalBox_injective p
  funext x y
  change evalBox p P x y = evalBox p 0 x y
  rw [hP, ← rootPolynomial_eval, hR, eval_zero, evalBox_zero]

/-- The manuscript's test polynomial detects the leading coefficient of every
translation-fixed bounded bivariate polynomial. -/
theorem pairing_fixedTestBox (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P : PolyBox p)
    (hP : ∀ x y, evalBox p P x y = evalBox p P (x-y) 0) :
    pairing p P (fixedTestBox p (rootPolynomial p P).natDegree) =
      -(rootPolynomial p P).leadingCoeff *
        ((p - 2 - (rootPolynomial p P).natDegree).factorial : ZMod p)⁻¹ := by
  let R := rootPolynomial p P
  let j := R.natDegree
  let k := (p - 1) / 2 - 1
  let l := (p - 1) / 2 - 1 - j
  have hj : j < (p - 1) / 2 := rootPolynomial_natDegree p hp P
  have hodd : p % 2 = 1 :=
    (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have hk : k < p := by dsimp [k]; omega
  have hl : l < p := by dsimp [l]; omega
  have hkl : k + l + 1 = p - 2 - j := by dsimp [k, l]; omega
  have hklp : k + l + 1 < p := by omega
  have hjp : R.natDegree ≤ p - 2 := by dsimp [j] at hj; omega
  calc
    _ = ∑ x : Fin p, ∑ y : Fin p,
        if x.val < y.val then
          ((x.val : ZMod p) - y.val + 1) * R.eval ((x.val : ZMod p) - y.val) *
            (binomialPoly p k).eval (x.val : ZMod p) *
            (binomialPoly p l).eval (-(y.val : ZMod p) - 1)
        else 0 := by
      unfold pairing
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      split_ifs
      · rw [eval_fixedTestBox p _ hp, hP, ← rootPolynomial_eval]
        dsimp [R, j, k, l]
        ring
      · rfl
    _ = ∑ t : Fin p, ∑ x ∈ range t.val,
        ((x : ZMod p) - ((x : ZMod p) - t.val) + 1) *
          R.eval ((x : ZMod p) - ((x : ZMod p) - t.val)) *
          (binomialPoly p k).eval (x : ZMod p) *
          (binomialPoly p l).eval (-((x : ZMod p) - t.val) - 1) :=
      residue_slice_sum p (fun x y => (x-y+1) * R.eval (x-y) *
        (binomialPoly p k).eval x * (binomialPoly p l).eval (-y-1))
    _ = ∑ t : Fin p, ((t.val : ZMod p) + 1) * R.eval (t.val : ZMod p) *
        (binomialPoly p (k + l + 1)).eval (t.val : ZMod p) := by
      apply sum_congr rfl
      intro t ht
      rw [← binomialPoly_slice_sub p t.val k l hk hl hklp]
      simp only [mul_sum]
      apply sum_congr rfl
      intro x hx
      have he : (x : ZMod p) - ((x : ZMod p) - t.val) = (t.val : ZMod p) := by ring
      have he' : -((x : ZMod p) - t.val) - 1 = (t.val : ZMod p) - x - 1 := by ring
      rw [he, he']
      ring
    _ = ∑ t : ZMod p, (t + 1) * R.eval t * (binomialPoly p (p - 2 - j)).eval t := by
      rw [hkl]
      exact sum_fin_eq_sum_zmod p (fun t =>
        (t+1) * R.eval t * (binomialPoly p (p - 2 - j)).eval t)
    _ = _ := weighted_binomial_sum p (by omega) R hjp

/-- Every nonzero bounded-degree polynomial whose evaluations depend only on
`X−Y` is detected by the actual Appendix A pairing. -/
theorem fixed_pairing_test (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P : PolyBox p) (hP0 : P ≠ 0)
    (hP : ∀ x y, evalBox p P x y = evalBox p P (x-y) 0) :
    ∃ Q : PolyBox p, pairing p P Q ≠ 0 := by
  refine ⟨fixedTestBox p (rootPolynomial p P).natDegree, ?_⟩
  rw [pairing_fixedTestBox p hp P hP]
  exact mul_ne_zero
    (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr
      (rootPolynomial_ne_zero_of_fixed p P hP0 hP)))
    (inv_ne_zero (factorial_cast_ne_zero p _ (by omega)))

end AsymptoticSierksma
end
end PortFixedTest

/-! ### Nondegenerate -/
section PortNondegenerate
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual ordered-residue pairing is invariant under simultaneous translation. -/
theorem pairing_translate (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P Q : PolyBox p) :
    pairing p (translateBox p 1 P) (translateBox p 1 Q) = pairing p P Q := by
  unfold pairing
  simp_rw [eval_translateBox]
  exact pairing_cut_invariance p P Q

/-- Appendix A's fixed-degree pairing is nondegenerate for every odd prime.
The polynomials have degree less than (p−1)/2 in each variable and the
sum is exactly over ordinary residues 0 ≤ x < y < p, with weight x−y+1. -/
theorem fixed_degree_pairing_nondegenerate (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∀ P : PolyBox p, (∀ Q : PolyBox p, pairing p P Q = 0) → P = 0 := by
  apply pairing_nondegenerate_of_fixed_test p (pairing_translate p hp)
  intro P hP0 hP
  exact fixed_pairing_test p hp P hP0 (evalBox_fixed_difference p P hP)

/-- The same actual pairing, bundled as a bilinear form. -/
def pairingForm (p : ℕ) : LinearMap.BilinForm (ZMod p) (PolyBox p) where
  toFun P :=
    { toFun := pairing p P
      map_add' Q R := by
        rw [pairing_comm, pairing_add_left, pairing_comm p Q P, pairing_comm p R P]
      map_smul' c Q := by rw [pairing_comm, pairing_smul_left, pairing_comm p Q P]; rfl }
  map_add' P R := by
    apply LinearMap.ext
    intro Q
    exact pairing_add_left p P R Q
  map_smul' c P := by
    apply LinearMap.ext
    intro Q
    exact pairing_smul_left p c P Q

theorem pairingForm_nondegenerate (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (pairingForm p).Nondegenerate :=
  ⟨fixed_degree_pairing_nondegenerate p hp, fun P hP =>
    fixed_degree_pairing_nondegenerate p hp P (fun Q => by
      rw [pairing_comm]; exact hP Q)⟩

/-- The reference pairing gives an honest linear equivalence to the dual. -/
def pairingToDual (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    PolyBox p ≃ₗ[ZMod p] Module.Dual (ZMod p) (PolyBox p) :=
  (pairingForm p).toDual (pairingForm_nondegenerate p hp)

/-- The ordinary Gram matrix of the actual pairing. -/
def pairingMatrix (p : ℕ) :
    Matrix (Fin ((p-1)/2) × Fin ((p-1)/2))
      (Fin ((p-1)/2) × Fin ((p-1)/2)) (ZMod p) :=
  (pairingForm p).toMatrix'

theorem pairingMatrix_isUnit (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    IsUnit (pairingMatrix p) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr
    ((pairingForm_nondegenerate p hp).toMatrix').det_ne_zero

end AsymptoticSierksma
end
end PortNondegenerate

/-! ### PairingMatrix -/
section PortPairingMatrix
/-! The actual pairing in the ordinary monomial basis. -/


noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

/-- A coordinate basis vector evaluates to the corresponding monomial. -/
theorem evalBox_single (p : ℕ)
    (e : Fin ((p - 1) / 2) × Fin ((p - 1) / 2)) (x y : ZMod p) :
    evalBox p (Pi.single e 1) x y = x ^ e.1.val * y ^ e.2.val := by
  obtain ⟨i,j⟩ := e
  simp [evalBox, Pi.single_apply, Prod.mk.injEq, ite_and, ite_mul]

/-- Matrix entries are the paper's weighted sums of ordinary monomials. -/
theorem pairing_single_single (p : ℕ)
    (e f : Fin ((p - 1) / 2) × Fin ((p - 1) / 2)) :
    pairing p (Pi.single e 1) (Pi.single f 1) =
      ∑ x : Fin p, ∑ y : Fin p,
        if x.val < y.val then
          ((x.val : ZMod p) - y.val + 1) *
            ((x.val : ZMod p) ^ e.1.val * (y.val : ZMod p) ^ e.2.val) *
            ((x.val : ZMod p) ^ f.1.val * (y.val : ZMod p) ^ f.2.val)
        else 0 := by
  simp only [pairing, evalBox_single]

/-- The bundled Gram matrix agrees entry by entry with the explicit weighted
residue formula, so no algebraic hypothesis is hidden in the matrix definition. -/
theorem pairingMatrix_apply (p : ℕ)
    (e f : Fin ((p - 1) / 2) × Fin ((p - 1) / 2)) :
    pairingMatrix p e f =
      ∑ x : Fin p, ∑ y : Fin p,
        if x.val < y.val then
          ((x.val : ZMod p) - y.val + 1) *
            ((x.val : ZMod p) ^ e.1.val * (y.val : ZMod p) ^ e.2.val) *
            ((x.val : ZMod p) ^ f.1.val * (y.val : ZMod p) ^ f.2.val)
        else 0 := by
  rw [pairingMatrix, LinearMap.BilinForm.toMatrix'_apply]
  exact pairing_single_single p e f

end AsymptoticSierksma
end
end PortPairingMatrix

/-! ### ReferenceAssembly -/
section PortReferenceAssembly
noncomputable section
open scoped BigOperators Matrix
namespace AsymptoticSierksma

/-- Group colors into their consecutive pairs. -/
def pairWordEquiv (K : Type*) (k : ℕ) :
    (Fin k × Fin 2 → K) ≃ (Fin k → K × K) where
  toFun w i := (w (i,0), w (i,1))
  invFun w i := ![(w i.1).1, (w i.1).2] i.2
  left_inv w := by funext i; rcases i with ⟨i,j⟩; fin_cases j <;> rfl
  right_inv w := by funext i; rfl

/-- Finite distributivity over all words, including the increasing-pair filter. -/
theorem sum_increasing_words_product (p k : ℕ) [NeZero p]
    (g : Fin k → ZMod p → ZMod p → ZMod p) :
    (∑ w : Fin k × Fin 2 → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        ∏ i, g i (w (i,0)) (w (i,1)) else 0) =
      ∏ i : Fin k, ∑ x : ZMod p, ∑ y : ZMod p,
        if x.val < y.val then g i x y else 0 := by
  classical
  have hprod (w : Fin k × Fin 2 → ZMod p) :
      (if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        ∏ i, g i (w (i,0)) (w (i,1)) else 0) =
      ∏ i, if (w (i,0)).val < (w (i,1)).val then g i (w (i,0)) (w (i,1)) else 0 := by
    simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const]
  simp_rw [hprod]
  rw [Fintype.sum_equiv (pairWordEquiv (ZMod p) k)
    (fun w => ∏ i, if (w (i,0)).val < (w (i,1)).val then g i (w (i,0)) (w (i,1)) else 0)
    (fun w => ∏ i, if (w i).1.val < (w i).2.val then g i (w i).1 (w i).2 else 0)
    (fun w => rfl)]
  rw [← Fintype.prod_sum (fun (i : Fin k) (xy : ZMod p × ZMod p) =>
    if xy.1.val < xy.2.val then g i xy.1 xy.2 else 0)]
  apply Finset.prod_congr rfl
  intro i hi
  exact Fintype.sum_prod_type _

/-- The sum over increasing pairs can equivalently use field-valued colors. -/
theorem pairReferenceMatrix_field_sum (p : ℕ) [NeZero p] :
    pairReferenceMatrix p =
      ∑ x : ZMod p, ∑ y : ZMod p,
        if x.val < y.val then pairWordMatrix p x y else 0 := by
  ext e f
  simp only [pairReferenceMatrix, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]
  let g : ZMod p → ZMod p → ZMod p := fun x y =>
    if x.val < y.val then pairWordMatrix p x y e f else 0
  have h : (∑ x : Fin p, ∑ y : Fin p, g x.val y.val) = ∑ x : ZMod p, ∑ y : ZMod p, g x y := by
    rw [sum_fin_eq_sum_zmod p (fun x => ∑ y : Fin p, g x y.val)]
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_fin_eq_sum_zmod p (g x)
  convert h using 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [g, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

/-- The reference pair matrix is exactly the already-certified Gram matrix. -/
theorem pairReferenceMatrix_eq_pairingMatrix (p : ℕ) :
    pairReferenceMatrix p = pairingMatrix p := by
  ext e f
  simp only [pairReferenceMatrix, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply,
    pairWordMatrix, pairingMatrix_apply]

/-- The actual reference matrix: sum over all words increasing in every pair. -/
def wordReferenceMatrix (p k : ℕ) [NeZero p] :
    Matrix (WordExponent p k) (WordExponent p k) (ZMod p) :=
  ∑ w : Fin k × Fin 2 → ZMod p,
    if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then wordMatrix p k w else 0

/-- Factorization of the actual reference matrix in the pair monomial basis. -/
theorem wordReferenceMatrix_apply (p k : ℕ) [NeZero p] (e f : WordExponent p k) :
    wordReferenceMatrix p k e f =
      ∏ i : Fin k, pairReferenceMatrix p (e (i,0),e (i,1)) (f (i,0),f (i,1)) := by
  simp only [wordReferenceMatrix, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply,
    wordMatrix_eq_product]
  rw [sum_increasing_words_product p k (fun i x y =>
    pairWordMatrix p x y (e (i,0),e (i,1)) (f (i,0),f (i,1)))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pairReferenceMatrix_field_sum]
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]

/-- The reference is the tensor power of the pair Gram matrix, after grouping
monomial exponents into pairs. -/
theorem wordReferenceMatrix_eq_tensor (p k : ℕ) [NeZero p] :
    wordReferenceMatrix p k =
      (tensorMatrix (ι := Fin k) (pairReferenceMatrix p)).submatrix
        (pairExponentEquiv ((p-1)/2) k) (pairExponentEquiv ((p-1)/2) k) := by
  ext e f
  exact wordReferenceMatrix_apply p k e f

/-- Nonsingularity of the actual reference in every even number of variables. -/
theorem wordReferenceMatrix_isUnit (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    IsUnit (wordReferenceMatrix p k) := by
  rw [wordReferenceMatrix_eq_tensor, pairReferenceMatrix_eq_pairingMatrix]
  have hu := tensorMatrix_isUnit (ι := Fin k) (pairingMatrix p) (pairingMatrix_isUnit p hp)
  exact hu.map (Matrix.reindexRingEquiv (ZMod p) (pairExponentEquiv ((p-1)/2) k).symm).toMonoidHom

end AsymptoticSierksma
end
end PortReferenceAssembly

/-! ### ReferenceInvariant -/
section PortReferenceInvariant
noncomputable section
open scoped BigOperators Matrix
namespace AsymptoticSierksma

/-- The actual pair reference matrix is unchanged when both colors are shifted
by one. This is the cut-invariance calculation, in monomial coordinates. -/
theorem pairReferenceMatrix_shift_one (p : ℕ) [Fact p.Prime] :
    (∑ x : Fin p, ∑ y : Fin p,
      if x.val < y.val then pairWordMatrix p (x.val + 1) (y.val + 1) else 0) =
      pairReferenceMatrix p := by
  ext e f
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, pairWordMatrix,
    pairReferenceMatrix]
  have h := pairing_cut_invariance p (Pi.single e 1) (Pi.single f 1)
  simp only [pairing, evalBox_single] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  split_ifs <;> ring


/-- Reindex an increasing-pair field sum using the natural residue representatives. -/
theorem sum_increasing_pair_field_eq_fin (p : ℕ) [NeZero p]
    (g : ZMod p → ZMod p → ZMod p) :
    (∑ x : ZMod p, ∑ y : ZMod p, if x.val < y.val then g x y else 0) =
      ∑ x : Fin p, ∑ y : Fin p, if x.val < y.val then g x.val y.val else 0 := by
  let f : ZMod p → ZMod p → ZMod p := fun x y =>
    if x.val < y.val then g x y else 0
  have h : (∑ x : Fin p, ∑ y : Fin p, f x.val y.val) = ∑ x : ZMod p, ∑ y : ZMod p, f x y := by
    rw [sum_fin_eq_sum_zmod p (fun x => ∑ y : Fin p, f x y.val)]
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_fin_eq_sum_zmod p (f x)
  rw [← h]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

/-- The cut-invariance identity using field-valued colors. -/
theorem pairReferenceMatrix_shift_one_field (p : ℕ) [Fact p.Prime] :
    (∑ x : ZMod p, ∑ y : ZMod p,
      if x.val < y.val then pairWordMatrix p (x+1) (y+1) else 0) =
      pairReferenceMatrix p := by
  ext e f
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]
  rw [sum_increasing_pair_field_eq_fin p (fun x y => pairWordMatrix p (x+1) (y+1) e f)]
  simpa only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply] using
    congrArg (fun A => A e f) (pairReferenceMatrix_shift_one p)

/-- Simultaneously shifting every color preserves the actual reference sum. -/
theorem wordReferenceMatrix_shift_one (p k : ℕ) [Fact p.Prime] :
    (∑ w : Fin k × Fin 2 → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        wordMatrix p k (fun i => w i + 1) else 0) = wordReferenceMatrix p k := by
  ext e f
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, wordMatrix_eq_product]
  rw [sum_increasing_words_product p k (fun i x y =>
    pairWordMatrix p (x+1) (y+1) (e (i,0),e (i,1)) (f (i,0),f (i,1))),
    wordReferenceMatrix_apply]
  apply Finset.prod_congr rfl
  intro i hi
  simpa only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply] using
    congrArg (fun A => A (e (i,0),e (i,1)) (f (i,0),f (i,1)))
      (pairReferenceMatrix_shift_one_field p)

/-- The actual reference form is invariant under the actual polynomial
translation action; after normalization, word translation is conjugation. -/
theorem wordReferenceMatrix_invariant (p k : ℕ) [Fact p.Prime] :
    (wordTranslationMatrix p k 1).transpose * wordReferenceMatrix p k *
      wordTranslationMatrix p k 1 = wordReferenceMatrix p k := by
  calc
    _ = ∑ w : Fin k × Fin 2 → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
          wordMatrix p k (fun i => w i + 1) else 0 := by
      simp only [wordReferenceMatrix, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro w hw
      split_ifs with h
      · exact (wordMatrix_translate p k 1 w).symm
      · simp
    _ = wordReferenceMatrix p k := wordReferenceMatrix_shift_one p k

end AsymptoticSierksma
end
end PortReferenceInvariant

/-! ### FullEvaluation -/
section PortFullEvaluation
noncomputable section
open scoped BigOperators
open Fin.NatCast
namespace AsymptoticSierksma

/-- Dimension of the precise kernel/image quotient in Appendix A on the
polynomial space with two variables per pair. -/
abbrev cyclicCompressionDimension (p k : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank (ZMod p)
    (MatrixCompressionSpace p ((p-1)/2) (wordTranslationMatrix p k 1))

/-- A fixed rectangular sandwich is linear on square matrices. -/
def rectangularSandwich {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    (L : Matrix J I F) (R : Matrix I J F) : Matrix I I F →ₗ[F] Matrix J J F where
  toFun W := L * W * R
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

/-- Finite residue sums in an arbitrary additive target. -/
theorem sum_fin_eq_sum_zmod_any {R : Type*} [AddCommMonoid R]
    (p : ℕ) [NeZero p] (f : ZMod p → R) :
    (∑ i : Fin p, f (i.val : ZMod p)) = ∑ x : ZMod p, f x := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change (∑ i : Fin (n+1), f (↑i.val : Fin (n+1))) = ∑ x, f x
      simp only [Fin.cast_val_eq_self]
      rfl

/-- All algebraic assertions of cyclic evaluation, with the target dimension
equal to the actual kernel/image quotient. The two input identities say only
that A is the nonsingular invariant reference matrix. -/
theorem exists_evaluation_from_reference (p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (A : Matrix (WordExponent p k) (WordExponent p k) (ZMod p))
    (hA : IsUnit A)
    (hInv : (wordTranslationMatrix p k 1).transpose * A *
      wordTranslationMatrix p k 1 = A)
    (hRef : (∑ w : (Fin k × Fin 2) → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then wordMatrix p k w else 0) = A) :
    ∃ E : ((Fin k × Fin 2) → ZMod p) →
        Matrix (Fin (cyclicCompressionDimension p k)) (Fin (cyclicCompressionDimension p k)) (ZMod p),
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) := by
  classical
  dsimp only [cyclicCompressionDimension]
  let T := wordTranslationMatrix p k 1
  have hT : IsUnit T := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨wordTranslationMatrix p k (-1), ?_⟩
    rw [← wordTranslationMatrix_add]
    simp
  have hTi : T * T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hiT : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hTp : T ^ p = 1 := wordTranslationMatrix_one_pow_prime p k
  obtain ⟨L, R, hLR, hkill, hrank⟩ :=
    exists_matrix_cyclic_compression (F := ZMod p) (p := p) (a := (p-1)/2)
      (Fact.out : p.Prime) (by omega) T T⁻¹ hTi hiT hTp
  let C := (rectangularSandwich L R).comp (normalizeMatrix A)
  refine ⟨fun w => C (wordMatrix p k w), ?_, ?_, ?_, ?_⟩
  · intro w i
    rw [← map_sum, wordMatrix_sum_update_eq_zero, map_zero]
  · have he : (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then C (wordMatrix p k w) else 0) =
        C (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordMatrix p k w else 0) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro w hw
      split_ifs <;> simp
    rw [he, hRef]
    change L * normalizeMatrix A A * R = 1
    rw [normalizeMatrix_reference A hA, Matrix.mul_one, hLR]
  · intro w
    have hnorm :
        normalizeMatrix A (∑ t : ZMod p, wordMatrix p k (fun i => w i+t)) =
          matrixCyclicTrace p T T⁻¹ (normalizeMatrix A (wordMatrix p k w)) := by
      rw [← sum_fin_eq_sum_zmod_any p (fun t => wordMatrix p k (fun i => w i+t))]
      rw [show (∑ t : Fin p, wordMatrix p k (fun i => w i+(t.val : ZMod p))) =
          ∑ j ∈ Finset.range p, (T^j).transpose * wordMatrix p k w * T^j by
        simp_rw [wordMatrix_translate, ← wordTranslationMatrix_one_pow]
        exact Fin.sum_univ_eq_sum_range (fun j => (T^j).transpose * wordMatrix p k w * T^j) p]
      exact normalizeMatrix_cyclic_sum A T (wordMatrix p k w) p hA hT hInv
    rw [← map_sum]
    change L * normalizeMatrix A (∑ t : ZMod p, wordMatrix p k (fun i => w i+t)) * R = 0
    rw [hnorm]
    exact hkill _
  · intro w
    exact (hrank _).trans
      ((Matrix.rank_mul_le_right _ _).trans (wordMatrix_rank_le_one p k w))

/-- The complete algebraic cyclic evaluation map, for every odd prime and
every number of pairs. Its target has exactly the dimension of the manuscript's
kernel/image quotient. This theorem asserts all generator relations, reference
normalization, cyclic annihilation, and word rank bounds; the numerical lower
bound on the quotient dimension is a separate theorem. -/
theorem cyclic_evaluation_algebra (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ E : ((Fin k × Fin 2) → ZMod p) →
        Matrix (Fin (cyclicCompressionDimension p k)) (Fin (cyclicCompressionDimension p k)) (ZMod p),
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) :=
  exists_evaluation_from_reference p k hp (wordReferenceMatrix p k)
    (wordReferenceMatrix_isUnit p k hp) (wordReferenceMatrix_invariant p k) rfl

/-- Assembly from the algebraic evaluation and its separate quantitative
dimension estimate. The unconditional theorem in `CyclicEvaluation` supplies
this explicit premise using the certified tensor-block calculation. -/
theorem cyclic_evaluation_of_dimension_bound (p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hdim : p ^ (2*k) ≤ 4 ^ (2*k) * cyclicCompressionDimension p k) :
    ∃ (n : ℕ)
      (E : ((Fin k × Fin 2) → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)),
      p ^ (2*k) ≤ 4 ^ (2*k) * n ∧
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) := by
  obtain ⟨E, hE⟩ := cyclic_evaluation_algebra p k hp
  exact ⟨cyclicCompressionDimension p k, E, hdim, hE⟩

end AsymptoticSierksma
end
end PortFullEvaluation

/-! ### WordQuotient -/
section PortWordQuotient
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

section Presentation
variable (F I J : Type*) [CommRing F] [DecidableEq I] [Fintype J]

/-- The free module on colored words. -/
abbrev FreeWordModule := (I → J) →₀ F

/-- The relation obtained by summing all colors in one coordinate. -/
def wordColorRelation (w : I → J) (i : I) : FreeWordModule F I J :=
  ∑ x : J, Finsupp.single (Function.update w i x) 1

/-- The submodule generated by the sum-of-colors relation in every tensor factor. -/
def wordColorRelations : Submodule F (FreeWordModule F I J) :=
  Submodule.span F (Set.range fun wi : (I → J) × I => wordColorRelation F I J wi.1 wi.2)

/-- The generator-and-relations presentation of the tensor power of the
color module modulo its all-colors vector. -/
abbrev WordQuotient := FreeWordModule F I J ⧸ wordColorRelations F I J

/-- A word in the quotient presentation. -/
def wordClass (w : I → J) : WordQuotient F I J :=
  (wordColorRelations F I J).mkQ (Finsupp.single w 1)

variable {F I J}
variable {N : Type*} [AddCommGroup N] [Module F N]

/-- Every word evaluation satisfying the color relations annihilates the
entire relation submodule. -/
theorem wordColorRelations_le_ker (E : (I → J) → N)
    (hE : ∀ w i, (∑ x : J, E (Function.update w i x)) = 0) :
    wordColorRelations F I J ≤ LinearMap.ker (Finsupp.linearCombination F E) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨w, i⟩, rfl⟩
  change Finsupp.linearCombination F E (wordColorRelation F I J w i) = 0
  simpa only [wordColorRelation, map_sum, Finsupp.linearCombination_single, one_smul]
    using hE w i

/-- The genuine linear map on the quotient induced by a generator evaluation. -/
def wordQuotientLift (E : (I → J) → N)
    (hE : ∀ w i, (∑ x : J, E (Function.update w i x)) = 0) :
    WordQuotient F I J →ₗ[F] N :=
  (wordColorRelations F I J).liftQ (Finsupp.linearCombination F E)
    (wordColorRelations_le_ker E hE)

@[simp]
theorem wordQuotientLift_wordClass (E : (I → J) → N)
    (hE : ∀ w i, (∑ x : J, E (Function.update w i x)) = 0) (w : I → J) :
    wordQuotientLift E hE (wordClass F I J w) = E w := by
  simp [wordQuotientLift, wordClass]

/-- A linear map out of the word quotient is determined by its word values. -/
theorem wordQuotient_ext {L K : WordQuotient F I J →ₗ[F] N}
    (h : ∀ w, L (wordClass F I J w) = K (wordClass F I J w)) : L = K := by
  have hf : L.comp (wordColorRelations F I J).mkQ =
      K.comp (wordColorRelations F I J).mkQ := by
    apply Finsupp.lhom_ext
    intro w c
    have hs : Finsupp.single w c = c • Finsupp.single w (1 : F) := by simp
    rw [hs]
    simpa only [map_smul, LinearMap.comp_apply, wordClass] using congrArg (c • ·) (h w)
  apply LinearMap.ext
  intro z
  obtain ⟨f, rfl⟩ := (wordColorRelations F I J).mkQ_surjective z
  exact LinearMap.congr_fun hf f

/-- The quotient lift is unique, with no additional assumptions on E. -/
theorem existsUnique_wordQuotientLift (E : (I → J) → N)
    (hE : ∀ w i, (∑ x : J, E (Function.update w i x)) = 0) :
    ∃! L : WordQuotient F I J →ₗ[F] N, ∀ w, L (wordClass F I J w) = E w := by
  refine ⟨wordQuotientLift E hE, wordQuotientLift_wordClass E hE, ?_⟩
  intro L hL
  exact wordQuotient_ext (fun w => (hL w).trans (wordQuotientLift_wordClass E hE w).symm)

/-- The defining sum-of-colors relation really vanishes in the quotient. -/
theorem wordClass_sum_update (w : I → J) (i : I) :
    (∑ x : J, wordClass F I J (Function.update w i x)) = 0 := by
  rw [show (∑ x : J, wordClass F I J (Function.update w i x)) =
    (wordColorRelations F I J).mkQ (wordColorRelation F I J w i) by
      simp [wordClass, wordColorRelation]]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨(w,i), rfl⟩

end Presentation

/-- Cyclic evaluation as an actual linear map on the word quotient, with the
reference and orbit elements formed inside that quotient. The target dimension
is the precise kernel/image quotient from Appendix A. -/
theorem cyclic_evaluation_quotient_algebra (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ E : WordQuotient (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin (cyclicCompressionDimension p k))
          (Fin (cyclicCompressionDimension p k)) (ZMod p),
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p,
        E (∑ t : ZMod p, wordClass (ZMod p) (Fin k × Fin 2) (ZMod p)
          (fun i => w i + t)) = 0) ∧
      (∀ w, (E (wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  classical
  obtain ⟨E, hrel, href, horbit, hrank⟩ := cyclic_evaluation_algebra p k hp
  refine ⟨wordQuotientLift E hrel, ?_, ?_, ?_⟩
  · simpa only [map_sum, apply_ite, map_zero, wordQuotientLift_wordClass] using href
  · intro w
    simpa only [map_sum, wordQuotientLift_wordClass] using horbit w
  · intro w
    simpa only [wordQuotientLift_wordClass] using hrank w

end AsymptoticSierksma
end
end PortWordQuotient

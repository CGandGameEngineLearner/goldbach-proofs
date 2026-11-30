import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Sums over the nontrivial `q`-th roots of unity stay in an additive subgroup

For the cited input `ERH.DeligneRibetInput` (`New/Congruences/FirstOrder/OddClasses.lean`), on the
elementary route of Shintani and Cassou-Noguès
(`erh/designs/formalisation-split-odd-class-inputs-erh-27.md`, prerequisite DR-5). After smoothing
at a prime of norm `q`, the value at a negative integer of a partial zeta function is a sum, over
the nontrivial `q`-th roots of unity `ζ`, of expressions
`ζ ^ a₀ * (∑ m, c m * ∏ v, (ζ ^ a v) ^ m v) / (∏ v, (1 - ζ ^ a v)) ^ K`
with coefficients `c m` in a subgroup `A` of `ℂ` (the multiples of `ℓ ^ n`). This file proves that
`q ^ (K * card ι)` times the sum over `ζ` lies in `A` (`smoothing_sum_mem`), with no Galois theory:

* `one_sub_mul_neg_sum`: `(1 - x) * (-∑ i < q, i * x ^ i) = q` for `x ^ q = 1`, `x ≠ 1`, so
  `q / (1 - x)` is the value at `x` of a polynomial with integer coefficients;
* `sum_eval_pow_mem`: for a polynomial `p` with coefficients in `A` and a primitive `q`-th root of
  unity `ω`, `∑ 0 < j < q, p (ω ^ j) ∈ A` (the sum of the `n`-th powers of the nontrivial roots is
  the integer `q - 1` or `-1`).

Also the summation lemma used to assemble the series:

* `hasSum_sigma_of_fintype`: on a sigma type with finite base, a function whose restriction to
  each fibre has a sum has the sum of the sums.
-/

open Polynomial Finset

namespace New.OddPart.Shintani

/-- On a sigma type with finite base, fibrewise sums add up. -/
theorem hasSum_sigma_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    {f : (Σ i, β i) → ℂ} {z : ι → ℂ} (h : ∀ i, HasSum (fun b : β i ↦ f ⟨i, b⟩) (z i)) :
    HasSum f (∑ i, z i) := by
  have h1 : ∀ i, HasSum (fun p : Σ i, β i ↦ if p.1 = i then f p else 0) (z i) := by
    intro i
    have hinj : Function.Injective (fun b : β i ↦ (⟨i, b⟩ : Σ i, β i)) :=
      sigma_mk_injective
    refine (hinj.hasSum_iff ?_).1 ?_
    · rintro ⟨j, b⟩ hp
      have hj : j ≠ i := by
        rintro rfl
        exact hp ⟨b, rfl⟩
      simp [hj]
    · simpa [Function.comp_def] using h i
  have h2 := hasSum_sum (s := univ) fun i _ ↦ h1 i
  convert h2 using 1
  funext p
  simp

/-! ### Polynomials with coefficients in an additive subgroup -/

/-- All coefficients of the polynomial lie in the additive subgroup `A`. -/
def CoeffsIn (A : AddSubgroup ℂ) (p : ℂ[X]) : Prop := ∀ n, p.coeff n ∈ A

lemma CoeffsIn.sum {A : AddSubgroup ℂ} {ι : Type*} (s : Finset ι) {p : ι → ℂ[X]}
    (h : ∀ i ∈ s, CoeffsIn A (p i)) : CoeffsIn A (∑ i ∈ s, p i) := fun n ↦ by
  rw [finsetSum_coeff]
  exact A.sum_mem fun i hi ↦ h i hi n

lemma coeffsIn_C_mul_X_pow {A : AddSubgroup ℂ} {c : ℂ} (hc : c ∈ A) (n : ℕ) :
    CoeffsIn A (C c * X ^ n) := fun k ↦ by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact hc
  · exact A.zero_mem

/-- Multiplying by a polynomial with integer coefficients keeps the coefficients in `A`. -/
lemma CoeffsIn.mul_int {A : AddSubgroup ℂ} {p : ℂ[X]} (hp : CoeffsIn A p) (g : ℤ[X]) :
    CoeffsIn A (p * g.map (Int.castRingHom ℂ)) := fun n ↦ by
  rw [coeff_mul]
  refine A.sum_mem fun x _ ↦ ?_
  rw [coeff_map, eq_intCast, mul_comm, ← zsmul_eq_mul]
  exact A.zsmul_mem (hp _) _

/-- The powers of a `q`-th root of unity, summed over the exponents `0 < j < q`: an integer. -/
lemma sum_pow_erase_zero {q : ℕ} (hq : 0 < q) {y : ℂ} (hy : y ^ q = 1) :
    ∃ z : ℤ, ∑ j ∈ (range q).erase 0, y ^ j = z := by
  have h0 : (0 : ℕ) ∈ range q := mem_range.2 hq
  rw [sum_erase_eq_sub h0, pow_zero]
  by_cases h1 : y = 1
  · refine ⟨(q : ℤ) - 1, ?_⟩
    simp [h1]
  · refine ⟨-1, ?_⟩
    rw [geom_sum_eq h1, hy]
    simp

/-- **A polynomial with coefficients in `A`, summed over the nontrivial powers of a primitive
`q`-th root of unity, has its sum in `A`.** -/
theorem sum_eval_pow_mem {A : AddSubgroup ℂ} {q : ℕ} (hq : 0 < q) {ω : ℂ} (hω : ω ^ q = 1)
    {p : ℂ[X]} (hp : CoeffsIn A p) : ∑ j ∈ (range q).erase 0, p.eval (ω ^ j) ∈ A := by
  simp only [eval_eq_sum_range]
  rw [sum_comm]
  refine A.sum_mem fun n _ ↦ ?_
  have hy : (ω ^ n) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  obtain ⟨z, hz⟩ := sum_pow_erase_zero hq hy
  have : ∑ j ∈ (range q).erase 0, p.coeff n * (ω ^ j) ^ n = (z : ℂ) * p.coeff n := by
    rw [← mul_sum, mul_comm, ← hz]
    congr 1
    exact sum_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [this, ← zsmul_eq_mul]
  exact A.zsmul_mem (hp n) z

/-! ### `q / (1 - x)` on the `q`-th roots of unity -/

lemma one_sub_mul_sum_add (x : ℂ) (n : ℕ) :
    (1 - x) * ∑ i ∈ range n, (i : ℂ) * x ^ i + n * x ^ n = x * ∑ i ∈ range n, x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, mul_add, ← ih]
    push_cast
    ring

/-- `(1 - x) * (-∑ i < q, i * x ^ i) = q` for a `q`-th root of unity `x ≠ 1`. -/
lemma one_sub_mul_neg_sum {q : ℕ} {x : ℂ} (hx : x ^ q = 1) (hx1 : x ≠ 1) :
    (1 - x) * (-∑ i ∈ range q, (i : ℂ) * x ^ i) = q := by
  have h := one_sub_mul_sum_add x q
  rw [geom_sum_eq hx1, hx, sub_self, zero_div, mul_zero, mul_one] at h
  linear_combination -h

/-- The polynomial `-∑ i < q, i * X ^ i`, with integer coefficients. -/
noncomputable def smoothPoly (q : ℕ) : ℤ[X] := -∑ i ∈ range q, C (i : ℤ) * X ^ i

lemma eval_smoothPoly (q : ℕ) (x : ℂ) :
    ((smoothPoly q).map (Int.castRingHom ℂ)).eval x = -∑ i ∈ range q, (i : ℂ) * x ^ i := by
  simp [smoothPoly, eval_finsetSum, Polynomial.map_sum]

/-- `q / (1 - x)` is the value of `smoothPoly q` at a `q`-th root of unity `x ≠ 1`. -/
lemma eval_smoothPoly_eq_div {q : ℕ} {x : ℂ} (hx : x ^ q = 1) (hx1 : x ≠ 1) :
    ((smoothPoly q).map (Int.castRingHom ℂ)).eval x = q / (1 - x) := by
  rw [eval_smoothPoly, eq_div_iff (sub_ne_zero.2 (Ne.symm hx1)), mul_comm]
  exact one_sub_mul_neg_sum hx hx1

/-- **The smoothed sum lies in the subgroup of its coefficients.** Let `ω ^ q = 1`, `a₀ : ℕ`,
`a : ι → ℕ` with `ω ^ (j * a v) ≠ 1` for `0 < j < q`, and `c m ∈ A` for `m` in the box
`[0, K) ^ ι`. Then `q ^ (K * card ι)` times the sum over `0 < j < q` of
`ω ^ (j * a₀) * (∑ m, c m * ∏ v, (ω ^ (j * a v)) ^ m v) / (∏ v, (1 - ω ^ (j * a v))) ^ K`
lies in `A`. -/
theorem smoothing_sum_mem {A : AddSubgroup ℂ} {q : ℕ} (hq : 0 < q) {ω : ℂ} (hω : ω ^ q = 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ℕ) (a : ι → ℕ)
    (ha : ∀ j ∈ (range q).erase 0, ∀ v, ω ^ (j * a v) ≠ 1) (K : ℕ) (c : (ι → ℕ) → ℂ)
    (hc : ∀ m, c m ∈ A) :
    (q : ℂ) ^ (K * Fintype.card ι) * ∑ j ∈ (range q).erase 0, ω ^ (j * a₀) *
      (∑ m ∈ Fintype.piFinset fun _ : ι ↦ range K, c m * ∏ v, (ω ^ (j * a v)) ^ m v) /
        (∏ v, (1 - ω ^ (j * a v))) ^ K ∈ A := by
  -- the polynomial whose values at `ω ^ j` are the terms
  set P₁ : ℂ[X] := ∑ m ∈ Fintype.piFinset fun _ : ι ↦ range K,
    C (c m) * X ^ (a₀ + ∑ v, a v * m v) with hP₁
  set G : ℤ[X] := ∏ v, ((smoothPoly q).comp (X ^ a v)) ^ K with hG
  have hP : CoeffsIn A (P₁ * G.map (Int.castRingHom ℂ)) :=
    (CoeffsIn.sum _ fun m _ ↦ coeffsIn_C_mul_X_pow (hc m) _).mul_int G
  have key : ∀ j ∈ (range q).erase 0, (P₁ * G.map (Int.castRingHom ℂ)).eval (ω ^ j) =
      (q : ℂ) ^ (K * Fintype.card ι) * (ω ^ (j * a₀) *
        (∑ m ∈ Fintype.piFinset fun _ : ι ↦ range K, c m * ∏ v, (ω ^ (j * a v)) ^ m v) /
          (∏ v, (1 - ω ^ (j * a v))) ^ K) := by
    intro j hj
    have hroot : ∀ v, (ω ^ (j * a v)) ^ q = 1 := fun v ↦ by
      rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
    have h1 : P₁.eval (ω ^ j) = ω ^ (j * a₀) *
        ∑ m ∈ Fintype.piFinset fun _ : ι ↦ range K, c m * ∏ v, (ω ^ (j * a v)) ^ m v := by
      rw [hP₁, eval_finsetSum, mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, mul_add, pow_add, mul_sum,
        ← prod_pow_eq_pow_sum]
      have : ∏ v, ω ^ (j * (a v * m v)) = ∏ v, (ω ^ (j * a v)) ^ m v :=
        prod_congr rfl fun v _ ↦ by rw [← pow_mul, mul_assoc]
      rw [this]
      ring
    have h2 : (G.map (Int.castRingHom ℂ)).eval (ω ^ j) =
        (q : ℂ) ^ (K * Fintype.card ι) / (∏ v, (1 - ω ^ (j * a v))) ^ K := by
      rw [hG, Polynomial.map_prod, eval_prod]
      have : ∀ v, (((smoothPoly q).comp (X ^ a v) ^ K).map (Int.castRingHom ℂ)).eval (ω ^ j) =
          ((q : ℂ) / (1 - ω ^ (j * a v))) ^ K := by
        intro v
        rw [Polynomial.map_pow, eval_pow, map_comp, eval_comp, Polynomial.map_pow, map_X, eval_pow,
          eval_X, ← pow_mul, eval_smoothPoly_eq_div (hroot v) (ha j hj v)]
      rw [prod_congr rfl fun v _ ↦ this v, prod_pow, prod_div_distrib, prod_const, card_univ,
        div_pow, ← pow_mul, mul_comm K]
    rw [eval_mul, h1, h2]
    ring
  have hsum := sum_eval_pow_mem hq hω hP
  rw [sum_congr rfl key, ← mul_sum] at hsum
  exact hsum

end New.OddPart.Shintani

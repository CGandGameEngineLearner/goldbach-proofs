import Lib.GroupScheme.Tate.FormalLogarithm
import Lib.GroupScheme.Tate.NormedLogarithm
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.FrobeniusPowerSeries
import Lib.GroupScheme.Tate.CharacterCongruence
import Lib.GroupScheme.Tate.ResidueArtinSchreier
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.Evaluation
import Mathlib

/-!
# The scaled exponential: integral, and a sum of pure Frobenius powers modulo the maximal ideal
(node H1.A5)

Source: `h1-full-proof-audit.md`, §3, lines 117–131, and §5: "The scaled exponential is integral;
modulo the maximal ideal it is the sum of the pure Frobenius powers coming from earlier marked
positions".

Let `K` be a field with an ultrametric norm and `σ` a finite type. A power series over `K` is
*integral* if all its coefficients have norm `≤ 1`. Let `W : σ → MvPowerSeries σ K` be an integral
family with `W x ≡ X x` modulo degree 2, and `c` an element of `K` with `0 < ‖c‖ < 1`; the family
`c · W` is, for instance, multiplication by `p` on a formal group in suitable coordinates.

## Main results

Part 1 (any scalar `c`).

* `exists_integral_logarithm`: the logarithm `L` of `c · W` (the family with `L x ≡ X x` modulo
  degree 2 and `L x ∘ (c · W) = c · L x`) is integral, and every coefficient of `L x` is within
  `‖c‖` of the coefficient of `W x`.
* `exists_integral_exponential`: the logarithm has a two-sided inverse `E`, the exponential,
  which is integral, with `E x ≡ X x` modulo degree 2, `(c · W x) ∘ E = E x ∘ (c · X)`, and every
  coefficient of `W x ∘ E` within `‖c‖` of the coefficient of `X x`.

Part 2 (the reduction). Let `p` be a prime number with `‖p‖ < 1`, and suppose that the
coefficients of degree `≥ 2` of `W x` have norm `< 1`, except that for the rows `x = top s` the
coefficient of `X (top (prev s)) ^ p ^ g s` has norm `1`. Let `E` be an integral family with zero
constant terms such that every coefficient of `W x ∘ E - X x` has norm `< 1`.

* `norm_coeff_exp_lt_one`: if `x` is not a row, the coefficients of degree `≥ 2` of `E x` have
  norm `< 1`.
* `norm_coeff_exp_add_lt_one`: in degree `≥ 2`, the series `E (top s)` is congruent to
  `-u · E (top (prev s)) ^ p ^ g s`, where `u` is the exceptional coefficient of `W (top s)`.
* `norm_coeff_exp_eq_one_iff`: in degree `≥ 2`, the coefficient of `E (top s)` at `a` has norm `1`
  if and only if `a = p ^ g s • m` with the coefficient of `E (top (prev s))` at `m` of norm `1`.
* `norm_coeff_exp_chain`: the coefficient of `E (top s)` at the pure power
  `X (top (prev^[k] s)) ^ p ^ (g s + g (prev s) + ⋯ + g (prev^[k-1] s))` has norm `1`.
-/

open MvPowerSeries

namespace Tate.ScaledExponential

open Tate.FormalInverse

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type*}

/-! ### Auxiliary statements -/

omit [NormedField K] [IsUltrametricDist K] in
/-- The variable `X x` has no terms of degree `≥ 2`. -/
theorem coeff_X_eq_zero_of_two_le {R : Type*} [CommRing R] (x : σ) {a : σ →₀ ℕ}
    (ha : 2 ≤ a.degree) : coeff a (X x : MvPowerSeries σ R) = 0 := by
  classical
  rw [coeff_X]
  split_ifs with h
  · rw [h, Finsupp.degree_single] at ha
    omega
  · rfl

/-- The ultrametric inequality for a difference of two elements of norm `< 1`. -/
theorem norm_sub_lt_one {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans_lt (max_lt hx (by rwa [norm_neg]))

/-- The substitution of an integral family with zero constant terms into a series whose
coefficients all have norm `< 1` is a series whose coefficients all have norm `< 1`. -/
theorem norm_coeff_subst_lt_one [Finite σ] {f : MvPowerSeries σ K}
    {E : σ → MvPowerSeries σ K} (hf : ∀ e, ‖coeff e f‖ < 1) (hE : ∀ y a, ‖coeff a (E y)‖ ≤ 1)
    (hE0 : ∀ y, constantCoeff (E y) = 0) (a : σ →₀ ℕ) : ‖coeff a (f.subst E)‖ < 1 := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hE0)]
  refine finsum_induction (‖·‖ < 1) (by rw [norm_zero]; exact zero_lt_one)
    (fun x y hx hy ↦ (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)) fun e ↦ ?_
  rw [smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Tate.LimitEndomorphism.norm_coeff_finsuppProd_le hE e a)).trans_lt (hf e)

omit [IsUltrametricDist K] in
/-- If `W x ≡ X x` modulo degree 2 and the coefficient of `W x` at `e` has norm `< 1` when `e` has
degree `≥ 2`, then the coefficient of `W x - X x` at `e` has norm `< 1`. -/
theorem norm_coeff_sub_X_lt_one [DecidableEq σ] {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0) (x : σ)
    (e : σ →₀ ℕ) (h : 2 ≤ e.degree → ‖coeff e (W x)‖ < 1) : ‖coeff e (W x - X x)‖ < 1 := by
  rcases le_or_gt e.degree 1 with h1 | h2
  · rw [Tate.CharacterCongruence.coeff_sub_X_eq_zero hW0 hW1 x e h1, norm_zero]
    exact zero_lt_one
  · rw [map_sub, coeff_X_eq_zero_of_two_le x h2, sub_zero]
    exact h h2

/-! ### Part 1: the logarithm and the exponential are integral -/

/-- The logarithm of `c · W` is integral and congruent to `W` modulo `c`. Let `0 < ‖c‖ < 1` and
let `W` be an integral family with `W x ≡ X x` modulo degree 2. Then there is a family `L` with
`L x ≡ X x` modulo degree 2 and `L x ∘ (c · W) = c · L x`, all of whose coefficients have norm
`≤ 1`, and such that every coefficient of `L x` is within `‖c‖` of the coefficient of `W x`. -/
theorem exists_integral_logarithm [Fintype σ] [DecidableEq σ] {c : K} (hc0 : c ≠ 0)
    (hc1 : ‖c‖ < 1) {W : σ → MvPowerSeries σ K} (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1)
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0) :
    ∃ L : σ → MvPowerSeries σ K, (∀ x, constantCoeff (L x) = 0) ∧
      (∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0) ∧
      (∀ x, (L x).subst (fun y ↦ C c * W y) = C c * L x) ∧
      (∀ x a, ‖coeff a (L x)‖ ≤ 1) ∧ ∀ x a, ‖coeff a (L x) - coeff a (W x)‖ ≤ ‖c‖ := by
  have hc : ∀ n : ℕ, 2 ≤ n → c ^ n ≠ c := fun n hn h ↦ by
    have h1 := pow_lt_self_of_lt_one₀ (norm_pos_iff.mpr hc0) hc1 (n := n) (by omega)
    rw [← norm_pow, h] at h1
    exact lt_irrefl _ h1
  obtain ⟨L, hL0, hL1, hfe⟩ := Tate.FormalLogarithm.exists_logarithm hc hW0 hW1
  have hP : (fun j ↦ C c * ((∑ k, C ((1 : Matrix σ σ K) j k) * (X k : MvPowerSeries σ K)) +
      (W j - X j))) = fun j ↦ C c * W j := funext fun j ↦ by
    rw [sum_C_one_mul (fun k ↦ (X k : MvPowerSeries σ K)) j, add_sub_cancel]
  have hfe' : ∀ i, (L i).subst (fun j ↦ C c *
      ((∑ k, C ((1 : Matrix σ σ K) j k) * (X k : MvPowerSeries σ K)) + (W j - X j))) =
      C c * ∑ j, C ((1 : Matrix σ σ K) i j) * L j := fun i ↦ by
    rw [hP, sum_C_one_mul L i]
    exact hfe i
  have hMint : ∀ i j, ‖(1 : Matrix σ σ K) i j‖ ≤ 1 := fun i j ↦ by
    rw [Matrix.one_apply]
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]
      exact zero_le_one
  obtain ⟨hint, hred⟩ := Tate.NormedLogarithm.norm_coeff_logarithm hc0 hc1 (1 : Matrix σ σ K)
    hMint (fun w hw ↦ ⟨w, hw, Matrix.one_mulVec w⟩) (fun x ↦ W x - X x)
    (fun i ↦ Tate.LimitEndomorphism.norm_coeff_sub_le (hW i)
      (Tate.LimitEndomorphism.norm_coeff_X_le i))
    (Tate.CharacterCongruence.coeff_sub_X_eq_zero hW0 hW1) hL0 hL1 hfe'
  refine ⟨L, hL0, hL1, hfe, hint, fun x a ↦ ?_⟩
  rcases le_or_gt a.degree 1 with h1 | h2
  · have h : coeff a (L x - W x) = 0 := coeff_eq_zero_of_degree_le_one
      (by rw [map_sub, hL0, hW0, sub_zero])
      (fun j ↦ by rw [map_sub, hL1, hW1, sub_self]) h1
    rw [← map_sub, h, norm_zero]
    exact norm_nonneg c
  · obtain ⟨v, -, hMv, hd⟩ := hred a h2
    have hv : v x = coeff a (W x) := by
      have h := congrFun hMv x
      rw [Matrix.one_mulVec] at h
      rw [h, map_sub, coeff_X_eq_zero_of_two_le x h2, sub_zero]
    rw [← hv]
    exact hd x

/-- The exponential of `c · W` is integral. Let `c ≠ 0`, let `W` be a family with zero constant
terms, and let `L` be an integral logarithm of `c · W` (`L x ≡ X x` modulo degree 2 and
`L x ∘ (c · W) = c · L x`) with every coefficient of `L x` within `‖c‖` of the coefficient of
`W x`. Then `L` has a two-sided inverse family `E` which is integral, with `E x ≡ X x` modulo
degree 2, with `(c · W x) ∘ E = E x ∘ (c · X)`, and such that every coefficient of `W x ∘ E` is
within `‖c‖` of the coefficient of `X x`. -/
theorem exists_integral_exponential [Fintype σ] [DecidableEq σ] {c : K} (hc0 : c ≠ 0)
    {W : σ → MvPowerSeries σ K} (hW0 : ∀ x, constantCoeff (W x) = 0)
    {L : σ → MvPowerSeries σ K} (hL0 : ∀ x, constantCoeff (L x) = 0)
    (hL1 : ∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0)
    (hfe : ∀ x, (L x).subst (fun y ↦ C c * W y) = C c * L x)
    (hL : ∀ x a, ‖coeff a (L x)‖ ≤ 1)
    (hLW : ∀ x a, ‖coeff a (L x) - coeff a (W x)‖ ≤ ‖c‖) :
    ∃ E : σ → MvPowerSeries σ K, (∀ x a, ‖coeff a (E x)‖ ≤ 1) ∧
      (∀ x, constantCoeff (E x) = 0) ∧
      (∀ x y, coeff (Finsupp.single y 1) (E x) = if y = x then 1 else 0) ∧
      (∀ x, (L x).subst E = X x) ∧ (∀ x, (E x).subst L = X x) ∧
      (∀ x, (C c * W x).subst E = (E x).subst (fun y ↦ C c * X y)) ∧
      ∀ x a, ‖coeff a ((W x).subst E) - coeff a (X x : MvPowerSeries σ K)‖ ≤ ‖c‖ := by
  have hjac : jac L = 1 := by
    ext i j
    rw [jac_apply, hL1, Matrix.one_apply]
    simp only [eq_comm]
  have hJ : ∀ i j, ‖(1 : Matrix σ σ K) i j‖ ≤ 1 := fun i j ↦ by
    rw [Matrix.one_apply]
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]
      exact zero_le_one
  obtain ⟨E, hE, hE0, hE1, hLE, hEL⟩ := Tate.MarkedParameters.exists_integral_inverse hL hL0 hJ
    (by rw [hjac, Matrix.one_mul]) (by rw [hjac, Matrix.one_mul])
  have hEs := hasSubst_of_constantCoeff_zero hE0
  have hLs := hasSubst_of_constantCoeff_zero hL0
  have hG0 : ∀ y, constantCoeff (C c * W y) = 0 := fun y ↦ by rw [map_mul, hW0, mul_zero]
  have hGs := hasSubst_of_constantCoeff_zero hG0
  have hcX0 : ∀ y : σ, constantCoeff (C c * (X y : MvPowerSeries σ K)) = 0 := fun y ↦ by
    rw [map_mul, constantCoeff_X, mul_zero]
  have hcXs := hasSubst_of_constantCoeff_zero hcX0
  have hA0 : ∀ y, constantCoeff ((C c * W y).subst E) = 0 := fun y ↦
    constantCoeff_subst_eq_zero hEs hE0 (hG0 y)
  have hAs := hasSubst_of_constantCoeff_zero hA0
  have hB0 : ∀ y, constantCoeff ((E y).subst (fun z ↦ C c * (X z : MvPowerSeries σ K))) = 0 :=
    fun y ↦ constantCoeff_subst_eq_zero hcXs hcX0 (hE0 y)
  have hBs := hasSubst_of_constantCoeff_zero hB0
  -- the two families `(c · W) ∘ E` and `E ∘ (c · X)` have the same composition with `L`
  have hLA : ∀ x, (L x).subst (fun y ↦ (C c * W y).subst E) = C c * X x := fun x ↦ by
    rw [← subst_comp_subst_apply hGs hEs, hfe x, Tate.MarkedParameters.subst_C_mul hEs, hLE x]
  have hLB : ∀ x, (L x).subst (fun y ↦ (E y).subst (fun z ↦ C c * (X z : MvPowerSeries σ K))) =
      C c * X x := fun x ↦ by
    rw [← subst_comp_subst_apply hEs hcXs, hLE x, subst_X hcXs]
  have hcomm : ∀ x, (C c * W x).subst E = (E x).subst (fun y ↦ C c * X y) := fun x ↦ by
    have hA : ((E x).subst L).subst (fun y ↦ (C c * W y).subst E) = (C c * W x).subst E := by
      rw [hEL x, subst_X hAs]
    have hB : ((E x).subst L).subst
        (fun y ↦ (E y).subst (fun z ↦ C c * (X z : MvPowerSeries σ K))) =
        (E x).subst (fun y ↦ C c * X y) := by
      rw [hEL x, subst_X hBs]
    rw [← hA, ← hB, subst_comp_subst_apply hLs hAs, subst_comp_subst_apply hLs hBs]
    exact congrArg (fun a ↦ subst a (E x)) (funext fun y ↦ (hLA y).trans (hLB y).symm)
  refine ⟨E, hE, hE0, fun x y ↦ ?_, hLE, hEL, hcomm, fun x a ↦ ?_⟩
  · rw [← jac_apply, hE1, Matrix.one_apply]
    simp only [eq_comm]
  · have hD : ∀ e, ‖coeff e (C c⁻¹ * (W x - L x))‖ ≤ 1 := fun e ↦ by
      rw [coeff_C_mul, norm_mul, norm_inv, map_sub, norm_sub_rev, inv_mul_le_iff₀
        (norm_pos_iff.mpr hc0), mul_one]
      exact hLW x e
    have hsplit : W x - L x = C c * (C c⁻¹ * (W x - L x)) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
    have h : (W x).subst E - X x = C c * (C c⁻¹ * (W x - L x)).subst E := by
      rw [← Tate.MarkedParameters.subst_C_mul hEs, ← hsplit, subst_sub hEs, hLE x]
    rw [← map_sub, h, coeff_C_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Tate.LimitEndomorphism.norm_coeff_subst_le hD hE hE0 a)

/-! ### Part 2: the reduction of the exponential is a sum of pure Frobenius powers -/

section Reduction

variable [Finite σ] [DecidableEq σ] {p : ℕ} {S : Type*} {top : S → σ} {prev : Equiv.Perm S}
  {g : S → ℕ} {W E : σ → MvPowerSeries σ K}

/-- The exponential of a variable that is not a row has no unit coefficients in degree `≥ 2`.
Let the coefficients of degree `≥ 2` of `W x` have norm `< 1`, except possibly for the rows
`x = top s` the coefficient of `X (top (prev s)) ^ p ^ g s`. Let `E` be an integral family with
zero constant terms such that every coefficient of `W x ∘ E - X x` has norm `< 1`. Then for `x`
not a row, every coefficient of degree `≥ 2` of `E x` has norm `< 1`. -/
theorem norm_coeff_exp_lt_one (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (hWlt : ∀ x a, 2 ≤ a.degree →
      (∀ s, ¬ (x = top s ∧ a = Finsupp.single (top (prev s)) (p ^ g s))) →
      ‖coeff a (W x)‖ < 1)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hWE : ∀ x a, ‖coeff a ((W x).subst E) - coeff a (X x : MvPowerSeries σ K)‖ < 1)
    {x : σ} (hx : x ∉ Set.range top) {a : σ →₀ ℕ} (ha : 2 ≤ a.degree) :
    ‖coeff a (E x)‖ < 1 := by
  have hEs := hasSubst_of_constantCoeff_zero hE0
  have hR : ∀ e, ‖coeff e (W x - X x)‖ < 1 := fun e ↦
    norm_coeff_sub_X_lt_one hW0 hW1 x e fun he ↦ hWlt x e he fun s hs ↦ hx ⟨s, hs.1.symm⟩
  have h1 := norm_coeff_subst_lt_one hR hE hE0 a
  have h2 := hWE x a
  rw [coeff_X_eq_zero_of_two_le x ha, sub_zero] at h2
  rw [subst_sub hEs, subst_X hEs, map_sub] at h1
  rw [← sub_sub_cancel (coeff a ((W x).subst E)) (coeff a (E x))]
  exact norm_sub_lt_one h2 h1

/-- The exponential of a row modulo the maximal ideal. Let `p` be a prime number, `top`
injective, `g s ≥ 1`, and let the coefficients of degree `≥ 2` of `W x` have norm `< 1`, except
possibly for the rows `x = top s` the coefficient `u s` of `X (top (prev s)) ^ p ^ g s`. Let `E`
be an integral family with zero constant terms such that every coefficient of `W x ∘ E - X x`
has norm `< 1`. Then every coefficient of degree `≥ 2` of
`E (top s) + u s · E (top (prev s)) ^ p ^ g s` has norm `< 1`. -/
theorem norm_coeff_exp_add_lt_one [hp : Fact p.Prime] (htop : Function.Injective top)
    (hg : ∀ s, 1 ≤ g s) (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (hWlt : ∀ x a, 2 ≤ a.degree →
      (∀ s, ¬ (x = top s ∧ a = Finsupp.single (top (prev s)) (p ^ g s))) →
      ‖coeff a (W x)‖ < 1)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hWE : ∀ x a, ‖coeff a ((W x).subst E) - coeff a (X x : MvPowerSeries σ K)‖ < 1)
    (s : S) {a : σ →₀ ℕ} (ha : 2 ≤ a.degree) :
    ‖coeff a (E (top s)) + coeff (Finsupp.single (top (prev s)) (p ^ g s)) (W (top s)) *
      coeff a (E (top (prev s)) ^ p ^ g s)‖ < 1 := by
  have hEs := hasSubst_of_constantCoeff_zero hE0
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = Finsupp.single (top (prev s)) (p ^ g s) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = coeff e₀ (W (top s)) := ⟨_, rfl⟩
  have hdeg : 2 ≤ e₀.degree := by
    rw [he₀, Finsupp.degree_single]
    exact hp.out.two_le.trans (Nat.le_self_pow (by have := hg s; omega) p)
  have hR : ∀ e, ‖coeff e (W (top s) - X (top s) - monomial e₀ u)‖ < 1 := by
    intro e
    rw [map_sub (coeff e) _ (monomial e₀ u), coeff_monomial]
    split_ifs with he
    · rw [he, map_sub, coeff_X_eq_zero_of_two_le (top s) hdeg, sub_zero, hu, sub_self,
        norm_zero]
      exact zero_lt_one
    · rw [sub_zero]
      exact norm_coeff_sub_X_lt_one hW0 hW1 _ e fun h2 ↦ hWlt _ e h2 fun s' hs' ↦ he (by
        rw [he₀, htop hs'.1]
        exact hs'.2)
  have hmon : (monomial e₀ u).subst E = C u * E (top (prev s)) ^ p ^ g s := by
    rw [subst_monomial hEs, ← c_eq_algebraMap, he₀,
      Finsupp.prod_single_index (h := fun y n ↦ E y ^ n) (pow_zero _)]
  have h1 := norm_coeff_subst_lt_one hR hE hE0 a
  have h2 := hWE (top s) a
  rw [coeff_X_eq_zero_of_two_le (top s) ha, sub_zero] at h2
  rw [subst_sub hEs, subst_sub hEs, subst_X hEs, hmon, map_sub, map_sub, coeff_C_mul] at h1
  rw [← he₀, ← hu]
  have e : coeff a (E (top s)) + u * coeff a (E (top (prev s)) ^ p ^ g s) =
      coeff a ((W (top s)).subst E) - (coeff a ((W (top s)).subst E) - coeff a (E (top s)) -
        u * coeff a (E (top (prev s)) ^ p ^ g s)) := by ring
  rw [e]
  exact norm_sub_lt_one h2 h1

/-- The unit coefficients of the exponential of a row. Let `p` be a prime number with `‖p‖ < 1`,
`top` injective, `g s ≥ 1`, and let the coefficients of degree `≥ 2` of `W x` have norm `< 1`,
except that for the rows `x = top s` the coefficient of `X (top (prev s)) ^ p ^ g s` has norm
`1`. Let `E` be an integral family with zero constant terms such that every coefficient of
`W x ∘ E - X x` has norm `< 1`. Then for an exponent `a` of degree `≥ 2`, the coefficient of
`E (top s)` at `a` has norm `1` if and only if `a = p ^ g s • m` for an exponent `m` at which the
coefficient of `E (top (prev s))` has norm `1`. -/
theorem norm_coeff_exp_eq_one_iff [hp : Fact p.Prime] (hpK : ‖(p : K)‖ < 1)
    (htop : Function.Injective top) (hg : ∀ s, 1 ≤ g s) (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (hWlt : ∀ x a, 2 ≤ a.degree →
      (∀ s, ¬ (x = top s ∧ a = Finsupp.single (top (prev s)) (p ^ g s))) →
      ‖coeff a (W x)‖ < 1)
    (hWeq : ∀ s, ‖coeff (Finsupp.single (top (prev s)) (p ^ g s)) (W (top s))‖ = 1)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hWE : ∀ x a, ‖coeff a ((W x).subst E) - coeff a (X x : MvPowerSeries σ K)‖ < 1)
    (s : S) {a : σ →₀ ℕ} (ha : 2 ≤ a.degree) :
    ‖coeff a (E (top s))‖ = 1 ↔
      ∃ m : σ →₀ ℕ, a = p ^ g s • m ∧ ‖coeff m (E (top (prev s)))‖ = 1 := by
  have h := norm_coeff_exp_add_lt_one htop hg hW0 hW1 hWlt hE hE0 hWE s ha
  rw [← Tate.FrobeniusPowerSeries.norm_coeff_pow_prime_pow_eq_one_iff hpK (hE (top (prev s)))
    (g s) a]
  have hu := hWeq s
  constructor
  · intro h1
    have h2 : ‖coeff (Finsupp.single (top (prev s)) (p ^ g s)) (W (top s)) *
        coeff a (E (top (prev s)) ^ p ^ g s) - -coeff a (E (top s))‖ < 1 := by
      rwa [sub_neg_eq_add, add_comm]
    have h3 := Tate.FrobeniusPowerSeries.norm_eq_one_of_norm_sub_lt h2 (by rwa [norm_neg])
    rwa [norm_mul, hu, one_mul] at h3
  · intro h1
    have h2 : ‖coeff a (E (top s)) - -(coeff (Finsupp.single (top (prev s)) (p ^ g s))
        (W (top s)) * coeff a (E (top (prev s)) ^ p ^ g s))‖ < 1 := by
      rwa [sub_neg_eq_add]
    exact Tate.FrobeniusPowerSeries.norm_eq_one_of_norm_sub_lt h2
      (by rw [norm_neg, norm_mul, hu, one_mul]; exact h1)

/-- The chain of pure Frobenius powers in the exponential of a row. With the hypotheses of
`norm_coeff_exp_eq_one_iff` and `E x ≡ X x` modulo degree 2: for every row `s` and every `k`, the
coefficient of `E (top s)` at `X (top (prev^[k] s)) ^ p ^ (g s + g (prev s) + ⋯ +
g (prev^[k-1] s))` has norm `1`. -/
theorem norm_coeff_exp_chain [hp : Fact p.Prime] (hpK : ‖(p : K)‖ < 1)
    (htop : Function.Injective top) (hg : ∀ s, 1 ≤ g s) (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (hWlt : ∀ x a, 2 ≤ a.degree →
      (∀ s, ¬ (x = top s ∧ a = Finsupp.single (top (prev s)) (p ^ g s))) →
      ‖coeff a (W x)‖ < 1)
    (hWeq : ∀ s, ‖coeff (Finsupp.single (top (prev s)) (p ^ g s)) (W (top s))‖ = 1)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hE1 : ∀ x y, coeff (Finsupp.single y 1) (E x) = if y = x then 1 else 0)
    (hWE : ∀ x a, ‖coeff a ((W x).subst E) - coeff a (X x : MvPowerSeries σ K)‖ < 1)
    (s : S) (k : ℕ) :
    ‖coeff (Finsupp.single (top (prev^[k] s)) (p ^ ∑ j ∈ Finset.range k, g (prev^[j] s)))
      (E (top s))‖ = 1 := by
  induction k generalizing s with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, pow_zero, Function.iterate_zero, id_eq, hE1]
    simp only [↓reduceIte, norm_one]
  | succ k ih =>
    have hsum : ∑ j ∈ Finset.range (k + 1), g (prev^[j] s) =
        ∑ j ∈ Finset.range k, g (prev^[j] (prev s)) + g s :=
      Finset.sum_range_succ' (fun j ↦ g (prev^[j] s)) k
    have hexp : Finsupp.single (top (prev^[k + 1] s))
        (p ^ ∑ j ∈ Finset.range (k + 1), g (prev^[j] s)) =
        p ^ g s • Finsupp.single (top (prev^[k] (prev s)))
          (p ^ ∑ j ∈ Finset.range k, g (prev^[j] (prev s))) := by
      rw [Finsupp.smul_single, smul_eq_mul, hsum, pow_add, mul_comm, Function.iterate_succ_apply]
    have hdeg : 2 ≤ (Finsupp.single (top (prev^[k + 1] s))
        (p ^ ∑ j ∈ Finset.range (k + 1), g (prev^[j] s))).degree := by
      rw [Finsupp.degree_single, hsum]
      exact hp.out.two_le.trans (Nat.le_self_pow (by have := hg s; omega) p)
    rw [norm_coeff_exp_eq_one_iff hpK htop hg hW0 hW1 hWlt hWeq hE hE0 hWE s hdeg]
    exact ⟨_, hexp, ih (prev s)⟩

end Reduction

end Tate.ScaledExponential

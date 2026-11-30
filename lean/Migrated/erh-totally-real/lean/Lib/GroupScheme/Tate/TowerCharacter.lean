import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.LimitEndomorphism
import Mathlib

/-!
# The character of a tower of torsion points (node H1.G4, step S3)

Let `K` be a complete field with an ultrametric norm in which the prime `p` has norm `< 1`, and
let `σ` be a finite set of variables. A power series over `K` is *integral* if all its
coefficients have norm `≤ 1`.

The data are an integral family `Sp : σ → MvPowerSeries σ K` with constant terms zero (in the
application: multiplication by `p` on a formal group) and two sequences `V`, `T` of integral
series with constant term `1`, with `T 0 = 1`, which satisfy the relation

`(V (m + 1)).subst Sp * T (m + 1) ^ p = V (m + 1) ^ p * T m`.

The main theorem `exists_tower_character` constructs the integral series

`χ = lim_n ∏_{m < n} V (m + 1) ^ p ^ m`

(a coefficientwise limit) and proves: `χ` has constant term `1`; `χ.subst Sp = χ ^ p`; the linear
coefficients of `χ` are congruent to those of `V 1` modulo `p`; and at every point `ξ` of the
open unit polydisc at which the family `Sp` vanishes, `χ(ξ) * T_1(ξ) = V_1(ξ)` and
`χ(ξ) ^ p = 1`.

## Motivation (not formalised here)

For the Poincaré function `P(x, y)` of a symmetric line on an abelian scheme,
`V(x; y) := P(x, [p] y) / P(x, y) ^ p` is an integral unit series equal to `1` on both axes. For
a tower of points `[p] y_(m+1) = y_m`, `y_0 = 0`, put `V m := V(x; y_m)` and
`T m := V(y_m; x)`, series in `x` alone. They satisfy
`V_m([p] x) * T_m(x) ^ p = V_m(x) ^ p * T_(m-1)(x)`. Then
`χ := lim_n ∏_{m=1}^n V_m ^ (p ^ (m-1))` is an integral series with `χ ∘ [p] = χ ^ p`: the Weil
pairing with the tower.

## Main definitions

* `partialProd p V n`: the partial product `∏ m ∈ range n, V (m + 1) ^ p ^ m`.

## Main results

* `norm_choose_prime_pow_le_succ`, `norm_choose_prime_pow_le`: the binomial coefficient
  `(p ^ n).choose i`, `0 < i`, has norm `≤ ‖p‖ ^ (n + 1 - i)`.
* `norm_coeff_pow_prime_pow_sub_one_le_succ`, `norm_coeff_pow_prime_pow_sub_one_le`,
  `congrBelow_pow_prime_pow`: for an integral series `f` with constant term `1`, the
  coefficient of the monomial `a` in `f ^ p ^ n - 1` has norm `≤ ‖p‖ ^ (n + 1 - deg a)`.
* `exists_limit_series`: a sequence of integral series whose consecutive terms become congruent
  has a coefficientwise limit.
* `subst_partialProd_mul`: the functional equation of the partial products,
  `(Q n).subst Sp * T n ^ p ^ n = Q n ^ p`.
* `exists_tower_character`: the main theorem.
-/

open MvPowerSeries Filter Topology

open Tate.LimitEndomorphism

open Tate.Evaluation (term eval eval_mul eval_pow hasSum_eval norm_term_le norm_monomial_le
  exists_radius norm_eval_le_one norm_eval_sub_constantCoeff_le eval_subst eval_congr_point)

namespace Tate.TowerCharacter

variable {K : Type*} [NormedField K] {σ : Type*} (p : ℕ)

/-! ### The partial products -/

/-- The partial product `∏ m ∈ range n, V (m + 1) ^ p ^ m` of the tower. -/
noncomputable def partialProd (V : ℕ → MvPowerSeries σ K) (n : ℕ) : MvPowerSeries σ K :=
  ∏ m ∈ Finset.range n, V (m + 1) ^ p ^ m

/-- The empty partial product is `1`. -/
theorem partialProd_zero (V : ℕ → MvPowerSeries σ K) : partialProd p V 0 = 1 :=
  Finset.prod_range_zero _

/-- The partial product of order `n + 1` is that of order `n` times `V (n + 1) ^ p ^ n`. -/
theorem partialProd_succ (V : ℕ → MvPowerSeries σ K) (n : ℕ) :
    partialProd p V (n + 1) = partialProd p V n * V (n + 1) ^ p ^ n :=
  Finset.prod_range_succ _ n

/-- The partial product of order one is `V 1`. -/
theorem partialProd_one (V : ℕ → MvPowerSeries σ K) : partialProd p V 1 = V 1 := by
  simp [partialProd]

/-- If the series `V m` have constant term `1`, so have the partial products. -/
theorem constantCoeff_partialProd {V : ℕ → MvPowerSeries σ K}
    (hV0 : ∀ m, constantCoeff (V m) = 1) (n : ℕ) : constantCoeff (partialProd p V n) = 1 := by
  rw [partialProd, map_prod]
  exact Finset.prod_eq_one fun m _ ↦ by rw [map_pow, hV0, one_pow]

/-- **The functional equation of the partial products.** If
`(V (m + 1)).subst Sp * T (m + 1) ^ p = V (m + 1) ^ p * T m` for all `m` and `T 0 = 1`, then the
partial product `Q n` satisfies `(Q n).subst Sp * T n ^ p ^ n = Q n ^ p`. -/
theorem subst_partialProd_mul [Finite σ] {Sp : σ → MvPowerSeries σ K}
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0) {V T : ℕ → MvPowerSeries σ K} (hTz : T 0 = 1)
    (hrel : ∀ m, (V (m + 1)).subst Sp * T (m + 1) ^ p = V (m + 1) ^ p * T m) (n : ℕ) :
    (partialProd p V n).subst Sp * T n ^ p ^ n = partialProd p V n ^ p := by
  have hS := hasSubst_of_constantCoeff_zero hSp0
  induction n with
  | zero =>
    rw [partialProd_zero, hTz, one_pow, one_pow, mul_one, ← coe_substAlgHom hS, map_one]
  | succ n ih =>
    rw [partialProd_succ, subst_mul hS, subst_pow hS]
    calc (partialProd p V n).subst Sp * (V (n + 1)).subst Sp ^ p ^ n * T (n + 1) ^ p ^ (n + 1)
        = (partialProd p V n).subst Sp * ((V (n + 1)).subst Sp * T (n + 1) ^ p) ^ p ^ n := by
          ring
      _ = (partialProd p V n).subst Sp * T n ^ p ^ n * (V (n + 1) ^ p ^ n) ^ p := by
          rw [hrel n]
          ring
      _ = (partialProd p V n * V (n + 1) ^ p ^ n) ^ p := by
          rw [ih]
          ring

/-- The algebraic step of the induction for the values of the partial products: from
`q * t₁ = v₁ * t ^ p ^ k` and `t' ^ p = v ^ p * t` follows
`q * v ^ p ^ (k + 1) * t₁ = v₁ * t' ^ p ^ (k + 1)`. -/
theorem tower_step (k : ℕ) {q t₁ v₁ t t' v : K} (ih : q * t₁ = v₁ * t ^ p ^ k)
    (hrel : t' ^ p = v ^ p * t) : q * v ^ p ^ (k + 1) * t₁ = v₁ * t' ^ p ^ (k + 1) := by
  calc q * v ^ p ^ (k + 1) * t₁ = (q * t₁) * v ^ p ^ (k + 1) := by ring
    _ = v₁ * (v ^ p * t) ^ p ^ k := by
        rw [ih]
        ring
    _ = v₁ * t' ^ p ^ (k + 1) := by
        rw [← hrel]
        ring

variable [IsUltrametricDist K]

/-! ### Binomial coefficients of a power of `p` -/

/-- The binomial coefficient `(p ^ n).choose i` with `0 < i` has norm `≤ ‖p‖ ^ (n + 1 - i)`: it
is divisible by `p ^ (n - v)`, where `v < i` is the exponent of `p` in `i`. -/
theorem norm_choose_prime_pow_le_succ [Fact p.Prime] {n i : ℕ} (hi : 0 < i) :
    ‖((p ^ n).choose i : K)‖ ≤ ‖(p : K)‖ ^ (n + 1 - i) := by
  have hpr : p.Prime := Fact.out
  by_cases hin : i ≤ p ^ n
  · have hne : (p ^ n).choose i ≠ 0 := (Nat.choose_pos hin).ne'
    have hfac : n + 1 - i ≤ ((p ^ n).choose i).factorization p := by
      rw [Nat.factorization_choose_prime_pow hpr hin hi.ne']
      have := Nat.factorization_lt p hi.ne'
      omega
    obtain ⟨c, hc⟩ := (hpr.pow_dvd_iff_le_factorization hne).mpr hfac
    rw [hc, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (IsUltrametricDist.norm_natCast_le_one K c)
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hin), Nat.cast_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) _

/-- The binomial coefficient `(p ^ n).choose i` with `0 < i` has norm `≤ ‖p‖ ^ (n - i)`. -/
theorem norm_choose_prime_pow_le [Fact p.Prime] {n i : ℕ} (hi : 0 < i) :
    ‖((p ^ n).choose i : K)‖ ≤ ‖(p : K)‖ ^ (n - i) :=
  (norm_choose_prime_pow_le_succ p hi).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K p)
      (by omega))

/-! ### Powers of order `p ^ n` of series with constant term `1` -/

/-- For an integral series `f` with constant term `1`, the coefficient of the monomial `a` in
`f ^ p ^ n - 1` has norm `≤ ‖p‖ ^ (n + 1 - deg a)`. -/
theorem norm_coeff_pow_prime_pow_sub_one_le_succ [Fact p.Prime] {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hf0 : constantCoeff f = 1) (n : ℕ) (a : σ →₀ ℕ) :
    ‖coeff a (f ^ p ^ n - 1)‖ ≤ ‖(p : K)‖ ^ (n + 1 - a.degree) := by
  have hc1 : ‖(p : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K p
  obtain ⟨g, hfg⟩ : ∃ g, f = g + 1 := ⟨f - 1, (sub_add_cancel f 1).symm⟩
  subst hfg
  have hgi : ∀ b, ‖coeff b g‖ ≤ 1 := fun b ↦ by
    have h := norm_coeff_sub_le hf norm_coeff_one_le b
    rwa [add_sub_cancel_right] at h
  have hg0 : constantCoeff g = 0 := by simpa using hf0
  have hexp : (g + 1) ^ p ^ n - 1 = ∑ i ∈ Finset.range (p ^ n),
      g ^ (i + 1) * (C ((p ^ n).choose (i + 1) : K) : MvPowerSeries σ K) := by
    rw [add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, map_natCast]
    rw [add_sub_cancel_right]
  rw [hexp, map_sum]
  refine norm_sum_le_of_le (pow_nonneg (norm_nonneg _) _) _ fun i _ ↦ ?_
  rw [coeff_mul_C, norm_mul]
  by_cases hia : a.degree < i + 1
  · have h0 : coeff a (g ^ (i + 1)) = 0 :=
      coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hia)
        (le_order_pow_of_constantCoeff_eq_zero (i + 1) hg0))
    rw [h0, norm_zero, zero_mul]
    exact pow_nonneg (norm_nonneg _) _
  · calc ‖coeff a (g ^ (i + 1))‖ * ‖((p ^ n).choose (i + 1) : K)‖
        ≤ 1 * ‖(p : K)‖ ^ (n + 1 - (i + 1)) :=
          mul_le_mul (norm_coeff_pow_le hgi _ a)
            (norm_choose_prime_pow_le_succ p (Nat.succ_pos i)) (norm_nonneg _) zero_le_one
      _ = ‖(p : K)‖ ^ (n + 1 - (i + 1)) := one_mul _
      _ ≤ ‖(p : K)‖ ^ (n + 1 - a.degree) :=
          pow_le_pow_of_le_one (norm_nonneg _) hc1 (by omega)

/-- For an integral series `f` with constant term `1`, the coefficient of the monomial `a` in
`f ^ p ^ n - 1` has norm `≤ ‖p‖ ^ (n - deg a)`. -/
theorem norm_coeff_pow_prime_pow_sub_one_le [Fact p.Prime] {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hf0 : constantCoeff f = 1) (n : ℕ) (a : σ →₀ ℕ) :
    ‖coeff a (f ^ p ^ n - 1)‖ ≤ ‖(p : K)‖ ^ (n - a.degree) :=
  (norm_coeff_pow_prime_pow_sub_one_le_succ p hf hf0 n a).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K p)
      (by omega))

/-- For an integral series `f` with constant term `1` and `N + m ≤ n + 2`, the series
`f ^ p ^ n` is congruent to `1` up to `‖p‖ ^ N` below the degree `m`. -/
theorem congrBelow_pow_prime_pow [Fact p.Prime] {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hf0 : constantCoeff f = 1) {N m n : ℕ} (hn : N + m ≤ n + 2) :
    CongrBelow (‖(p : K)‖ ^ N) m (f ^ p ^ n) 1 := fun a ha ↦ by
  rw [← map_sub]
  exact (norm_coeff_pow_prime_pow_sub_one_le_succ p hf hf0 n a).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K p)
      (by omega))

/-- The partial products of a sequence of integral series are integral. -/
theorem norm_coeff_partialProd_le {V : ℕ → MvPowerSeries σ K} (hV : ∀ m a, ‖coeff a (V m)‖ ≤ 1)
    (n : ℕ) (a : σ →₀ ℕ) : ‖coeff a (partialProd p V n)‖ ≤ 1 :=
  norm_coeff_prod_le _ (fun _ _ ↦ norm_coeff_pow_le (hV _) _) a

/-- For integral series `V m` with constant term `1` and `N + m ≤ n + 2`, the partial products
of the orders `n + 1` and `n` are congruent up to `‖p‖ ^ N` below the degree `m`. -/
theorem congrBelow_partialProd_succ [Fact p.Prime] {V : ℕ → MvPowerSeries σ K}
    (hV : ∀ m a, ‖coeff a (V m)‖ ≤ 1) (hV0 : ∀ m, constantCoeff (V m) = 1) {N m n : ℕ}
    (hn : N + m ≤ n + 2) :
    CongrBelow (‖(p : K)‖ ^ N) m (partialProd p V (n + 1)) (partialProd p V n) := by
  have hε : 0 ≤ ‖(p : K)‖ ^ N := pow_nonneg (norm_nonneg _) N
  have h := congrBelow_mul hε (norm_coeff_partialProd_le p hV n)
    (norm_coeff_pow_le (hV (n + 1)) (p ^ n)) (congrBelow_refl hε m (partialProd p V n))
    (congrBelow_pow_prime_pow p (hV (n + 1)) (hV0 (n + 1)) hn)
  rwa [mul_one, ← partialProd_succ] at h

/-- For integral series `V m` with constant term `1`, every partial product of order `≥ 1` is
congruent to `V 1` up to `‖p‖` below the degree `2`: the constant and the linear coefficients
agree modulo `p`. -/
theorem congrBelow_partialProd_one [Fact p.Prime] {V : ℕ → MvPowerSeries σ K}
    (hV : ∀ m a, ‖coeff a (V m)‖ ≤ 1) (hV0 : ∀ m, constantCoeff (V m) = 1) (n : ℕ)
    (hn : 1 ≤ n) : CongrBelow ‖(p : K)‖ 2 (partialProd p V n) (V 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [partialProd_one]
    exact congrBelow_refl (norm_nonneg _) 2 _
  | succ n _ ih =>
    have h := congrBelow_partialProd_succ p hV hV0 (N := 1) (m := 2) (n := n) (by omega)
    rw [pow_one] at h
    exact congrBelow_trans h ih

/-! ### Coefficientwise limits of sequences of integral series -/

/-- A sequence of integral series whose consecutive terms are eventually congruent up to
`c ^ N` below every degree (`0 ≤ c < 1`) has a coefficientwise limit: an integral series to
which the coefficients of the sequence converge, and which is eventually congruent to the terms
of the sequence. -/
theorem exists_limit_series [CompleteSpace K] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {f : ℕ → MvPowerSeries σ K} (hf : ∀ n a, ‖coeff a (f n)‖ ≤ 1)
    (h : ∀ N m, ∃ n₀, ∀ n ≥ n₀, CongrBelow (c ^ N) m (f (n + 1)) (f n)) :
    ∃ G : MvPowerSeries σ K, (∀ a, ‖coeff a G‖ ≤ 1) ∧
      (∀ a, Tendsto (fun n ↦ coeff a (f n)) atTop (𝓝 (coeff a G))) ∧
      ∀ N m, ∃ n₀, ∀ n ≥ n₀, CongrBelow (c ^ N) m G (f n) := by
  have key : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ n' ≥ n₀, ∀ a : σ →₀ ℕ, a.degree < m →
      ‖coeff a (f n) - coeff a (f n')‖ ≤ c ^ N := by
    intro N m
    obtain ⟨n₀, hn₀⟩ := h N m
    exact ⟨n₀, fun n hn n' hn' a ha ↦
      norm_sub_le_of_forall_succ (pow_nonneg hc0 N) (x := fun n ↦ coeff a (f n))
        (fun k hk ↦ hn₀ k hk a ha) n hn n' hn'⟩
  have hcau : ∀ a : σ →₀ ℕ, CauchySeq fun n ↦ coeff a (f n) := by
    intro a
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
    obtain ⟨n₀, hn₀⟩ := key N (a.degree + 1)
    refine ⟨n₀, fun n hn n' hn' ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hn₀ n hn n' hn' a (Nat.lt_succ_self _)).trans_lt hN
  choose G hG using fun a ↦ cauchySeq_tendsto_of_complete (hcau a)
  refine ⟨G, fun a ↦ ?_, hG, fun N m ↦ ?_⟩
  · exact le_of_tendsto' (hG a).norm fun n ↦ hf n a
  · obtain ⟨n₀, hn₀⟩ := key N m
    refine ⟨n₀, fun n hn a ha ↦ ?_⟩
    have ht : Tendsto (fun n' ↦ ‖coeff a (f n') - coeff a (f n)‖) atTop
        (𝓝 ‖G a - coeff a (f n)‖) := ((hG a).sub_const _).norm
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨n₀, fun n' hn' ↦ hn₀ n' hn' n hn a ha⟩)

/-! ### Powers of order `p ^ k` of elements close to `1` -/

/-- If `‖w‖ ≤ 1`, then `w ^ j - 1` has norm at most that of `w - 1`. -/
theorem norm_pow_sub_one_le {w : K} (hw : ‖w‖ ≤ 1) (j : ℕ) : ‖w ^ j - 1‖ ≤ ‖w - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) (norm_sum_le_of_le zero_le_one _ fun i _ ↦ ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hw

/-- If `‖w - 1‖ ≤ θ ≤ ρ ≤ 1` and `‖p‖ ≤ ρ`, then `‖w ^ p - 1‖ ≤ θ * ρ`. -/
theorem norm_pow_prime_sub_one_le {w : K} {θ ρ : ℝ} (hρ1 : ρ ≤ 1) (hpρ : ‖(p : K)‖ ≤ ρ)
    (hθρ : θ ≤ ρ) (hw : ‖w - 1‖ ≤ θ) : ‖w ^ p - 1‖ ≤ θ * ρ := by
  have hw1 : ‖w‖ ≤ 1 := by
    have h := LimitEndomorphism.norm_add_le_of_le (hw.trans (hθρ.trans hρ1))
      (norm_one : ‖(1 : K)‖ = 1).le
    rwa [sub_add_cancel] at h
  have hsum : ‖∑ i ∈ Finset.range p, w ^ i‖ ≤ ρ := by
    have e : ∑ i ∈ Finset.range p, w ^ i = ∑ i ∈ Finset.range p, (w ^ i - 1) + (p : K) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        sub_add_cancel]
    rw [e]
    exact norm_add_le_of_le (norm_sum_le_of_le ((norm_nonneg _).trans hpρ) _ fun i _ ↦
      ((norm_pow_sub_one_le hw1 i).trans hw).trans hθρ) hpρ
  rw [← mul_geom_sum, norm_mul]
  exact mul_le_mul hw hsum (norm_nonneg _) ((norm_nonneg _).trans hw)

/-- If `‖w - 1‖ ≤ ρ` with `0 ≤ ρ ≤ 1` and `‖p‖ ≤ ρ`, then `‖w ^ p ^ k - 1‖ ≤ ρ ^ (k + 1)`. -/
theorem norm_pow_prime_pow_sub_one_le {w : K} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hpρ : ‖(p : K)‖ ≤ ρ) (hw : ‖w - 1‖ ≤ ρ) (k : ℕ) : ‖w ^ p ^ k - 1‖ ≤ ρ ^ (k + 1) := by
  induction k with
  | zero => rwa [pow_zero, pow_one, zero_add, pow_one]
  | succ k ih =>
    rw [pow_succ p k, pow_mul, pow_succ ρ (k + 1)]
    exact norm_pow_prime_sub_one_le p hρ1 hpρ (pow_le_of_le_one hρ0 hρ1 (Nat.succ_ne_zero k)) ih

/-! ### Values at points -/

section Complete

variable [CompleteSpace K] [Finite σ]

/-- The value of an integral series at the origin is its constant term. -/
theorem eval_zero_point {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1) :
    eval (fun _ : σ ↦ (0 : K)) f = constantCoeff f := by
  have h := norm_eval_sub_constantCoeff_le (ξ := fun _ : σ ↦ (0 : K)) hf
    (fun _ ↦ by rw [norm_zero]; exact zero_lt_one) le_rfl fun a ha ↦
      (norm_term_le hf (fun _ ↦ norm_zero.le) a).trans_eq
        (zero_pow ((Finsupp.degree_eq_zero_iff a).not.mpr ha))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- If the integral family `Sp` with constant terms zero vanishes at the point `ξ`, the value
at `ξ` of `g.subst Sp`, for an integral series `g`, is the constant term of `g`. -/
theorem eval_subst_of_eval_eq_zero {Sp : σ → MvPowerSeries σ K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    {g : MvPowerSeries σ K} (hg : ∀ a, ‖coeff a g‖ ≤ 1) {ξ : σ → K} (hξ : ∀ x, ‖ξ x‖ < 1)
    (hξ0 : ∀ i, eval ξ (Sp i) = 0) : eval ξ (g.subst Sp) = constantCoeff g :=
  (eval_subst hSp hSp0 hg hξ).trans ((eval_congr_point hξ0 g).trans (eval_zero_point hg))

/-- The value of an integral series with constant term `1` at a point whose coordinates have
norm `≤ ρ` is within `ρ` of `1`. -/
theorem norm_eval_sub_one_le {ξ : σ → K} {ρ : ℝ} (hξ : ∀ x, ‖ξ x‖ < 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hρ : ∀ x, ‖ξ x‖ ≤ ρ) {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hf0 : constantCoeff f = 1) : ‖eval ξ f - 1‖ ≤ ρ := by
  have h := norm_eval_sub_constantCoeff_le hf hξ hρ0 fun a ha ↦
    (norm_term_le hf hρ a).trans
      (pow_le_of_le_one hρ0 hρ1 ((Finsupp.degree_eq_zero_iff a).not.mpr ha))
  rwa [hf0] at h

/-- If two integral series are congruent up to `ε` below the degree `N` and the coordinates of
the point `ξ` have norm `≤ ρ` with `ρ ^ N ≤ ε`, their values at `ξ` differ by at most `ε`. -/
theorem norm_eval_sub_eval_le {ξ : σ → K} {ρ ε : ℝ} (hξ : ∀ x, ‖ξ x‖ < 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hρ : ∀ x, ‖ξ x‖ ≤ ρ) {f g : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) {N : ℕ} (hρN : ρ ^ N ≤ ε) (h : CongrBelow ε N f g) :
    ‖eval ξ f - eval ξ g‖ ≤ ε := by
  have hε : 0 ≤ ε := (pow_nonneg hρ0 N).trans hρN
  have hs := (hasSum_eval hf hξ).sub (hasSum_eval hg hξ)
  rw [← hs.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε fun a ↦ ?_
  have key : ‖term ξ f a - term ξ g a‖ ≤ ε := by
    by_cases ha : a.degree < N
    · have e : term ξ f a - term ξ g a =
          (coeff a f - coeff a g) * a.prod fun x n ↦ ξ x ^ n := by
        rw [term, term, sub_mul]
      rw [e, norm_mul]
      calc ‖coeff a f - coeff a g‖ * ‖a.prod fun x n ↦ ξ x ^ n‖ ≤ ε * 1 :=
            mul_le_mul (h a ha) ((norm_monomial_le hρ a).trans (pow_le_one₀ hρ0 hρ1))
              (norm_nonneg _) hε
        _ = ε := mul_one ε
    · have hle : ρ ^ a.degree ≤ ε := (pow_le_pow_of_le_one hρ0 hρ1 (not_lt.mp ha)).trans hρN
      exact norm_sub_le_of_le ((norm_term_le hf hρ a).trans hle)
        ((norm_term_le hg hρ a).trans hle)
  exact key

/-- The values of the partial products at a point `ξ` at which the family `Sp` vanishes:
`Q_(k+1)(ξ) * T_1(ξ) = V_1(ξ) * T_(k+1)(ξ) ^ p ^ k`. -/
theorem eval_partialProd_succ_mul {Sp : σ → MvPowerSeries σ K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    {V T : ℕ → MvPowerSeries σ K} (hV : ∀ m a, ‖coeff a (V m)‖ ≤ 1)
    (hV0 : ∀ m, constantCoeff (V m) = 1) (hT : ∀ m a, ‖coeff a (T m)‖ ≤ 1)
    (hrel : ∀ m, (V (m + 1)).subst Sp * T (m + 1) ^ p = V (m + 1) ^ p * T m) {ξ : σ → K}
    (hξ : ∀ x, ‖ξ x‖ < 1) (hξ0 : ∀ i, eval ξ (Sp i) = 0) (k : ℕ) :
    eval ξ (partialProd p V (k + 1)) * eval ξ (T 1) =
      eval ξ (V 1) * eval ξ (T (k + 1)) ^ p ^ k := by
  have hrelξ : ∀ m, eval ξ (T (m + 1)) ^ p = eval ξ (V (m + 1)) ^ p * eval ξ (T m) := by
    intro m
    have h := congrArg (eval ξ) (hrel m)
    rw [eval_mul (norm_coeff_subst_le (hV (m + 1)) hSp hSp0) (norm_coeff_pow_le (hT (m + 1)) p)
        hξ, eval_subst_of_eval_eq_zero hSp hSp0 (hV (m + 1)) hξ hξ0, hV0 (m + 1), one_mul,
      eval_pow (hT (m + 1)) hξ, eval_mul (norm_coeff_pow_le (hV (m + 1)) p) (hT m) hξ,
      eval_pow (hV (m + 1)) hξ] at h
    exact h
  induction k with
  | zero => rw [partialProd_one, pow_zero, pow_one]
  | succ k ih =>
    rw [partialProd_succ, eval_mul (norm_coeff_partialProd_le p hV (k + 1))
      (norm_coeff_pow_le (hV (k + 1 + 1)) (p ^ (k + 1))) hξ, eval_pow (hV (k + 1 + 1)) hξ]
    exact tower_step p k ih (hrelξ (k + 1))

end Complete

/-! ### The main theorem -/

/-- **The character of a tower.** Let `Sp` be an integral family with constant terms zero and
`V`, `T` two sequences of integral series with constant term `1` such that `T 0 = 1` and
`(V (m + 1)).subst Sp * T (m + 1) ^ p = V (m + 1) ^ p * T m` for all `m`. Then there is an
integral series `χ` with constant term `1` (the coefficientwise limit of the products
`∏ m ∈ range n, V (m + 1) ^ p ^ m`) such that `χ.subst Sp = χ ^ p`, the linear coefficients of
`χ` are congruent to those of `V 1` modulo `p`, and at every point `ξ` of the open unit
polydisc at which the family `Sp` vanishes, `χ(ξ) * T_1(ξ) = V_1(ξ)` and `χ(ξ) ^ p = 1`. -/
theorem exists_tower_character [CompleteSpace K] [Finite σ] [Fact p.Prime]
    (hpK : ‖(p : K)‖ < 1) {Sp : σ → MvPowerSeries σ K} (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0) {V T : ℕ → MvPowerSeries σ K}
    (hV : ∀ m a, ‖coeff a (V m)‖ ≤ 1) (hV0 : ∀ m, constantCoeff (V m) = 1)
    (hT : ∀ m a, ‖coeff a (T m)‖ ≤ 1) (hT0 : ∀ m, constantCoeff (T m) = 1) (hTz : T 0 = 1)
    (hrel : ∀ m, (V (m + 1)).subst Sp * T (m + 1) ^ p = V (m + 1) ^ p * T m) :
    ∃ χ : MvPowerSeries σ K, (∀ a, ‖coeff a χ‖ ≤ 1) ∧ constantCoeff χ = 1 ∧
      χ.subst Sp = χ ^ p ∧
      (∀ z : σ, ‖coeff (Finsupp.single z 1) χ - coeff (Finsupp.single z 1) (V 1)‖ ≤
        ‖(p : K)‖) ∧
      ∀ ξ : σ → K, (∀ x, ‖ξ x‖ < 1) → (∀ i, eval ξ (Sp i) = 0) →
        eval ξ χ * eval ξ (T 1) = eval ξ (V 1) ∧ eval ξ χ ^ p = 1 := by
  have hc0 : 0 ≤ ‖(p : K)‖ := norm_nonneg _
  have hQ : ∀ n a, ‖coeff a (partialProd p V n)‖ ≤ 1 := norm_coeff_partialProd_le p hV
  obtain ⟨χ, hχ, hlimχ, hcongr⟩ := exists_limit_series hc0 hpK hQ fun N m ↦
    ⟨N + m, fun n hn ↦ congrBelow_partialProd_succ p hV hV0 (hn.trans (Nat.le_add_right _ _))⟩
  have hχ0 : constantCoeff χ = 1 := by
    have ht := hlimχ 0
    have h1 : (fun n ↦ coeff 0 (partialProd p V n)) = fun _ ↦ (1 : K) :=
      funext fun n ↦ constantCoeff_partialProd p hV0 n
    rw [h1] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hfun : χ.subst Sp = χ ^ p := by
    refine eq_of_forall_congrBelow hc0 hpK fun N m ↦ ?_
    obtain ⟨n₀, hn₀⟩ := hcongr N m
    obtain ⟨n, hn1, hn2⟩ : ∃ n, n₀ ≤ n ∧ N + m ≤ n + 2 :=
      ⟨max n₀ (N + m), le_max_left _ _, (le_max_right _ _).trans (Nat.le_add_right _ _)⟩
    have hε : 0 ≤ ‖(p : K)‖ ^ N := pow_nonneg hc0 N
    have hχn : CongrBelow (‖(p : K)‖ ^ N) m χ (partialProd p V n) := hn₀ n hn1
    have h1 : CongrBelow (‖(p : K)‖ ^ N) m (χ.subst Sp) ((partialProd p V n).subst Sp) :=
      congrBelow_subst hε (hQ n) hSp hSp0 hSp hSp0 hχn fun i ↦ congrBelow_refl hε m _
    have h2 : CongrBelow (‖(p : K)‖ ^ N) m (χ ^ p) (partialProd p V n ^ p) :=
      congrBelow_pow hε hχ (hQ n) hχn p
    have h3 : CongrBelow (‖(p : K)‖ ^ N) m ((partialProd p V n).subst Sp * T n ^ p ^ n)
        ((partialProd p V n).subst Sp * 1) :=
      congrBelow_mul hε (norm_coeff_subst_le (hQ n) hSp hSp0) (norm_coeff_pow_le (hT n) _)
        (congrBelow_refl hε m _) (congrBelow_pow_prime_pow p (hT n) (hT0 n) hn2)
    rw [subst_partialProd_mul p hSp0 hTz hrel n, mul_one] at h3
    exact congrBelow_trans h1 (congrBelow_trans (congrBelow_symm h3) (congrBelow_symm h2))
  refine ⟨χ, hχ, hχ0, hfun, fun z ↦ ?_, fun ξ hξ hξ0 ↦ ⟨?_, ?_⟩⟩
  · have ht : Tendsto (fun n ↦ ‖coeff (Finsupp.single z 1) (partialProd p V n) -
        coeff (Finsupp.single z 1) (V 1)‖) atTop
        (𝓝 ‖coeff (Finsupp.single z 1) χ - coeff (Finsupp.single z 1) (V 1)‖) :=
      ((hlimχ (Finsupp.single z 1)).sub_const _).norm
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨1, fun n hn ↦
      congrBelow_partialProd_one p hV hV0 n hn _
        ((Finsupp.degree_single z 1).trans_lt one_lt_two)⟩)
  · obtain ⟨r, -, hr1, hr⟩ := exists_radius hξ
    obtain ⟨ρ, hρ0, hρ1, hcρ, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ‖(p : K)‖ ≤ ρ ∧ ∀ x, ‖ξ x‖ ≤ ρ :=
      ⟨max ‖(p : K)‖ r, le_max_of_le_left hc0, max_lt hpK hr1, le_max_left _ _,
        fun x ↦ (hr x).trans (le_max_right _ _)⟩
    have hb : ∀ N : ℕ, ‖eval ξ χ * eval ξ (T 1) - eval ξ (V 1)‖ ≤ ρ ^ N := by
      intro N
      obtain ⟨n₀, hn₀⟩ := hcongr N N
      obtain ⟨k, hk1, hk2⟩ : ∃ k, n₀ ≤ k + 1 ∧ N ≤ k :=
        ⟨max n₀ N, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
      have hε : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
      have h1 : ‖eval ξ χ - eval ξ (partialProd p V (k + 1))‖ ≤ ρ ^ N :=
        norm_eval_sub_eval_le hξ hρ0 hρ1.le hρ hχ (hQ (k + 1)) le_rfl
          (congrBelow_mono (pow_le_pow_left₀ hc0 hcρ N) (hn₀ (k + 1) hk1))
      have h2 : ‖eval ξ (T (k + 1)) ^ p ^ k - 1‖ ≤ ρ ^ N :=
        (norm_pow_prime_pow_sub_one_le p hρ0 hρ1.le hcρ
          (norm_eval_sub_one_le hξ hρ0 hρ1.le hρ (hT (k + 1)) (hT0 (k + 1))) k).trans
          (pow_le_pow_of_le_one hρ0 hρ1.le (by omega))
      have e : eval ξ χ * eval ξ (T 1) - eval ξ (V 1) =
          (eval ξ χ - eval ξ (partialProd p V (k + 1))) * eval ξ (T 1) +
            eval ξ (V 1) * (eval ξ (T (k + 1)) ^ p ^ k - 1) := by
        have h := eval_partialProd_succ_mul p hSp hSp0 hV hV0 hT hrel hξ hξ0 k
        linear_combination h
      rw [e]
      refine norm_add_le_of_le ?_ ?_
      · rw [norm_mul]
        exact (mul_le_mul h1 (norm_eval_le_one (hT 1) hξ) (norm_nonneg _) hε).trans_eq
          (mul_one _)
      · rw [norm_mul]
        exact (mul_le_mul (norm_eval_le_one (hV 1) hξ) h2 (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _)
    have h0 : ‖eval ξ χ * eval ξ (T 1) - eval ξ (V 1)‖ ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1) hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  · have h := congrArg (eval ξ) hfun
    rw [eval_subst_of_eval_eq_zero hSp hSp0 hχ hξ hξ0, hχ0, eval_pow hχ hξ] at h
    exact h.symm

end Tate.TowerCharacter

import Lib.GroupScheme.Tate.WeightedNorm
import Lib.GroupScheme.Tate.CharacterReduction
import Lib.GroupScheme.Tate.ScaledLogarithm
import Mathlib

/-!
# An integral multiplicative series is congruent to one modulo `ϖ` (node H1.R-X2)

Source: `h1-full-proof-audit.md`, §3, lines 138–149, by another route: no logarithm, no
exponential. There an integral character `χ` in the scaled coordinates is written
`χ = 1 + ϖ ψ` with `ϖ ^ (p - 1) = -p` and `ψ` integral, and equation (4) is the congruence
`ψ - ψ ^ p ≡ ∑ b̂ Z` modulo `ϖ`. The audit obtains both from `log χ` and `exp (p log χ)`. This
file obtains both directly from the functional equation `χ ∘ [p] = χ ^ p`.

Let `K` be an ultrametric normed field, `σ` a finite type and `p` a prime number. The data are

* a series `f` in the variables `σ` over `K` with coefficients of norm at most one and constant
  coefficient zero (think of `f = χ - 1`);
* a family `W : σ → MvPowerSeries σ K` of series with coefficients of norm at most one, with
  `W x ≡ X x` modulo degree 2 (think of `[p] = p · W` in the scaled coordinates);
* the functional equation `(1 + f) ^ p = 1 + f ∘ (p · W)`.

## Main results

* `norm_coeff_pow_le_norm_p` (Theorem A): every coefficient `c` of `f` satisfies
  `‖c‖ ^ (p - 1) ≤ ‖p‖`. The functional equation and the binomial theorem bound every
  coefficient of `f ^ p` by `‖p‖` times a coefficient of `f` of no larger degree, and
  `Tate.WeightedNorm.norm_coeff_pow_le` turns this into the bound for `f`.
* `norm_coeff_psi_sub_pow_sub_le` (Theorem B): if moreover `ϖ ^ (p - 1) = -p` and `p ≠ 0` in
  `K`, then `ψ = ϖ⁻¹ · f` has coefficients of norm at most one, and for every monomial `m` the
  coefficient of `m` in `ψ - ψ ^ p` differs from that of `∑ x, (coeff (X x) ψ) · W x` by an
  element of norm at most `‖ϖ‖`. This is equation (4) of the audit.

## Auxiliary results

* `ne_zero_of_pow_eq`, `norm_pow_eq`, `norm_lt_one`, `norm_le_one`, `norm_natCast_le`: the
  element `ϖ` is not zero, `‖ϖ‖ ^ (p - 1) = ‖p‖`, `‖ϖ‖ < 1` when `‖p‖ < 1`, `‖ϖ‖ ≤ 1` and
  `‖p‖ ≤ ‖ϖ‖`.
* `coeff_subst_smul`: the coefficient formula of `Tate.ScaledLogarithm.coeff_subst_mulPi` for
  the substitution `π0 · W`.
* `norm_coeff_subst_le`, `norm_coeff_subst_sub_le`: the two estimates for the coefficients of
  `g ∘ (π0 · W)`.
-/

open MvPowerSeries

namespace Tate.CharacterCongruence

open Tate.WeightedNorm Tate.CharacterReduction Tate.ScaledLogarithm

variable {K : Type*} [NormedField K]

/-! ### The element `ϖ` with `ϖ ^ (p - 1) = -p` -/

/-- If `p` is a prime number which is not zero in `K` and `ϖ ^ (p - 1) = -p`, then `ϖ` is not
zero. -/
lemma ne_zero_of_pow_eq {p : ℕ} (hp : p.Prime) (hp0 : (p : K) ≠ 0) {ϖ : K}
    (hϖ : ϖ ^ (p - 1) = -(p : K)) : ϖ ≠ 0 := by
  rintro rfl
  rw [zero_pow (by have := hp.two_le; omega)] at hϖ
  exact hp0 (neg_eq_zero.mp hϖ.symm)

/-- If `ϖ ^ (p - 1) = -p` then `‖ϖ‖ ^ (p - 1) = ‖p‖`. -/
lemma norm_pow_eq {p : ℕ} {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K)) :
    ‖ϖ‖ ^ (p - 1) = ‖(p : K)‖ := by
  rw [← norm_pow, hϖ, norm_neg]

/-- If `ϖ ^ (p - 1) = -p` and `‖p‖ < 1` then `‖ϖ‖ < 1`. -/
lemma norm_lt_one {p : ℕ} (hp1 : ‖(p : K)‖ < 1) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K)) :
    ‖ϖ‖ < 1 := by
  by_contra h
  have h1 : 1 ≤ ‖ϖ‖ ^ (p - 1) := one_le_pow₀ (not_lt.mp h)
  rw [norm_pow_eq hϖ] at h1
  exact absurd hp1 (not_lt.mpr h1)

variable [IsUltrametricDist K]

/-- If `p` is a prime number and `ϖ ^ (p - 1) = -p` in an ultrametric normed field, then
`‖ϖ‖ ≤ 1`. -/
lemma norm_le_one {p : ℕ} (hp : p.Prime) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K)) : ‖ϖ‖ ≤ 1 := by
  by_contra h
  have h1 : 1 < ‖ϖ‖ ^ (p - 1) :=
    one_lt_pow₀ (not_le.mp h) (by have := hp.two_le; omega)
  rw [norm_pow_eq hϖ] at h1
  exact absurd (IsUltrametricDist.norm_natCast_le_one K p) (not_le.mpr h1)

/-- If `p` is a prime number and `ϖ ^ (p - 1) = -p` in an ultrametric normed field, then
`‖p‖ ≤ ‖ϖ‖`. -/
lemma norm_natCast_le {p : ℕ} (hp : p.Prime) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K)) :
    ‖(p : K)‖ ≤ ‖ϖ‖ := by
  rw [← norm_pow_eq hϖ]
  have h := pow_le_pow_of_le_one (norm_nonneg ϖ) (norm_le_one hp hϖ)
    (show 1 ≤ p - 1 by have := hp.two_le; omega)
  rwa [pow_one] at h

/-! ### Ultrametric estimates -/

/-- In an ultrametric normed field, a finite sum of elements of norm at most `c ≥ 0` has norm at
most `c`. -/
lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (g : ι → K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ‖g i‖ ≤ c) : ‖∑ i ∈ s, g i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

/-- In an ultrametric normed field, `‖a - b‖ ≤ max ‖a‖ ‖b‖`. -/
lemma norm_sub_le_max (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have h := IsUltrametricDist.norm_add_le_max a (-b)
  rwa [norm_neg, ← sub_eq_add_neg] at h

variable {σ : Type*}

/-- If `‖ϖ‖ ≤ 1` and `ψ` has coefficients of norm at most one, the error term `binomErr p ϖ ψ`
of the binomial expansion of `(1 + ϖ ψ) ^ p` has coefficients of norm at most one. -/
lemma norm_coeff_binomErr_le_one (p : ℕ) {ϖ : K} (hϖ1 : ‖ϖ‖ ≤ 1) {ψ : MvPowerSeries σ K}
    (hψ : ∀ a, ‖coeff a ψ‖ ≤ 1) (m : σ →₀ ℕ) : ‖coeff m (binomErr p ϖ ψ)‖ ≤ 1 := by
  rw [binomErr, map_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun k _ ↦ ?_
  rw [coeff_C_mul, norm_mul, norm_mul, norm_pow]
  have h1 : ‖((p.choose (k + 2) / p : ℕ) : K)‖ * ‖ϖ‖ ^ k ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans (pow_le_one₀ (norm_nonneg _) hϖ1)
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (norm_coeff_pow_le_one hψ _ m)

/-! ### The substitution `π0 · W` -/

variable [Fintype σ] [DecidableEq σ] {W : σ → MvPowerSeries σ K}

omit [NormedField K] [IsUltrametricDist K] [Fintype σ] in
/-- If `W x ≡ X x` modulo degree 2, the series `W x - X x` has no terms of degree `≤ 1`. -/
lemma coeff_sub_X_eq_zero {K : Type*} [CommRing K] {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (i : σ) (d : σ →₀ ℕ) (hd : d.degree ≤ 1) : coeff d (W i - X i) = 0 := by
  rcases Nat.lt_or_ge d.degree 1 with h | h
  · have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    rw [hd0, coeff_zero_eq_constantCoeff_apply, map_sub, hW0, constantCoeff_X, sub_zero]
  · obtain ⟨y, rfl⟩ := exists_eq_single_of_degree_eq_one (le_antisymm hd h)
    rw [map_sub, hW1, coeff_X]
    simp only [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), sub_self]

omit [IsUltrametricDist K] in
/-- For the identity matrix and the nonlinear part `W - X`, the series `companion` of
`Tate.ScaledLogarithm` is `W`. -/
lemma companion_one (W : σ → MvPowerSeries σ K) (s : σ) :
    companion (1 : Matrix σ σ K) (fun x ↦ W x - X x) s = W s := by
  have h : ∑ k, C ((1 : Matrix σ σ K) s k) * (X k : MvPowerSeries σ K) = X s := by
    rw [Finset.sum_eq_single s]
    · rw [Matrix.one_apply_eq, map_one, one_mul]
    · intro k _ hk
      rw [Matrix.one_apply_ne (Ne.symm hk), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ s) h
  rw [companion, h]
  exact add_sub_cancel _ _

/-- If the series `W x` have coefficients of norm at most one, so has every monomial in them:
the series `monomialSubst 1 (W - X) e` is the product of the `W s ^ e s`. -/
lemma norm_coeff_monomialSubst_le_one (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1) (e a : σ →₀ ℕ) :
    ‖coeff a (monomialSubst (1 : Matrix σ σ K) (fun x ↦ W x - X x) e)‖ ≤ 1 := by
  simp only [monomialSubst, companion_one, Finsupp.prod]
  revert a
  refine Finset.prod_induction _ (fun g : MvPowerSeries σ K ↦ ∀ a, ‖coeff a g‖ ≤ 1)
    (fun g h hg hh ↦ norm_coeff_mul_le_one hg hh) (fun a ↦ ?_)
    (fun s _ ↦ norm_coeff_pow_le_one (hW s) _)
  rw [coeff_one]
  split_ifs
  · simp
  · simp

omit [IsUltrametricDist K] in
/-- The coefficient of a monomial `m` in `g ∘ (π0 · W)`, for `W x ≡ X x` modulo degree 2: the
finite sum, over the exponents `e` of degree `k ≤ |m|`, of `π0 ^ k` times the coefficient of `m`
in the monomial `W ^ e` times the coefficient of `e` in `g`. -/
lemma coeff_subst_smul (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (π0 : K) (g : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    coeff m (g.subst fun x ↦ C π0 * W x) =
      ∑ k ∈ Finset.range (m.degree + 1), ∑ e ∈ degreeFinset σ k,
        π0 ^ k * (coeff m (monomialSubst (1 : Matrix σ σ K) (fun x ↦ W x - X x) e) *
          coeff e g) := by
  have h := coeff_subst_mulPi (π0 := π0) (M := (1 : Matrix σ σ K))
    (coeff_sub_X_eq_zero hW0 hW1) (RingHom.id K) g m
  simp only [MvPowerSeries.map_id, RingHom.id_apply, mulPi, companion_one] at h
  exact h

/-- First estimate for the substitution `π0 · W` with `‖π0‖ ≤ 1`: if `g` has constant
coefficient zero and its coefficients of degree at most `|m|` have norm at most `B`, then the
coefficient of `m` in `g ∘ (π0 · W)` has norm at most `‖π0‖ · B`. -/
lemma norm_coeff_subst_le (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1)
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    {π0 : K} (hπ : ‖π0‖ ≤ 1) {g : MvPowerSeries σ K} (hg0 : constantCoeff g = 0)
    (m : σ →₀ ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ e : σ →₀ ℕ, e.degree ≤ m.degree → ‖coeff e g‖ ≤ B) :
    ‖coeff m (g.subst fun x ↦ C π0 * W x)‖ ≤ ‖π0‖ * B := by
  have hc0 : 0 ≤ ‖π0‖ * B := mul_nonneg (norm_nonneg _) hB0
  rw [coeff_subst_smul hW0 hW1]
  refine norm_sum_le_of_forall_le _ _ hc0 fun k hk ↦
    norm_sum_le_of_forall_le _ _ hc0 fun e he ↦ ?_
  have hek : e.degree = k := mem_degreeFinset.mp he
  have hkm : e.degree ≤ m.degree := by have := Finset.mem_range.mp hk; omega
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [(Finsupp.degree_eq_zero_iff e).mp (hek.trans hk0), coeff_zero_eq_constantCoeff_apply,
      hg0, mul_zero, mul_zero, norm_zero]
    exact hc0
  · rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖π0‖ ^ k ≤ ‖π0‖ := pow_le_of_le_one (norm_nonneg π0) hπ (by omega)
    have h := mul_le_mul h1 (mul_le_mul (norm_coeff_monomialSubst_le_one hW e m) (hB e hkm)
      (norm_nonneg _) zero_le_one) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg π0)
    rwa [one_mul] at h

/-- Second estimate for the substitution `π0 · W` with `‖π0‖ ≤ 1`: if `g` has constant
coefficient zero and coefficients of norm at most `B`, then the coefficient of `m` in
`g ∘ (π0 · W)` differs from its linear part `π0 · ∑ x, coeff m (W x) · coeff (X x) g` by an
element of norm at most `‖π0‖ ^ 2 · B`. -/
lemma norm_coeff_subst_sub_le (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1)
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    {π0 : K} (hπ : ‖π0‖ ≤ 1) {g : MvPowerSeries σ K} (hg0 : constantCoeff g = 0)
    (m : σ →₀ ℕ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ e : σ →₀ ℕ, ‖coeff e g‖ ≤ B) :
    ‖coeff m (g.subst fun x ↦ C π0 * W x) -
      π0 * ∑ x, coeff m (W x) * coeff (Finsupp.single x 1) g‖ ≤ ‖π0‖ ^ 2 * B := by
  have hc0 : 0 ≤ ‖π0‖ ^ 2 * B := mul_nonneg (pow_nonneg (norm_nonneg _) 2) hB0
  have h0 : ∑ e ∈ degreeFinset σ 0, π0 ^ 0 *
      (coeff m (monomialSubst (1 : Matrix σ σ K) (fun x ↦ W x - X x) e) * coeff e g) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [(Finsupp.degree_eq_zero_iff e).mp (mem_degreeFinset.mp he),
      coeff_zero_eq_constantCoeff_apply, hg0, mul_zero, mul_zero]
  rw [coeff_subst_smul hW0 hW1]
  rcases Nat.eq_zero_or_pos m.degree with hm | hm
  · have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
    have hT : ∑ x, coeff m (W x) * coeff (Finsupp.single x 1) g = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [hm0, coeff_zero_eq_constantCoeff_apply, hW0, zero_mul]
    rw [hm, hT, Finset.sum_range_one, h0, mul_zero, sub_zero, norm_zero]
    exact hc0
  · obtain ⟨n, hn⟩ : ∃ n, m.degree = n + 1 := ⟨m.degree - 1, by omega⟩
    have h1 : ∑ e ∈ degreeFinset σ (0 + 1), π0 ^ (0 + 1) *
        (coeff m (monomialSubst (1 : Matrix σ σ K) (fun x ↦ W x - X x) e) * coeff e g) =
        π0 * ∑ x, coeff m (W x) * coeff (Finsupp.single x 1) g := by
      have hS : degreeFinset σ (0 + 1) = Finset.univ.map
          ⟨fun x : σ ↦ Finsupp.single x 1, Finsupp.single_left_injective one_ne_zero⟩ := by
        ext e
        simp only [mem_degreeFinset, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · intro h
          obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one h
          exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩
          simp
      rw [hS, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, monomialSubst_single, companion_one, zero_add,
        pow_one]
    rw [hn, Finset.sum_range_succ', Finset.sum_range_succ', h0, h1, add_zero,
      add_sub_cancel_right]
    refine norm_sum_le_of_forall_le _ _ hc0 fun k _ ↦
      norm_sum_le_of_forall_le _ _ hc0 fun e _ ↦ ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h2 : ‖π0‖ ^ (k + 1 + 1) ≤ ‖π0‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg π0) hπ (by omega)
    have h := mul_le_mul h2 (mul_le_mul (norm_coeff_monomialSubst_le_one hW e m) (hB e)
      (norm_nonneg _) zero_le_one) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (pow_nonneg (norm_nonneg π0) 2)
    rwa [one_mul] at h

/-! ### Theorem A -/

/-- **Theorem A** (audit §3, lines 138–146, without logarithm). Let `p` be a prime number, `f` a
series over an ultrametric normed field with coefficients of norm at most one and constant
coefficient zero, and `W` a family of series with coefficients of norm at most one and
`W x ≡ X x` modulo degree 2. If `(1 + f) ^ p = 1 + f ∘ (p · W)`, then every coefficient `c` of
`f` satisfies `‖c‖ ^ (p - 1) ≤ ‖p‖`. -/
theorem norm_coeff_pow_le_norm_p {p : ℕ} (hp : p.Prime) {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hf0 : constantCoeff f = 0)
    (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1) (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (hfe : (1 + f) ^ p = 1 + f.subst fun x ↦ C (p : K) * W x) :
    ∀ a, ‖coeff a f‖ ^ (p - 1) ≤ ‖(p : K)‖ := by
  refine norm_coeff_pow_le hf hp.two_le (norm_nonneg _) fun m ↦ ?_
  obtain ⟨e, he, hmax⟩ := Set.exists_max_image _ (fun e : σ →₀ ℕ ↦ ‖coeff e f‖)
    (Finsupp.finite_of_degree_le m.degree) ⟨m, le_refl m.degree⟩
  refine ⟨e, he, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hpow : f ^ (q + 2) = f.subst (fun x ↦ C ((q + 2 : ℕ) : K) * W x) -
      ∑ k ∈ Finset.range (q + 1),
        f ^ (k + 1) * (((q + 2).choose (k + 1) : ℕ) : MvPowerSeries σ K) := by
    have h := hfe
    rw [add_comm (1 : MvPowerSeries σ K) f, add_pow, Finset.sum_range_succ,
      Finset.sum_range_succ'] at h
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero,
      Nat.choose_zero_right] at h
    linear_combination h
  rw [hpow, map_sub, map_sum]
  refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · exact norm_coeff_subst_le hW hW0 hW1 (IsUltrametricDist.norm_natCast_le_one K _) hf0 m
      (norm_nonneg _) hmax
  · refine norm_sum_le_of_forall_le _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun k hk ↦ ?_
    have hk' : k + 1 < q + 2 := by have := Finset.mem_range.mp hk; omega
    obtain ⟨d, hd⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k) hk'
    rw [← map_natCast (C : K →+* MvPowerSeries σ K) ((q + 2).choose (k + 1)), coeff_mul_C, hd,
      Nat.cast_mul, norm_mul, norm_mul, pow_succ']
    obtain ⟨e', he', hle⟩ := exists_norm_coeff_mul_le f (norm_coeff_pow_le_one hf k) m
    have h1 : ‖coeff m (f * f ^ k)‖ ≤ ‖coeff e f‖ := hle.trans (hmax e' he')
    have h2 := IsUltrametricDist.norm_natCast_le_one K d
    have h := mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg ((q + 2 : ℕ) : K)))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    rwa [mul_one, mul_comm ‖coeff e f‖] at h

/-! ### Theorem B -/

/-- **Theorem B** (audit §3, lines 138–149, equation (4), without logarithm or exponential).
Under the hypotheses of Theorem A, let `p ≠ 0` in `K` and `ϖ ^ (p - 1) = -p`, and put
`ψ = ϖ⁻¹ · f`. Then `ψ` has coefficients of norm at most one, and for every monomial `m` the
coefficient of `m` in `ψ - ψ ^ p` differs from `∑ x, coeff (X x) ψ · coeff m (W x)` by an
element of norm at most `‖ϖ‖`. -/
theorem norm_coeff_psi_sub_pow_sub_le {p : ℕ} (hp : p.Prime) (hp0 : (p : K) ≠ 0) {ϖ : K}
    (hϖ : ϖ ^ (p - 1) = -(p : K)) {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hf0 : constantCoeff f = 0)
    (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1) (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (hfe : (1 + f) ^ p = 1 + f.subst fun x ↦ C (p : K) * W x) :
    (∀ a, ‖coeff a (C ϖ⁻¹ * f)‖ ≤ 1) ∧
      ∀ m, ‖coeff m (C ϖ⁻¹ * f - (C ϖ⁻¹ * f) ^ p) -
        ∑ x, coeff (Finsupp.single x 1) (C ϖ⁻¹ * f) * coeff m (W x)‖ ≤ ‖ϖ‖ := by
  have hϖ0 : ϖ ≠ 0 := ne_zero_of_pow_eq hp hp0 hϖ
  have hn0 : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ0
  have hpϖ : ‖(p : K)‖ ≤ ‖ϖ‖ := norm_natCast_le hp hϖ
  have hA : ∀ a, ‖coeff a f‖ ≤ ‖ϖ‖ := fun a ↦ by
    have h := norm_coeff_pow_le_norm_p hp hf hf0 hW hW0 hW1 hfe a
    rw [← norm_pow_eq hϖ] at h
    exact le_of_pow_le_pow_left₀ (by have := hp.two_le; omega) (norm_nonneg _) h
  have hψ : ∀ a, ‖coeff a (C ϖ⁻¹ * f)‖ ≤ 1 := fun a ↦ by
    rw [coeff_C_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hn0, mul_one]
    exact hA a
  refine ⟨hψ, fun m ↦ ?_⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = C ϖ⁻¹ * f := ⟨_, rfl⟩
  rw [← hψdef] at hψ ⊢
  have hfψ : f = C ϖ * ψ := by
    rw [hψdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hϖ0, map_one, one_mul]
  have hK1 := one_add_mul_pow (σ := σ) hp hϖ ψ
  rw [← hfψ, hfe] at hK1
  have hc := congrArg (coeff m) hK1
  simp only [map_add, coeff_C_mul, mul_assoc] at hc
  have hS := norm_coeff_subst_sub_le hW hW0 hW1 (IsUltrametricDist.norm_natCast_le_one K p)
    hf0 m hn0.le hA
  have hE : ‖coeff m (binomErr p ϖ ψ)‖ ≤ 1 :=
    norm_coeff_binomErr_le_one p (norm_le_one hp hϖ) hψ m
  have hlin : ∑ x, coeff m (W x) * coeff (Finsupp.single x 1) f =
      ϖ * ∑ x, coeff (Finsupp.single x 1) ψ * coeff m (W x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hfψ, coeff_C_mul]
    ring
  obtain ⟨D, hD⟩ : ∃ D, D = coeff m (ψ - ψ ^ p) -
    ∑ x, coeff (Finsupp.single x 1) ψ * coeff m (W x) := ⟨_, rfl⟩
  rw [← hD]
  have key : (p : K) * ϖ * D =
      (coeff m (f.subst fun x ↦ C (p : K) * W x) -
        (p : K) * ∑ x, coeff m (W x) * coeff (Finsupp.single x 1) f) -
      (p : K) * ϖ * (ϖ * coeff m (binomErr p ϖ ψ)) := by
    rw [hD, hlin]
    linear_combination (-1 : K) * hc
  have h3 : ‖(p : K) * ϖ * D‖ ≤ ‖(p : K)‖ * ‖ϖ‖ * ‖ϖ‖ := by
    have hpos : 0 ≤ ‖(p : K)‖ * ‖ϖ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [key]
    refine (norm_sub_le_max _ _).trans (max_le (hS.trans ?_) ?_)
    · calc ‖(p : K)‖ ^ 2 * ‖ϖ‖ = ‖(p : K)‖ * ‖ϖ‖ * ‖(p : K)‖ := by ring
        _ ≤ ‖(p : K)‖ * ‖ϖ‖ * ‖ϖ‖ := mul_le_mul_of_nonneg_left hpϖ hpos
    · simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hE) hpos
  rw [norm_mul, norm_mul] at h3
  exact le_of_mul_le_mul_left h3 (mul_pos (norm_pos_iff.mpr hp0) hn0)

end Tate.CharacterCongruence

import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.CharacterCongruence
import Mathlib

/-!
# The logarithm of a family with scalar linear part (node H1.A5a)

This file constructs the logarithm of the formal group in coordinates in which `[p] = p · W`:
the unique family tangent to the identity with `L ∘ [p] = p · L`. It turns every endomorphism
commuting with `[p]` into its linear part.

Let `K` be a field, `σ` a finite type, `c` an element of `K` with `c ^ n ≠ c` for all `n ≥ 2`
(for instance `0 < ‖c‖ < 1` in a normed field), and `W : σ → MvPowerSeries σ K` a family of
series with `W x ≡ X x` modulo degree 2. Put `G x = c · W x`: a family with linear part `c` times
the identity, for instance multiplication by `p` on a formal group in suitable coordinates.

## Main results

* `exists_logarithm`: there is a family `L` with `L x ≡ X x` modulo degree 2 and
  `L x ∘ G = c · L x` for all `x`.
* `logarithm_unique`: two such families are equal.
* `eq_zero_of_subst_eq`: a series `D` with no terms of degree `≤ 1` and `D ∘ G = c · D` is zero.
* `logarithm_subst_comm`: if a family `S` with zero constant terms commutes with `G`, then
  `L x ∘ S = ∑ y, (jac S) x y · L y`: the logarithm turns `S` into its linear part.

## The construction

The coefficient of a monomial `m` of degree `n` in `f ∘ G` is `c ^ n` times the coefficient of
`m` in `f`, plus a combination of the coefficients of `f` of degree `< n`
(`coeff_subst_of_coeff_eq_zero`). The logarithm is the limit of the successive approximations
`approx c W x n`: the first is `X x`, and each next one adds the terms of degree `n + 2` of
`f ∘ G - c · f`, divided by `c - c ^ (n + 2)`, to the one before, `f`.
-/

open MvPowerSeries

namespace Tate.FormalLogarithm

open Tate.FormalInverse

variable {K : Type*} [Field K] {σ : Type*}

/-! ### Monomials in a family tangent to the identity -/

/-- The monomial `X ^ e` evaluated at the family `c · W` is `c ^ |e|` times the monomial
evaluated at the family `W`. -/
theorem prod_C_mul_pow (c : K) (W : σ → MvPowerSeries σ K) (e : σ →₀ ℕ) :
    (e.prod fun s k ↦ (C c * W s) ^ k) = C (c ^ e.degree) * e.prod fun s k ↦ W s ^ k := by
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_pow,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-- If `W x ≡ X x` modulo degree 2, the part of degree `|e|` of the monomial `X ^ e` evaluated at
the family `W` is `X ^ e`: for `m` of the degree of `e`, the coefficient of `m` is `1` if `e = m`
and `0` otherwise. -/
theorem coeff_prod_pow_of_degree_eq [DecidableEq σ] {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    {m e : σ →₀ ℕ} (h : e.degree = m.degree) :
    coeff m (e.prod fun s k ↦ W s ^ k) = if e = m then 1 else 0 := by
  have hX : coeff m (e.prod fun s k ↦ (X s : MvPowerSeries σ K) ^ k) =
      if e = m then 1 else 0 := by
    rw [← monomial_one_eq, coeff_monomial]
    simp only [eq_comm]
  rw [← hX]
  rcases Nat.eq_zero_or_pos e.degree with h0 | h0
  · rw [(Finsupp.degree_eq_zero_iff e).mp h0, Finsupp.prod_zero_index, Finsupp.prod_zero_index]
  · apply coeff_eq_of_lt_order_sub
    have hn : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (W i - X i).order := fun i ↦ nat_le_order fun d hd ↦
      Tate.CharacterCongruence.coeff_sub_X_eq_zero hW0 hW1 i d (by omega)
    refine lt_of_lt_of_le ?_ (le_order_monomial_sub_monomial hW0 constantCoeff_X hn e)
    exact_mod_cast (by omega : m.degree < 2 + (e.degree - 1))

/-! ### The coefficients of `f ∘ (c · W)` -/

/-- If `f` has no terms of degree less than the degree of `m` and `W x ≡ X x` modulo degree 2,
the coefficient of `m` in `f ∘ (c · W)` is `c ^ |m|` times the coefficient of `m` in `f`. -/
theorem coeff_subst_of_coeff_eq_zero [Finite σ] [DecidableEq σ] {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0) (c : K)
    {f : MvPowerSeries σ K} {m : σ →₀ ℕ} (hf : ∀ e : σ →₀ ℕ, e.degree < m.degree → coeff e f = 0) :
    coeff m (f.subst fun y ↦ C c * W y) = c ^ m.degree * coeff m f := by
  have hG0 : ∀ y, constantCoeff (C c * W y) = 0 := fun y ↦ by rw [map_mul, hW0, mul_zero]
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hG0), finsum_eq_single _ m]
  · rw [prod_C_mul_pow, coeff_C_mul, coeff_prod_pow_of_degree_eq hW0 hW1 rfl, ite_eq_left rfl,
      mul_one, smul_eq_mul, mul_comm]
  · intro e he
    rcases lt_trichotomy e.degree m.degree with h | h | h
    · rw [hf e h, zero_smul]
    · rw [prod_C_mul_pow, coeff_C_mul, coeff_prod_pow_of_degree_eq hW0 hW1 h, ite_eq_right he,
        mul_zero, smul_zero]
    · have h0 : coeff m (e.prod fun s k ↦ (C c * W s) ^ k) = 0 := by
        apply coeff_of_lt_order
        refine lt_of_lt_of_le ?_ (degree_le_order_monomial hG0 e)
        exact_mod_cast h
      rw [h0, smul_zero]

/-- If two series agree in the degrees `< n` and the family `A` has zero constant terms, the two
substitutions of `A` agree in the degrees `< n`. -/
theorem coeff_subst_eq_of_coeff_eq [Finite σ] {A : σ → MvPowerSeries σ K}
    (hA0 : ∀ i, constantCoeff (A i) = 0) {f g : MvPowerSeries σ K} {n : ℕ}
    (hfg : ∀ e : σ →₀ ℕ, e.degree < n → coeff e f = coeff e g) {m : σ →₀ ℕ}
    (hm : m.degree < n) : coeff m (f.subst A) = coeff m (g.subst A) := by
  have h := coeff_subst_eq_zero hA0 (f := f - g)
    (fun e he ↦ by rw [map_sub, hfg e he, sub_self]) hm
  rwa [subst_sub (hasSubst_of_constantCoeff_zero hA0), map_sub, sub_eq_zero] at h

/-! ### Uniqueness -/

/-- A series `D` with no terms of degree `≤ 1` and with `D ∘ (c · W) = c · D` is zero, when
`c ^ n ≠ c` for all `n ≥ 2` and `W x ≡ X x` modulo degree 2. -/
theorem eq_zero_of_subst_eq [Finite σ] [DecidableEq σ] {c : K}
    (hc : ∀ n : ℕ, 2 ≤ n → c ^ n ≠ c) {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    {D : MvPowerSeries σ K} (hD : ∀ e : σ →₀ ℕ, e.degree ≤ 1 → coeff e D = 0)
    (hDG : D.subst (fun y ↦ C c * W y) = C c * D) : D = 0 := by
  suffices H : ∀ (n : ℕ) (m : σ →₀ ℕ), m.degree = n → coeff m D = 0 by
    ext m
    rw [map_zero]
    exact H _ m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm
    rcases Nat.lt_or_ge n 2 with h | h
    · exact hD m (by omega)
    · have h1 := congrArg (coeff m) hDG
      rw [coeff_subst_of_coeff_eq_zero hW0 hW1 c (fun e he ↦ ih e.degree (by omega) e rfl),
        coeff_C_mul, hm] at h1
      have h2 : (c ^ n - c) * coeff m D = 0 := by rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hc n h))

/-- Uniqueness of the logarithm: two families `L`, `L'` with `L x ≡ X x` modulo degree 2 and
`L x ∘ (c · W) = c · L x` are equal. -/
theorem logarithm_unique [Finite σ] [DecidableEq σ] {c : K}
    (hc : ∀ n : ℕ, 2 ≤ n → c ^ n ≠ c) {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    {L L' : σ → MvPowerSeries σ K} (hL0 : ∀ x, constantCoeff (L x) = 0)
    (hL1 : ∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0)
    (hLG : ∀ x, (L x).subst (fun y ↦ C c * W y) = C c * L x)
    (hL'0 : ∀ x, constantCoeff (L' x) = 0)
    (hL'1 : ∀ x y, coeff (Finsupp.single y 1) (L' x) = if y = x then 1 else 0)
    (hL'G : ∀ x, (L' x).subst (fun y ↦ C c * W y) = C c * L' x) : L = L' := by
  have hG0 : ∀ y, constantCoeff (C c * W y) = 0 := fun y ↦ by rw [map_mul, hW0, mul_zero]
  funext x
  exact sub_eq_zero.mp (eq_zero_of_subst_eq hc hW0 hW1 (D := L x - L' x)
    (fun e he ↦ coeff_eq_zero_of_degree_le_one (by rw [map_sub, hL0, hL'0, sub_zero])
      (fun j ↦ by rw [map_sub, hL1, hL'1, sub_self]) he)
    (by rw [subst_sub (hasSubst_of_constantCoeff_zero hG0), hLG, hL'G, mul_sub]))

/-! ### The successive approximations -/

/-- The part of degree `n` of a series: the series with the coefficients of `f` in degree `n`
and `0` elsewhere. -/
noncomputable def homogeneousPart (n : ℕ) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun m ↦ if m.degree = n then coeff m f else 0

/-- The coefficients of the part of degree `n` of a series. -/
theorem coeff_homogeneousPart (n : ℕ) (f : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    coeff m (homogeneousPart n f) = if m.degree = n then coeff m f else 0 :=
  rfl

/-- The successive approximations of the logarithm of `c · W` at the index `x`: the first is the
variable `X x`, and each next one is `f + (c - c ^ (n + 2))⁻¹ · (the part of degree n + 2 of
f ∘ (c · W) - c · f)`, where `f` is the one before. -/
noncomputable def approx (c : K) (W : σ → MvPowerSeries σ K) (x : σ) : ℕ → MvPowerSeries σ K
  | 0 => X x
  | n + 1 => approx c W x n + C (c - c ^ (n + 2))⁻¹ * homogeneousPart (n + 2)
      ((approx c W x n).subst (fun y ↦ C c * W y) - C c * approx c W x n)

/-- The first approximation is the variable. -/
theorem approx_zero (c : K) (W : σ → MvPowerSeries σ K) (x : σ) : approx c W x 0 = X x :=
  rfl

/-- The recursion for the approximations. -/
theorem approx_succ (c : K) (W : σ → MvPowerSeries σ K) (x : σ) (n : ℕ) :
    approx c W x (n + 1) = approx c W x n + C (c - c ^ (n + 2))⁻¹ * homogeneousPart (n + 2)
      ((approx c W x n).subst (fun y ↦ C c * W y) - C c * approx c W x n) :=
  rfl

/-- Two successive approximations of index `n + 1` and `n` agree in every degree other than
`n + 2`. -/
theorem coeff_approx_succ_of_ne (c : K) (W : σ → MvPowerSeries σ K) (x : σ) (n : ℕ)
    {m : σ →₀ ℕ} (hm : m.degree ≠ n + 2) :
    coeff m (approx c W x (n + 1)) = coeff m (approx c W x n) := by
  rw [approx_succ, map_add, coeff_C_mul, coeff_homogeneousPart, ite_eq_right hm, mul_zero, add_zero]

/-- The approximation of index `n` satisfies the equation `f ∘ (c · W) = c · f` in the degrees
`≤ n + 1`. -/
theorem coeff_subst_approx [Finite σ] [DecidableEq σ] {c : K}
    (hc : ∀ n : ℕ, 2 ≤ n → c ^ n ≠ c) {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0) (x : σ) (n : ℕ)
    {m : σ →₀ ℕ} (hm : m.degree ≤ n + 1) :
    coeff m ((approx c W x n).subst fun y ↦ C c * W y) = c * coeff m (approx c W x n) := by
  have hG0 : ∀ y, constantCoeff (C c * W y) = 0 := fun y ↦ by rw [map_mul, hW0, mul_zero]
  have hG := hasSubst_of_constantCoeff_zero hG0
  induction n generalizing m with
  | zero =>
    rw [approx_zero, subst_X hG, coeff_C_mul]
    congr 1
    have h := Tate.CharacterCongruence.coeff_sub_X_eq_zero hW0 hW1 x m hm
    rwa [map_sub, sub_eq_zero] at h
  | succ n ih =>
    obtain ⟨r, hr⟩ : ∃ r, r = (approx c W x n).subst (fun y ↦ C c * W y) -
      C c * approx c W x n := ⟨_, rfl⟩
    have hP : ∀ e : σ →₀ ℕ, e.degree < n + 2 → coeff e (homogeneousPart (n + 2) r) = 0 :=
      fun e he ↦ by rw [coeff_homogeneousPart, ite_eq_right (by omega)]
    rw [approx_succ, ← hr, subst_add hG, subst_mul hG, subst_C, map_add, map_add, coeff_C_mul,
      coeff_C_mul]
    rcases Nat.lt_or_ge m.degree (n + 2) with h | h
    · rw [coeff_subst_eq_zero hG0 hP h, hP m h, mul_zero, add_zero, add_zero]
      exact ih (by omega)
    · have hd : m.degree = n + 2 := by omega
      have ha : (c - c ^ (n + 2))⁻¹ * (c - c ^ (n + 2)) = 1 :=
        inv_mul_cancel₀ (sub_ne_zero.mpr (hc (n + 2) (by omega)).symm)
      rw [coeff_subst_of_coeff_eq_zero hW0 hW1 c (fun e he ↦ hP e (by omega)),
        coeff_homogeneousPart, ite_eq_left hd, hd, hr, map_sub, coeff_C_mul]
      generalize coeff m ((approx c W x n).subst fun y ↦ C c * W y) = A
      generalize coeff m (approx c W x n) = B
      linear_combination (-(A - c * B)) * ha

/-! ### The logarithm -/

/-- The limit of the approximations: its coefficient at an exponent of degree `d` is that of the
approximation of index `d`. It is the logarithm of the family `c · W`. -/
noncomputable def logarithm (c : K) (W : σ → MvPowerSeries σ K) (x : σ) : MvPowerSeries σ K :=
  fun m ↦ coeff m (approx c W x m.degree)

/-- The coefficients of the limit of the approximations. -/
theorem coeff_logarithm (c : K) (W : σ → MvPowerSeries σ K) (x : σ) (m : σ →₀ ℕ) :
    coeff m (logarithm c W x) = coeff m (approx c W x m.degree) :=
  rfl

/-- The limit agrees with the approximation of index `n` in the degrees `≤ n + 1`. -/
theorem coeff_logarithm_eq_approx (c : K) (W : σ → MvPowerSeries σ K) (x : σ) {n : ℕ}
    {m : σ →₀ ℕ} (hm : m.degree ≤ n + 1) :
    coeff m (logarithm c W x) = coeff m (approx c W x n) := by
  rw [coeff_logarithm]
  have h_eq : ∀ k, coeff m (approx c W x (m.degree + k)) = coeff m (approx c W x m.degree) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      exact coeff_approx_succ_of_ne c W x (m.degree + k) (by omega)
  rcases Nat.lt_or_ge n m.degree with h | h
  · have hd : m.degree = n + 1 := by omega
    rw [hd]
    exact coeff_approx_succ_of_ne c W x n (by omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (h_eq k).symm

/-- The limit of the approximations has constant coefficient zero. -/
theorem constantCoeff_logarithm (c : K) (W : σ → MvPowerSeries σ K) (x : σ) :
    constantCoeff (logarithm c W x) = 0 := by
  have h0 : (0 : σ →₀ ℕ).degree ≤ 0 + 1 := by rw [map_zero]; exact zero_le_one
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logarithm_eq_approx c W x h0, approx_zero,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_X]

/-- The terms of degree one of the limit of the approximations at the index `x` are the
variable `X x`. -/
theorem coeff_single_logarithm [DecidableEq σ] (c : K) (W : σ → MvPowerSeries σ K) (x y : σ) :
    coeff (Finsupp.single y 1) (logarithm c W x) = if y = x then 1 else 0 := by
  rw [coeff_logarithm_eq_approx c W x (n := 0)
    ((Finsupp.degree_single y 1).le.trans (by norm_num)), approx_zero, coeff_index_single_X]

/-- The limit of the approximations satisfies `L x ∘ (c · W) = c · L x`. -/
theorem subst_logarithm [Finite σ] [DecidableEq σ] {c : K}
    (hc : ∀ n : ℕ, 2 ≤ n → c ^ n ≠ c) {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0) (x : σ) :
    (logarithm c W x).subst (fun y ↦ C c * W y) = C c * logarithm c W x := by
  have hG0 : ∀ y, constantCoeff (C c * W y) = 0 := fun y ↦ by rw [map_mul, hW0, mul_zero]
  ext m
  rw [coeff_C_mul, coeff_subst_eq_of_coeff_eq hG0 (g := approx c W x m.degree)
    (n := m.degree + 1) (fun e he ↦ coeff_logarithm_eq_approx c W x (by omega)) (by omega),
    coeff_subst_approx hc hW0 hW1 x m.degree (by omega), coeff_logarithm]

/-- **Existence of the logarithm.** If `c ^ n ≠ c` for all `n ≥ 2` and `W x ≡ X x` modulo
degree 2, there is a family `L` with `L x ≡ X x` modulo degree 2 and `L x ∘ (c · W) = c · L x`
for all `x`. -/
theorem exists_logarithm [Finite σ] [DecidableEq σ] {c : K}
    (hc : ∀ n : ℕ, 2 ≤ n → c ^ n ≠ c) {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0) :
    ∃ L : σ → MvPowerSeries σ K, (∀ x, constantCoeff (L x) = 0) ∧
      (∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0) ∧
      ∀ x, (L x).subst (fun y ↦ C c * W y) = C c * L x :=
  ⟨logarithm c W, constantCoeff_logarithm c W, coeff_single_logarithm c W,
    subst_logarithm hc hW0 hW1⟩

/-! ### The logarithm and commuting endomorphisms -/

/-- **The logarithm turns a commuting endomorphism into its linear part.** Let `L` be a family
with `L x ≡ X x` modulo degree 2 and `L x ∘ (c · W) = c · L x`, and `S` a family with zero
constant terms which commutes with `c · W`. Then `L x ∘ S = ∑ y, (jac S) x y · L y`. -/
theorem logarithm_subst_comm [Fintype σ] [DecidableEq σ] {c : K}
    (hc : ∀ n : ℕ, 2 ≤ n → c ^ n ≠ c) {W : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    {L : σ → MvPowerSeries σ K} (hL0 : ∀ x, constantCoeff (L x) = 0)
    (hL1 : ∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0)
    (hLG : ∀ x, (L x).subst (fun y ↦ C c * W y) = C c * L x)
    {S : σ → MvPowerSeries σ K} (hS0 : ∀ x, constantCoeff (S x) = 0)
    (hSG : ∀ x, (S x).subst (fun y ↦ C c * W y) = (C c * W x).subst S) (x : σ) :
    (L x).subst S = ∑ y, C (jac S x y) * L y := by
  have hG0 : ∀ y, constantCoeff (C c * W y) = 0 := fun y ↦ by rw [map_mul, hW0, mul_zero]
  have hG := hasSubst_of_constantCoeff_zero hG0
  have hS := hasSubst_of_constantCoeff_zero hS0
  have hjL : jac L = 1 := by
    ext i j
    rw [jac_apply, hL1, Matrix.one_apply]
    simp only [eq_comm]
  have h1 : jac (fun i ↦ (L i).subst S) = jac S := by
    rw [jac_subst hL0 hS0, hjL, Matrix.one_mul]
  have h2 : jac (linComb (jac S) L) = jac S := by
    rw [jac_linComb, hjL, Matrix.mul_one]
  refine sub_eq_zero.mp (eq_zero_of_subst_eq hc hW0 hW1
    (fun e he ↦ coeff_eq_zero_of_degree_le_one ?_ (fun j ↦ ?_) he) ?_)
  · rw [map_sub, constantCoeff_subst_eq_zero hS hS0 (hL0 x), constantCoeff_sum_C_mul _ _ hL0,
      sub_zero]
  · have e1 : coeff (Finsupp.single j 1) ((L x).subst S) = jac S x j :=
      congrFun (congrFun h1 x) j
    have e2 : coeff (Finsupp.single j 1) (∑ y, C (jac S x y) * L y) = jac S x j :=
      congrFun (congrFun h2 x) j
    rw [map_sub, e1, e2, sub_self]
  · rw [subst_sub hG, subst_sum_C_mul hG, subst_comp_subst_apply hS hG,
      show (fun y ↦ (S y).subst fun z ↦ C c * W z) = fun y ↦ (C c * W y).subst S from
        funext hSG,
      ← subst_comp_subst_apply hG hS, hLG x, subst_mul hS, subst_C, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hLG y]
    ring

end Tate.FormalLogarithm

import Lib.GroupScheme.Tate.NormedLogarithm
import Mathlib

/-!
# The `p`-power of a multivariate power series modulo `p` (node H1.A5b)

Let `R` be a commutative ring, `p` a prime number and `f` a power series over `R` in the
variables `σ` (any type). Modulo `p`, raising `f` to the power `p ^ g` raises each coefficient
to the power `p ^ g` and multiplies each exponent by `p ^ g`:

* `coeff_smul_pow_prime_pow_sub_mem`: the coefficient of `f ^ p ^ g` at `p ^ g • m` is congruent
  modulo `p` to the `p ^ g`-th power of the coefficient of `f` at `m`;
* `coeff_pow_prime_pow_mem_of_not_exists`: the coefficient of `f ^ p ^ g` at an exponent that is
  not of the form `p ^ g • m` is divisible by `p`;
* `coeff_smul_pow_prime_sub_mem`, `coeff_pow_prime_mem_of_not_exists`: the case `g = 1`.

For a field `K` with an ultrametric norm and a power series `f` over `K` with coefficients of
norm `≤ 1`, the same statements in norm form:

* `norm_coeff_smul_pow_prime_pow_sub_le`, `norm_coeff_pow_prime_pow_le_of_not_exists`: the two
  quantities above have norm `≤ ‖(p : K)‖`;
* `norm_coeff_pow_prime_pow_eq_one_iff`: if `‖(p : K)‖ < 1`, the coefficient of `f ^ p ^ g` at
  `n` has norm `1` if and only if `n = p ^ g • m` with the coefficient of `f` at `m` of norm `1`.

The proof reduces modulo `p` and uses that in characteristic `p` the power `f ^ p ^ g` is the
image of the expansion of `f` by `p ^ g` under the iterated Frobenius map of the coefficients
(`MvPowerSeries.map_iterateFrobenius_expand`).
-/

open MvPowerSeries

namespace Tate.FrobeniusPowerSeries

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- An exponent `n` that is not of the form `q • m` has a component not divisible by `q`. -/
theorem exists_not_dvd_of_not_exists {q : ℕ} {n : σ →₀ ℕ} (h : ¬ ∃ m : σ →₀ ℕ, n = q • m) :
    ∃ i, ¬ q ∣ n i := by
  by_contra hc
  push Not at hc
  refine h ⟨n.mapRange (· / q) (Nat.zero_div q), ?_⟩
  ext i
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, Nat.mul_div_cancel' (hc i)]

section CharP

variable {k : Type*} [CommRing k] [CharP k p]

/-- In characteristic `p` the coefficient of `f ^ p ^ g` at `p ^ g • m` is the `p ^ g`-th power
of the coefficient of `f` at `m`. -/
theorem coeff_smul_pow_char_pow (f : MvPowerSeries σ k) (g : ℕ) (m : σ →₀ ℕ) :
    coeff (p ^ g • m) (f ^ p ^ g) = (coeff m f) ^ p ^ g := by
  have : ExpChar k p := ExpChar.prime hp.out
  rw [← map_iterateFrobenius_expand p hp.out.ne_zero, coeff_map, coeff_expand_smul,
    iterateFrobenius_def]

/-- In characteristic `p` the coefficient of `f ^ p ^ g` at an exponent with a component not
divisible by `p ^ g` is zero. -/
theorem coeff_pow_char_pow_of_not_dvd (f : MvPowerSeries σ k) (g : ℕ) {n : σ →₀ ℕ} {i : σ}
    (h : ¬ p ^ g ∣ n i) : coeff n (f ^ p ^ g) = 0 := by
  have : ExpChar k p := ExpChar.prime hp.out
  rw [← map_iterateFrobenius_expand p hp.out.ne_zero, coeff_map, coeff_expand_of_not_dvd _ _ _ h,
    map_zero]

end CharP

section Ring

variable {R : Type*} [CommRing R]

/-- Modulo `p`, the coefficient of `f ^ p ^ g` at `p ^ g • m` is the `p ^ g`-th power of the
coefficient of `f` at `m`. -/
theorem coeff_smul_pow_prime_pow_sub_mem (f : MvPowerSeries σ R) (g : ℕ) (m : σ →₀ ℕ) :
    coeff (p ^ g • m) (f ^ p ^ g) - (coeff m f) ^ p ^ g ∈ Ideal.span {(p : R)} := by
  by_cases hu : IsUnit (p : R)
  · rw [Ideal.span_singleton_eq_top.mpr hu]
    exact Submodule.mem_top
  have : CharP (R ⧸ Ideal.span {(p : R)}) p := CharP.quotient R p hu
  have h := coeff_smul_pow_char_pow (p := p)
    (MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : R)})) f) g m
  rw [← map_pow, coeff_map, coeff_map, ← map_pow] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h, sub_self]

/-- Modulo `p`, the coefficient of `f ^ p ^ g` at an exponent that is not `p ^ g` times an
exponent is zero. -/
theorem coeff_pow_prime_pow_mem_of_not_exists (f : MvPowerSeries σ R) (g : ℕ) {n : σ →₀ ℕ}
    (hn : ¬ ∃ m : σ →₀ ℕ, n = p ^ g • m) : coeff n (f ^ p ^ g) ∈ Ideal.span {(p : R)} := by
  by_cases hu : IsUnit (p : R)
  · rw [Ideal.span_singleton_eq_top.mpr hu]
    exact Submodule.mem_top
  have : CharP (R ⧸ Ideal.span {(p : R)}) p := CharP.quotient R p hu
  obtain ⟨i, hi⟩ := exists_not_dvd_of_not_exists hn
  have h := coeff_pow_char_pow_of_not_dvd (p := p)
    (MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : R)})) f) g hi
  rw [← map_pow, coeff_map] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, h]

/-- Modulo `p`, the coefficient of `f ^ p` at `p • m` is the `p`-th power of the coefficient of
`f` at `m`. -/
theorem coeff_smul_pow_prime_sub_mem (f : MvPowerSeries σ R) (m : σ →₀ ℕ) :
    coeff (p • m) (f ^ p) - (coeff m f) ^ p ∈ Ideal.span {(p : R)} := by
  have h := coeff_smul_pow_prime_pow_sub_mem (p := p) f 1 m
  rwa [pow_one] at h

/-- Modulo `p`, the coefficient of `f ^ p` at an exponent that is not `p` times an exponent is
zero. -/
theorem coeff_pow_prime_mem_of_not_exists (f : MvPowerSeries σ R) {n : σ →₀ ℕ}
    (hn : ¬ ∃ m : σ →₀ ℕ, n = p • m) : coeff n (f ^ p) ∈ Ideal.span {(p : R)} := by
  have h := coeff_pow_prime_pow_mem_of_not_exists (p := p) f 1 (n := n) (by rwa [pow_one])
  rwa [pow_one] at h

end Ring

section Norm

open Tate.NormedLogarithm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

omit hp in
/-- An element of the ideal generated by `p` in the closed unit ball has norm `≤ ‖p‖`. -/
theorem norm_le_of_mem_span {x : unitBall K} (hx : x ∈ Ideal.span {((p : ℕ) : unitBall K)}) :
    ‖(x : K)‖ ≤ ‖(p : K)‖ := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Subring.coe_mul, Subring.coe_natCast, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) a.2

/-- For a power series `f` with coefficients of norm `≤ 1` over an ultrametric field, the
coefficient of `f ^ p ^ g` at `p ^ g • m` differs from the `p ^ g`-th power of the coefficient of
`f` at `m` by an element of norm `≤ ‖p‖`. -/
theorem norm_coeff_smul_pow_prime_pow_sub_le {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (g : ℕ) (m : σ →₀ ℕ) :
    ‖coeff (p ^ g • m) (f ^ p ^ g) - (coeff m f) ^ p ^ g‖ ≤ ‖(p : K)‖ := by
  have h := norm_le_of_mem_span (coeff_smul_pow_prime_pow_sub_mem (p := p) (liftSeries f) g m)
  have e : MvPowerSeries.map (unitBall K).subtype (liftSeries f) = f := map_liftSeries hf
  have e1 : ((coeff (p ^ g • m) (liftSeries f ^ p ^ g) - (coeff m (liftSeries f)) ^ p ^ g :
      unitBall K) : K) = coeff (p ^ g • m) (f ^ p ^ g) - (coeff m f) ^ p ^ g := by
    conv_rhs => rw [← e, ← map_pow, coeff_map, coeff_map]
    rfl
  rwa [e1] at h

/-- For a power series `f` with coefficients of norm `≤ 1` over an ultrametric field, the
coefficient of `f ^ p ^ g` at an exponent that is not `p ^ g` times an exponent has norm
`≤ ‖p‖`. -/
theorem norm_coeff_pow_prime_pow_le_of_not_exists {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (g : ℕ) {n : σ →₀ ℕ} (hn : ¬ ∃ m : σ →₀ ℕ, n = p ^ g • m) :
    ‖coeff n (f ^ p ^ g)‖ ≤ ‖(p : K)‖ := by
  have h := norm_le_of_mem_span
    (coeff_pow_prime_pow_mem_of_not_exists (p := p) (liftSeries f) g hn)
  have e : MvPowerSeries.map (unitBall K).subtype (liftSeries f) = f := map_liftSeries hf
  have e1 : ((coeff n (liftSeries f ^ p ^ g) : unitBall K) : K) = coeff n (f ^ p ^ g) := by
    conv_rhs => rw [← e, ← map_pow, coeff_map]
    rfl
  rwa [e1] at h

/-- In an ultrametric field, an element at distance `< 1` from an element of norm `1` has
norm `1`. -/
theorem norm_eq_one_of_norm_sub_lt {a b : K} (h : ‖a - b‖ < 1) (hb : ‖b‖ = 1) : ‖a‖ = 1 := by
  apply le_antisymm
  · have h1 := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at h1
    exact h1.trans (max_le h.le hb.le)
  · by_contra hlt
    push Not at hlt
    have h1 := IsUltrametricDist.norm_add_le_max a (-(a - b))
    rw [norm_neg, show a + -(a - b) = b by ring, hb] at h1
    exact absurd h1 (not_le.mpr (max_lt hlt h))

/-- For a power series `f` with coefficients of norm `≤ 1` over an ultrametric field in which
`‖p‖ < 1`, the coefficient of `f ^ p ^ g` at `n` has norm `1` if and only if `n = p ^ g • m` for
an exponent `m` at which the coefficient of `f` has norm `1`. -/
theorem norm_coeff_pow_prime_pow_eq_one_iff (hpK : ‖(p : K)‖ < 1) {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (g : ℕ) (n : σ →₀ ℕ) :
    ‖coeff n (f ^ p ^ g)‖ = 1 ↔ ∃ m : σ →₀ ℕ, n = p ^ g • m ∧ ‖coeff m f‖ = 1 := by
  have hpg : p ^ g ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  constructor
  · intro h
    by_cases hn : ∃ m : σ →₀ ℕ, n = p ^ g • m
    · obtain ⟨m, rfl⟩ := hn
      refine ⟨m, rfl, ?_⟩
      have h1 := (norm_coeff_smul_pow_prime_pow_sub_le (p := p) hf g m).trans_lt hpK
      rw [norm_sub_rev] at h1
      have h2 := norm_eq_one_of_norm_sub_lt h1 h
      rw [norm_pow] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpg).mp h2
    · have h1 := (norm_coeff_pow_prime_pow_le_of_not_exists (p := p) hf g hn).trans_lt hpK
      rw [h] at h1
      exact absurd h1 (lt_irrefl _)
  · rintro ⟨m, rfl, hm⟩
    have h1 := (norm_coeff_smul_pow_prime_pow_sub_le (p := p) hf g m).trans_lt hpK
    refine norm_eq_one_of_norm_sub_lt h1 ?_
    rw [norm_pow, hm, one_pow]

end Norm

end Tate.FrobeniusPowerSeries

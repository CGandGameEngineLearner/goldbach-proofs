import Lib.GroupScheme.Tate.FrobeniusPowerSeries
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.ScaledExponential
import Mathlib

/-!
# Additive series modulo the maximal ideal are combinations of pure `p`-powers (node H1.G4)

Let `K` be a field with an ultrametric norm, `p` a prime number with `‖p‖ < 1`, and `σ` a finite
type. A monomial is *pure* if it is `X x ^ p ^ k` for one variable `x` (`IsPure`).

An integral series that is additive modulo the maximal ideal is, modulo the maximal ideal, a
combination of pure `p`-power monomials. This is used for the defect `D_j = p h_j - h_j ∘ [p]` of
the unit coupling, node H1.G4.

## Main results

Part 1 (scalars and binomial coefficients).

* `norm_natCast_eq_one`: a natural number not divisible by `p` has norm `1`.
* `exists_choose_not_dvd`: if `n > 0` is not a power of `p`, some binomial coefficient
  `n.choose i` with `0 < i < n` is not divisible by `p`.
* `exists_split_of_not_isPure`: an exponent `a ≠ 0` that is not pure is a sum `b + c` of two
  non-zero exponents such that the product of the binomial coefficients `(a x).choose (b x)` is
  not divisible by `p`.

Part 2 (the additive defect). For a series `f`, the series `addDefect f` in two groups of
variables is `f(Y + Y') - f(Y) - f(Y')`.

* `coeff_subst_add`, `coeff_addDefect`: the coefficient of `f(Y + Y')`, and for `b, c ≠ 0` of
  `addDefect f`, at `Y ^ b Y' ^ c` is the product of the binomial coefficients
  `(b x + c x).choose (b x)` times the coefficient of `f` at `b + c`.
* `norm_coeff_le_of_addDefect`, `norm_coeff_lt_one_of_addDefect`: if all coefficients of
  `addDefect f` have norm `≤ r` (resp. `< 1`), so has every coefficient of `f` at a non-zero
  exponent that is not pure.

Part 3 (stability under composition).

* `norm_coeff_subst_lt_one_of_pure`: if `f` and the family `L` are integral, the constant term of
  `f` has norm `< 1`, the `L t` have no constant terms, and their coefficients at exponents that
  are not pure have norm `< 1`, then the coefficients of `f ∘ L` at exponents that are not pure
  have norm `< 1`.
* `norm_coeff_subst_single_lt_one`: the refinement that keeps track of which pure powers occur.
-/

open MvPowerSeries

namespace Tate.AdditiveSeries

/-- The exponent `a` is a pure `p`-power: the monomial is `X x ^ p ^ k` for one variable `x`. -/
def IsPure {σ : Type*} (p : ℕ) (a : σ →₀ ℕ) : Prop :=
  ∃ (x : σ) (k : ℕ), a = Finsupp.single x (p ^ k)

/-! ### Part 1: scalars and binomial coefficients -/

section Binomial

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- In an ultrametric field in which `‖p‖ < 1`, a natural number not divisible by `p` has
norm `1`. -/
theorem norm_natCast_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hpK : ‖(p : K)‖ < 1) {n : ℕ} (hn : ¬ p ∣ n) : ‖(n : K)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K n) ?_
  by_contra hlt
  push Not at hlt
  have hc : IsCoprime (n : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hn).symm
  obtain ⟨a, b, hab⟩ := hc
  have h1 : (a : K) * n + b * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) hab
  have h2 := IsUltrametricDist.norm_add_le_max ((a : K) * n) (b * p)
  rw [h1, norm_one, norm_mul, norm_mul] at h2
  have h3 : max (‖(a : K)‖ * ‖(n : K)‖) (‖(b : K)‖ * ‖(p : K)‖) < 1 := max_lt
    ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one K a)).trans_lt hlt)
    ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one K b)).trans_lt hpK)
  exact absurd h2 (not_le.mpr h3)

/-- The binomial coefficient `(p ^ v * m).choose (p ^ v)` is congruent to `m` modulo `p`. -/
theorem choose_pow_mul_modEq (v m : ℕ) : (p ^ v * m).choose (p ^ v) ≡ m [MOD p] := by
  induction v with
  | zero => rw [pow_zero, one_mul, Nat.choose_one_right]
  | succ v ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p ^ (v + 1) * m)
      (k := p ^ (v + 1))
    have e1 : p ^ (v + 1) * m % p = 0 := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_mod_right _ _
    have e2 : p ^ (v + 1) % p = 0 := by
      rw [pow_succ']
      exact Nat.mul_mod_right _ _
    have e3 : p ^ (v + 1) * m / p = p ^ v * m := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ hp.out.pos
    have e4 : p ^ (v + 1) / p = p ^ v := by
      rw [pow_succ']
      exact Nat.mul_div_cancel_left _ hp.out.pos
    rw [e1, e2, e3, e4, Nat.choose_self, one_mul] at h
    exact h.trans ih

/-- If `n > 0` is not a power of `p`, some binomial coefficient `n.choose i` with `0 < i < n` is
not divisible by `p`. -/
theorem exists_choose_not_dvd {n : ℕ} (hn : 0 < n) (h : ∀ k, n ≠ p ^ k) :
    ∃ i, 0 < i ∧ i < n ∧ ¬ p ∣ n.choose i := by
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  have hpv : 0 < p ^ v := pow_pos hp.out.pos v
  have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero p)
  have hm1 : m ≠ 1 := fun h1 ↦ h v (by rw [h1, mul_one])
  refine ⟨p ^ v, hpv, lt_mul_of_one_lt_right hpv (by omega), fun hd ↦ hm ?_⟩
  exact (Nat.modEq_zero_iff_dvd).mp
    ((choose_pow_mul_modEq v m).symm.trans ((Nat.modEq_zero_iff_dvd).mpr hd))

/-- An exponent `a ≠ 0` that is not a pure `p`-power is a sum `b + c` of two non-zero exponents
such that the product of the binomial coefficients `(a x).choose (b x)` is not divisible by
`p`. -/
theorem exists_split_of_not_isPure {a : σ →₀ ℕ} (ha : a ≠ 0) (h : ¬ IsPure p a) :
    ∃ b c : σ →₀ ℕ, b ≠ 0 ∧ c ≠ 0 ∧ b + c = a ∧
      ¬ p ∣ ∏ x ∈ a.support, (a x).choose (b x) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, a x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (Finsupp.ext hc)
  by_cases hs : a = Finsupp.single x (a x)
  · have hn : ∀ k, a x ≠ p ^ k := fun k hk ↦ h ⟨x, k, by rw [← hk]; exact hs⟩
    obtain ⟨i, hi0, hin, hd⟩ := exists_choose_not_dvd (p := p) (Nat.pos_of_ne_zero hx) hn
    refine ⟨Finsupp.single x i, Finsupp.single x (a x - i), Finsupp.single_ne_zero.mpr hi0.ne',
      Finsupp.single_ne_zero.mpr (by omega), ?_, ?_⟩
    · rw [← Finsupp.single_add, Nat.add_sub_cancel' hin.le]
      exact hs.symm
    · have hsupp : a.support = {x} := by rw [hs, Finsupp.support_single _ hx]
      rw [hsupp, Finset.prod_singleton, Finsupp.single_eq_same]
      exact hd
  · refine ⟨Finsupp.single x (a x), a.erase x, Finsupp.single_ne_zero.mpr hx, fun h0 ↦ hs ?_,
      Finsupp.single_add_erase x a, ?_⟩
    · have e := Finsupp.single_add_erase x a
      rw [h0, add_zero] at e
      exact e.symm
    · have e : ∏ y ∈ a.support, (a y).choose (Finsupp.single x (a x) y) = 1 :=
        Finset.prod_eq_one fun y _ ↦ by
          by_cases hy : x = y
          · rw [← hy, Finsupp.single_eq_same, Nat.choose_self]
          · rw [Finsupp.single_apply, ite_eq_right hy, Nat.choose_zero_right]
      rw [e]
      exact hp.out.not_dvd_one

/-- If `X x ^ p ^ n` is the `p ^ k`-th power of the monomial with exponent `m`, then `m` is the
exponent of `X x ^ p ^ j` with `n = k + j`. -/
theorem exists_of_single_eq_smul {x : σ} {n k : ℕ} {m : σ →₀ ℕ}
    (h : Finsupp.single x (p ^ n) = p ^ k • m) :
    ∃ j, n = k + j ∧ m = Finsupp.single x (p ^ j) := by
  classical
  have hx : p ^ n = p ^ k * m x := by
    have e := DFunLike.congr_fun h x
    rwa [Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul] at e
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (Dvd.intro_left _ hx.symm)
  refine ⟨j, ?_, ?_⟩
  · rw [hj, ← pow_add] at hx
    exact Nat.pow_right_injective hp.out.two_le hx
  · ext y
    by_cases hy : x = y
    · rw [← hy, Finsupp.single_eq_same, hj]
    · have e := DFunLike.congr_fun h y
      rw [Finsupp.single_apply, ite_eq_right hy, Finsupp.smul_apply, smul_eq_mul] at e
      rw [Finsupp.single_apply, ite_eq_right hy]
      exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hp.out.ne_zero)

end Binomial

/-! ### Part 2: the additive defect -/

section Defect

variable {σ : Type*} {R : Type*} [CommRing R]

/-- The series `f(Y + Y') - f(Y) - f(Y')` in two groups of variables. -/
noncomputable def addDefect (f : MvPowerSeries σ R) : MvPowerSeries (σ ⊕ σ) R :=
  f.subst (fun x ↦ X (Sum.inl x) + X (Sum.inr x)) - f.subst (fun x ↦ X (Sum.inl x)) -
    f.subst (fun x ↦ X (Sum.inr x))

/-- A finite product of monomials is the monomial of the sum of the exponents with the product
of the coefficients. -/
theorem prod_monomial {ι τ : Type*} (s : Finset ι) (m : ι → τ →₀ ℕ) (u : ι → R) :
    ∏ i ∈ s, (monomial (m i) (u i) : MvPowerSeries τ R) =
      monomial (∑ i ∈ s, m i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty, monomial_zero_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      monomial_mul_monomial]

open Classical in
/-- The coefficient of `Y ^ b Y' ^ c` in the monomial `(Y + Y') ^ e` is the product of the
binomial coefficients `(b x + c x).choose (b x)` if `e = b + c`, and zero otherwise. -/
theorem coeff_sumElim_prod_add_pow [Finite σ] (b c e : σ →₀ ℕ) :
    coeff (Finsupp.sumElim b c)
      (e.prod fun x n ↦ (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) R) ^ n) =
      if e = b + c then ((∏ x ∈ (b + c).support, (b x + c x).choose (b x) : ℕ) : R) else 0 := by
  classical
  cases nonempty_fintype σ
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have h1 : ∀ x : σ, (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) R) ^ e x =
      ∑ i ∈ Finset.range (e x + 1), monomial
        (Finsupp.single (Sum.inl x) i + Finsupp.single (Sum.inr x) (e x - i))
        ((e x).choose i : R) := fun x ↦ by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, ← map_natCast (C (σ := σ ⊕ σ) (R := R)),
      ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]
  have hval : ∀ (g : σ → ℕ) (y : σ),
      (∑ x, (Finsupp.single (Sum.inl x) (g x) + Finsupp.single (Sum.inr x) (e x - g x)) :
        σ ⊕ σ →₀ ℕ) (Sum.inl y) = g y ∧
      (∑ x, (Finsupp.single (Sum.inl x) (g x) + Finsupp.single (Sum.inr x) (e x - g x)) :
        σ ⊕ σ →₀ ℕ) (Sum.inr y) = e y - g y := fun g y ↦ by
    constructor
    · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single y (fun x _ hx ↦ by simp [hx])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]
      simp
    · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single y (fun x _ hx ↦ by simp [hx])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]
      simp
  simp_rw [h1]
  rw [Finset.prod_univ_sum, map_sum]
  simp_rw [prod_monomial, coeff_monomial]
  split_ifs with hebc
  · subst hebc
    rw [Finset.sum_eq_single (⇑b)]
    · have hE : Finsupp.sumElim b c = ∑ x, (Finsupp.single (Sum.inl x) (b x) +
          Finsupp.single (Sum.inr x) ((b + c) x - b x)) := by
        ext (y | y)
        · rw [(hval (⇑b) y).1, Finsupp.sumElim_inl]
        · rw [(hval (⇑b) y).2, Finsupp.sumElim_inr, Finsupp.add_apply, Nat.add_sub_cancel_left]
      rw [ite_eq_left hE, ← Nat.cast_prod]
      refine congrArg Nat.cast ?_
      refine (Finset.prod_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm.trans
        (Finset.prod_congr rfl fun y _ ↦ by rw [Finsupp.add_apply])
      have hb0 : b y = 0 := by
        have h0 : (b + c) y = 0 := Finsupp.notMem_support_iff.mp hy
        rw [Finsupp.add_apply] at h0
        omega
      rw [hb0, Nat.choose_zero_right]
    · intro g _ hg
      refine ite_eq_right fun h ↦ hg (funext fun y ↦ ?_)
      have e1 := DFunLike.congr_fun h (Sum.inl y)
      rw [(hval g y).1, Finsupp.sumElim_inl] at e1
      exact e1.symm
    · intro hb
      refine absurd (Fintype.mem_piFinset.mpr fun y ↦ Finset.mem_range.mpr ?_) hb
      rw [Finsupp.add_apply]
      omega
  · refine Finset.sum_eq_zero fun g hg ↦ ite_eq_right fun h ↦ hebc ?_
    ext y
    have e1 := DFunLike.congr_fun h (Sum.inl y)
    have e2 := DFunLike.congr_fun h (Sum.inr y)
    rw [(hval g y).1, Finsupp.sumElim_inl] at e1
    rw [(hval g y).2, Finsupp.sumElim_inr] at e2
    have hle := Finset.mem_range.mp (Fintype.mem_piFinset.mp hg y)
    rw [Finsupp.add_apply]
    omega

/-- The coefficient of `Y ^ b Y' ^ c` in `f(Y + Y')` is the product of the binomial coefficients
`(b x + c x).choose (b x)` times the coefficient of `f` at `b + c`. -/
theorem coeff_subst_add [Finite σ] (f : MvPowerSeries σ R) (b c : σ →₀ ℕ) :
    coeff (Finsupp.sumElim b c)
      (f.subst fun x ↦ (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) R)) =
      ((∏ x ∈ (b + c).support, (b x + c x).choose (b x) : ℕ) : R) * coeff (b + c) f := by
  have hs : HasSubst fun x : σ ↦ (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) R) :=
    hasSubst_of_constantCoeff_zero fun x ↦ by
      rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]
  rw [coeff_subst hs, finsum_eq_single _ (b + c) fun e he ↦ by
    rw [coeff_sumElim_prod_add_pow, ite_eq_right he, smul_zero], coeff_sumElim_prod_add_pow,
    ite_eq_left rfl, smul_eq_mul, mul_comm]

/-- Substituting variables `X (ι x)` into a series gives a series with no monomial that involves
a variable outside the range of `ι`. -/
theorem coeff_subst_X_eq_zero [Finite σ] {τ : Type*} (ι : σ → τ) (f : MvPowerSeries σ R)
    {m : τ →₀ ℕ} {z : τ} (hz : ∀ x, ι x ≠ z) (hm : m z ≠ 0) :
    coeff m (f.subst fun x ↦ (X (ι x) : MvPowerSeries τ R)) = 0 := by
  classical
  cases nonempty_fintype σ
  have hs : HasSubst fun x : σ ↦ (X (ι x) : MvPowerSeries τ R) :=
    hasSubst_of_constantCoeff_zero fun x ↦ constantCoeff_X _
  rw [coeff_subst hs]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp_rw [X_pow_eq]
  rw [prod_monomial, coeff_monomial, ite_eq_right, smul_zero]
  intro h
  apply hm
  rw [h, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [Finsupp.single_apply, ite_eq_right (hz x)]

/-- For `b, c ≠ 0`, the coefficient of `Y ^ b Y' ^ c` in `f(Y + Y') - f(Y) - f(Y')` is the
product of the binomial coefficients `(b x + c x).choose (b x)` times the coefficient of `f` at
`b + c`. -/
theorem coeff_addDefect [Finite σ] (f : MvPowerSeries σ R) {b c : σ →₀ ℕ} (hb : b ≠ 0)
    (hc : c ≠ 0) :
    coeff (Finsupp.sumElim b c) (addDefect f) =
      ((∏ x ∈ (b + c).support, (b x + c x).choose (b x) : ℕ) : R) * coeff (b + c) f := by
  obtain ⟨y, hy⟩ : ∃ y, b y ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (Finsupp.ext h)
  obtain ⟨z, hz⟩ : ∃ z, c z ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (Finsupp.ext h)
  have h1 := coeff_subst_X_eq_zero (Sum.inl : σ → σ ⊕ σ) f (m := Finsupp.sumElim b c)
    (z := Sum.inr z) (fun x ↦ Sum.inl_ne_inr) hz
  have h2 := coeff_subst_X_eq_zero (Sum.inr : σ → σ ⊕ σ) f (m := Finsupp.sumElim b c)
    (z := Sum.inl y) (fun x ↦ Sum.inr_ne_inl) hy
  rw [addDefect, map_sub, map_sub, h1, h2, sub_zero, sub_zero, coeff_subst_add]

end Defect

section Norm

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]
  {σ : Type*} [Finite σ]

/-- A series that is additive up to an error of norm `≤ r` has coefficients of norm `≤ r` at all
non-zero exponents that are not pure `p`-powers. -/
theorem norm_coeff_le_of_addDefect (hpK : ‖(p : K)‖ < 1) {f : MvPowerSeries σ K} {r : ℝ}
    (hadd : ∀ e, ‖coeff e (addDefect f)‖ ≤ r) {a : σ →₀ ℕ} (ha : a ≠ 0) (h : ¬ IsPure p a) :
    ‖coeff a f‖ ≤ r := by
  obtain ⟨b, c, hb, hc, rfl, hd⟩ := exists_split_of_not_isPure ha h
  simp only [Finsupp.add_apply] at hd
  have e := hadd (Finsupp.sumElim b c)
  rwa [coeff_addDefect f hb hc, norm_mul, norm_natCast_eq_one hpK hd, one_mul] at e

/-- A series that is additive up to an error of norm `< 1` has coefficients of norm `< 1` at all
non-zero exponents that are not pure `p`-powers. -/
theorem norm_coeff_lt_one_of_addDefect (hpK : ‖(p : K)‖ < 1) {f : MvPowerSeries σ K}
    (hadd : ∀ e, ‖coeff e (addDefect f)‖ < 1) {a : σ →₀ ℕ} (ha : a ≠ 0) (h : ¬ IsPure p a) :
    ‖coeff a f‖ < 1 := by
  obtain ⟨b, c, hb, hc, rfl, hd⟩ := exists_split_of_not_isPure ha h
  simp only [Finsupp.add_apply] at hd
  have e := hadd (Finsupp.sumElim b c)
  rwa [coeff_addDefect f hb hc, norm_mul, norm_natCast_eq_one hpK hd, one_mul] at e

/-! ### Part 3: pure-power series are stable under composition -/

variable {τ : Type*} [Finite τ] {f : MvPowerSeries τ K} {L : τ → MvPowerSeries σ K}

omit [Finite σ] in
/-- The common step of the two composition theorems. Let `f` be integral with constant term of
norm `< 1` and coefficients of norm `< 1` at the non-zero exponents that are not pure, and `L` an
integral family without constant terms. Let `a` be an exponent such that there are no `t`, `k`,
`m` with `a = p ^ k • m`, the coefficient of `f` at `X t ^ p ^ k` of norm `1` and the coefficient
of `L t` at `m` of norm `1`. Then the coefficient of `f ∘ L` at `a` has norm `< 1`. -/
theorem norm_coeff_subst_lt_one_of_forall (hpK : ‖(p : K)‖ < 1) (hf : ∀ e, ‖coeff e f‖ ≤ 1)
    (hf0 : ‖constantCoeff f‖ < 1) (hfp : ∀ e, e ≠ 0 → ¬ IsPure p e → ‖coeff e f‖ < 1)
    (hL : ∀ t a, ‖coeff a (L t)‖ ≤ 1) (hL0 : ∀ t, constantCoeff (L t) = 0) {a : σ →₀ ℕ}
    (h : ∀ t k m, ‖coeff (Finsupp.single t (p ^ k)) f‖ = 1 → a = p ^ k • m →
      ‖coeff m (L t)‖ ≠ 1) :
    ‖coeff a (f.subst L)‖ < 1 := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hL0)]
  refine finsum_induction (‖·‖ < 1) (by rw [norm_zero]; exact zero_lt_one)
    (fun x y hx hy ↦ (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)) fun e ↦ ?_
  rw [smul_eq_mul, norm_mul]
  have hP := Tate.Evaluation.norm_coeff_finsupp_prod_le hL e a
  by_cases he : ‖coeff e f‖ < 1
  · exact (mul_le_of_le_one_right (norm_nonneg _) hP).trans_lt he
  · have he1 : ‖coeff e f‖ = 1 := le_antisymm (hf e) (not_lt.mp he)
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [coeff_zero_eq_constantCoeff_apply] at he
      exact he hf0
    obtain ⟨t, k, rfl⟩ : IsPure p e := by
      by_contra hp'
      exact he (hfp e he0 hp')
    rw [he1, one_mul]
    rw [Finsupp.prod_single_index (h := fun t k ↦ L t ^ k) (pow_zero _)] at hP ⊢
    refine lt_of_le_of_ne hP fun h1 ↦ ?_
    obtain ⟨m, hm, hm1⟩ :=
      (Tate.FrobeniusPowerSeries.norm_coeff_pow_prime_pow_eq_one_iff hpK (hL t) k a).mp h1
    exact h t k m he1 hm hm1

omit [Finite σ] in
/-- Pure-power series are stable under composition. Let `f` be integral with constant term of
norm `< 1` and coefficients of norm `< 1` at the non-zero exponents that are not pure, and `L` an
integral family without constant terms whose coefficients at the exponents that are not pure have
norm `< 1`. Then the coefficients of `f ∘ L` at the exponents that are not pure have
norm `< 1`. -/
theorem norm_coeff_subst_lt_one_of_pure (hpK : ‖(p : K)‖ < 1) (hf : ∀ e, ‖coeff e f‖ ≤ 1)
    (hf0 : ‖constantCoeff f‖ < 1) (hfp : ∀ e, e ≠ 0 → ¬ IsPure p e → ‖coeff e f‖ < 1)
    (hL : ∀ t a, ‖coeff a (L t)‖ ≤ 1) (hL0 : ∀ t, constantCoeff (L t) = 0)
    (hLp : ∀ t a, ¬ IsPure p a → ‖coeff a (L t)‖ < 1) {a : σ →₀ ℕ} (ha : ¬ IsPure p a) :
    ‖coeff a (f.subst L)‖ < 1 := by
  refine norm_coeff_subst_lt_one_of_forall hpK hf hf0 hfp hL hL0 fun t k m _ hm hm1 ↦ ha ?_
  obtain ⟨x, j, rfl⟩ : IsPure p m := by
    by_contra hn
    exact (hLp t m hn).ne hm1
  exact ⟨x, k + j, by rw [hm, Finsupp.smul_single, smul_eq_mul, pow_add]⟩

omit [Finite σ] in
/-- Composition of pure-power series, keeping track of the pure powers. Let `f` be integral with
constant term of norm `< 1` and coefficients of norm `< 1` at the non-zero exponents that are not
pure, and `L` an integral family without constant terms. Let `R t x j` hold whenever the
coefficient of `L t` at `X x ^ p ^ j` has norm `1`, and let `Q x (k + j)` hold whenever the
coefficient of `f` at `X t ^ p ^ k` has norm `1` and `R t x j` holds. Then the coefficient of
`f ∘ L` at `X x ^ p ^ n` has norm `< 1` unless `Q x n` holds. -/
theorem norm_coeff_subst_single_lt_one (hpK : ‖(p : K)‖ < 1) (hf : ∀ e, ‖coeff e f‖ ≤ 1)
    (hf0 : ‖constantCoeff f‖ < 1) (hfp : ∀ e, e ≠ 0 → ¬ IsPure p e → ‖coeff e f‖ < 1)
    (hL : ∀ t a, ‖coeff a (L t)‖ ≤ 1) (hL0 : ∀ t, constantCoeff (L t) = 0)
    {R : τ → σ → ℕ → Prop} {Q : σ → ℕ → Prop}
    (hLR : ∀ t x j, ‖coeff (Finsupp.single x (p ^ j)) (L t)‖ = 1 → R t x j)
    (hfQ : ∀ t k, ‖coeff (Finsupp.single t (p ^ k)) f‖ = 1 → ∀ x j, R t x j → Q x (k + j))
    (x : σ) (n : ℕ) (hQ : ¬ Q x n) :
    ‖coeff (Finsupp.single x (p ^ n)) (f.subst L)‖ < 1 := by
  refine norm_coeff_subst_lt_one_of_forall hpK hf hf0 hfp hL hL0 fun t k m ht hm hm1 ↦ hQ ?_
  obtain ⟨j, rfl, rfl⟩ := exists_of_single_eq_smul hm
  exact hfQ t k ht x j (hLR t x j hm1)

end Norm

end Tate.AdditiveSeries

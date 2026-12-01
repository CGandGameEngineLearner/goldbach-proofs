import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Reduction of the character identity to the Artin–Schreier equation (node C1)

Source: `h1-full-proof-audit.md`, §3, lines 135–152, from "Take an integral character chi" to
equation (4) and the sentence "The omitted coefficients have strictly positive valuation,
including p=2". There `log χ = ∑ b Z`, `b = ϖ b̂`, `ϖ ^ (p - 1) = -p`, `ψ = (χ - 1) / ϖ` is
integral, and "Comparing `χ ^ p = (1 + ϖ ψ) ^ p` with `exp (p log χ)` gives the polynomial
identity over the residue field `ψ̄ - ψ̄ ^ p = ∑ b̂ Z̄`" (4).

This file formalises that comparison as power-series algebra over a commutative ring `O` with an
element `ϖ` such that `ϖ ^ (p - 1) = -p`, in `MvPowerSeries σ O`. Here `L` stands for
`∑ b̂ Z`, so that `log χ = ϖ L`.

* `one_add_mul_pow` (K1): `(1 + ϖ ψ) ^ p = 1 + p ϖ (ψ - ψ ^ p) + p ϖ · ϖ · binomErr`.
* `expCoeff`, `factorial_mul_expCoeff`: elements `e n` of `O` with `n ! * e n = p ^ (n - 1)`,
  when every natural number prime to `p` is a unit of `O`.
* `Exp₁`, `Exp₁_eq` (K2): the series `Exp₁ L = ∑_{n ≥ 1} e n ϖ ^ (n - 1) L ^ n`, which is
  "`(exp (p ϖ L) - 1) / (p ϖ)`", and `Exp₁ L = L + ϖ · expErrSubst L`.
* `map_one_add_mul_Exp₁`: over a `ℚ`-algebra, `1 + p ϖ Exp₁ L` becomes `exp (p ϖ L)`.
* `psi_sub_pow_sub_eq` (K3): if `(1 + ϖ ψ) ^ p = 1 + p ϖ Exp₁ L` and multiplication by `p ϖ` is
  injective on `O`, then `ψ - ψ ^ p - L = ϖ · (expErrSubst L - binomErr ψ)`;
  `map_psi_sub_pow_eq` is equation (4) modulo any ideal containing `ϖ`.
* `polynomial_psi_sub_pow_eq` (K4): the same identity for polynomials over the quotient.
-/

open scoped Nat

namespace Tate.CharacterReduction

variable {σ O : Type*} [CommRing O]

/-! ### (K1) The binomial side -/

/-- The error term of the binomial side, audit line 147 ("comparing `χ ^ p = (1 + ϖ ψ) ^ p`"):
the series `∑_{2 ≤ k ≤ p - 1} (choose p k / p) ϖ ^ (k - 2) ψ ^ k`, indexed by `k - 2`. It is
zero for `p = 2`. -/
noncomputable def binomErr (p : ℕ) (ϖ : O) (ψ : MvPowerSeries σ O) : MvPowerSeries σ O :=
  ∑ k ∈ Finset.range (p - 2),
    MvPowerSeries.C (((p.choose (k + 2) / p : ℕ) : O) * ϖ ^ k) * ψ ^ (k + 2)

/-- For `p = 2` the error term of the binomial side is zero (audit line 151, "including
p=2"). -/
@[simp]
theorem binomErr_two (ϖ : O) (ψ : MvPowerSeries σ O) : binomErr 2 ϖ ψ = 0 := by
  simp [binomErr]

/-- (K1) The binomial side of the comparison (audit line 147): if `ϖ ^ (p - 1) = -p` then
`(1 + ϖ ψ) ^ p = 1 + p ϖ (ψ - ψ ^ p) + p ϖ · ϖ · binomErr p ϖ ψ`. The terms `2 ≤ k ≤ p - 1` of
the binomial expansion are divisible by `p ϖ ^ 2`, and the last term is `ϖ ^ p ψ ^ p =
-p ϖ ψ ^ p`. -/
theorem one_add_mul_pow {p : ℕ} (hp : p.Prime) {ϖ : O} (hϖ : ϖ ^ (p - 1) = -(p : O))
    (ψ : MvPowerSeries σ O) :
    (1 + MvPowerSeries.C ϖ * ψ) ^ p =
      1 + MvPowerSeries.C ((p : O) * ϖ) * (ψ - ψ ^ p) +
        MvPowerSeries.C ((p : O) * ϖ) * MvPowerSeries.C ϖ * binomErr p ϖ ψ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have htop : ϖ ^ (q + 2) = -((q + 2 : ℕ) : O) * ϖ := by
    rw [pow_succ, show q + 1 = q + 2 - 1 from rfl, hϖ]
  have hterm : ∀ k ∈ Finset.range q,
      (MvPowerSeries.C ϖ * ψ) ^ (k + 2) * 1 ^ (q + 2 - (k + 2)) *
          (((q + 2).choose (k + 2) : ℕ) : MvPowerSeries σ O) =
        MvPowerSeries.C (((q + 2 : ℕ) : O) * ϖ) * MvPowerSeries.C ϖ *
          (MvPowerSeries.C ((((q + 2).choose (k + 2) / (q + 2) : ℕ) : O) * ϖ ^ k) *
            ψ ^ (k + 2)) := by
    intro k hk
    have hk' : k + 2 < q + 2 := by have := Finset.mem_range.mp hk; omega
    have hdvd : q + 2 ∣ (q + 2).choose (k + 2) := hp.dvd_choose_self (by omega) hk'
    have hcast : (((q + 2).choose (k + 2) : ℕ) : MvPowerSeries σ O) =
        MvPowerSeries.C (((q + 2 : ℕ) : O) * (((q + 2).choose (k + 2) / (q + 2) : ℕ) : O)) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, map_natCast]
    rw [hcast]
    simp only [map_mul, map_pow]
    ring
  rw [add_comm (1 : MvPowerSeries σ O), add_pow, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hpow : (MvPowerSeries.C ϖ * ψ) ^ (q + 2) =
      -(MvPowerSeries.C (((q + 2 : ℕ) : O) * ϖ) * ψ ^ (q + 2)) := by
    rw [mul_pow, ← map_pow, htop, neg_mul, map_neg, neg_mul]
  rw [hpow]
  simp only [binomErr, Nat.add_sub_cancel, Nat.choose_self, Nat.choose_one_right,
    Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, pow_zero, zero_add, pow_one,
    Nat.sub_self, map_mul, map_natCast]
  push_cast
  ring

/-! ### (K2) The exponential side -/

/-- The element `e n` of `O` which is "`p ^ (n - 1) / n !`" (audit lines 141–143 and 147: the
coefficients of `exp (p log χ)`). Writing `n ! = p ^ v * m` with `m` prime to `p`, it is
`p ^ (n - 1 - v) * m⁻¹`, where `m⁻¹` is `Ring.inverse` (the inverse if `m` is a unit of `O`). -/
noncomputable def expCoeff (p : ℕ) (O : Type*) [CommRing O] (n : ℕ) : O :=
  (p : O) ^ (n - 1 - (n !).factorization p) * Ring.inverse ((ordCompl[p] (n !) : ℕ) : O)

/-- The defining property of `expCoeff`: if every natural number prime to `p` is a unit of `O`,
then `n ! * e n = p ^ (n - 1)` for `n ≥ 1`. It uses `v_p (n !) < n`. -/
theorem factorial_mul_expCoeff {p : ℕ} (hp : p.Prime)
    (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) {n : ℕ} (hn : n ≠ 0) :
    ((n ! : ℕ) : O) * expCoeff p O n = (p : O) ^ (n - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hv : (n !).factorization p ≤ n - 1 := by
    have h := multiplicity_factorial_lt_of_ne_zero p hn
    rw [Nat.multiplicity_eq_factorization hp] at h
    omega
  have hm : IsUnit ((ordCompl[p] (n !) : ℕ) : O) :=
    hunit _ (Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero n))
  have hfac : ((n ! : ℕ) : O) =
      (p : O) ^ (n !).factorization p * ((ordCompl[p] (n !) : ℕ) : O) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  rw [hfac, expCoeff, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hv,
    Ring.mul_inverse_cancel _ hm, mul_one]

/-- The first coefficient is `e 1 = 1`. -/
@[simp]
theorem expCoeff_one (p : ℕ) : expCoeff p O 1 = 1 := by
  simp [expCoeff]

/-- The one-variable series `∑_{n ≥ 1} e n ϖ ^ (n - 1) X ^ n`, which is
"`(exp (p ϖ X) - 1) / (p ϖ)`" (audit line 147). -/
noncomputable def expSeries (p : ℕ) (ϖ : O) : PowerSeries O :=
  PowerSeries.mk fun n => if n = 0 then 0 else expCoeff p O n * ϖ ^ (n - 1)

/-- The one-variable error series `∑_{n ≥ 2} e n ϖ ^ (n - 2) X ^ n` of the exponential side
(audit line 151: "the omitted coefficients have strictly positive valuation"). -/
noncomputable def expErr (p : ℕ) (ϖ : O) : PowerSeries O :=
  PowerSeries.mk fun n => if n < 2 then 0 else expCoeff p O n * ϖ ^ (n - 2)

/-- In one variable, `expSeries = X + ϖ · expErr`: every term `n ≥ 2` carries a factor `ϖ`. -/
theorem expSeries_eq (p : ℕ) (ϖ : O) :
    expSeries p ϖ = PowerSeries.X + PowerSeries.C ϖ * expErr p ϖ := by
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, expSeries, expErr,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases n with _ | _ | n
  · simp
  · simp
  · have h1 : ¬ (n + 1 + 1 < 2) := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, h1,
      Nat.add_eq_right, zero_add]
    rw [show n + 1 + 1 - 1 = (n + 1 + 1 - 2) + 1 from by omega, pow_succ]
    ring

/-- The series `Exp₁ L = ∑_{n ≥ 1} e n ϖ ^ (n - 1) L ^ n` in `MvPowerSeries σ O`, defined by
substituting `L` in `expSeries` (meaningful when `L` has constant coefficient zero). It is the
"integral exponential of `p ϖ L`, minus one, divided by `p ϖ`" (audit line 147, with
`log χ = ϖ L`). -/
noncomputable def Exp₁ (p : ℕ) (ϖ : O) (L : MvPowerSeries σ O) : MvPowerSeries σ O :=
  (expSeries p ϖ).subst L

/-- The error term of the exponential side: `∑_{n ≥ 2} e n ϖ ^ (n - 2) L ^ n`, defined by
substituting `L` in `expErr`. -/
noncomputable def expErrSubst (p : ℕ) (ϖ : O) (L : MvPowerSeries σ O) : MvPowerSeries σ O :=
  (expErr p ϖ).subst L

/-- (K2) The exponential side (audit lines 147 and 151): `Exp₁ L = L + ϖ · expErrSubst L` when
`L` has constant coefficient zero. -/
theorem Exp₁_eq (p : ℕ) (ϖ : O) {L : MvPowerSeries σ O}
    (hL : MvPowerSeries.constantCoeff L = 0) :
    Exp₁ p ϖ L = L + MvPowerSeries.C ϖ * expErrSubst p ϖ L := by
  have ha : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero hL
  rw [Exp₁, expErrSubst, expSeries_eq, PowerSeries.subst_add ha, PowerSeries.subst_mul ha,
    PowerSeries.subst_X ha, PowerSeries.subst_C]

/-- The coefficients of `Exp₁ L` are those of `∑_{n ≥ 1} e n ϖ ^ (n - 1) L ^ n`: at each
monomial the sum over `n` is finite. This justifies the description of `Exp₁` as that sum. -/
theorem coeff_Exp₁ (p : ℕ) (ϖ : O) {L : MvPowerSeries σ O}
    (hL : MvPowerSeries.constantCoeff L = 0) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (Exp₁ p ϖ L) =
      ∑ᶠ n : ℕ, (if n = 0 then 0 else expCoeff p O n * ϖ ^ (n - 1)) *
        MvPowerSeries.coeff d (L ^ n) := by
  rw [Exp₁, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hL)]
  simp [expSeries, PowerSeries.coeff_mk]

/-! ### (K3) The comparison -/

/-- (K3) The comparison of `χ ^ p = (1 + ϖ ψ) ^ p` with `exp (p log χ)` (audit lines 147–151):
if `(1 + ϖ ψ) ^ p = 1 + p ϖ Exp₁ L` in `MvPowerSeries σ O`, `ϖ ^ (p - 1) = -p`, and
multiplication by `p ϖ` is injective on `O`, then
`ψ - ψ ^ p - L = ϖ · (expErrSubst L - binomErr ψ)`. -/
theorem psi_sub_pow_sub_eq {p : ℕ} (hp : p.Prime) {ϖ : O} (hϖ : ϖ ^ (p - 1) = -(p : O))
    (hinj : ∀ a : O, (p : O) * ϖ * a = 0 → a = 0) {ψ L : MvPowerSeries σ O}
    (hL : MvPowerSeries.constantCoeff L = 0)
    (h : (1 + MvPowerSeries.C ϖ * ψ) ^ p = 1 + MvPowerSeries.C ((p : O) * ϖ) * Exp₁ p ϖ L) :
    ψ - ψ ^ p - L = MvPowerSeries.C ϖ * (expErrSubst p ϖ L - binomErr p ϖ ψ) := by
  rw [one_add_mul_pow hp hϖ, Exp₁_eq p ϖ hL] at h
  have h0 : MvPowerSeries.C ((p : O) * ϖ) *
      (ψ - ψ ^ p - L - MvPowerSeries.C ϖ * (expErrSubst p ϖ L - binomErr p ϖ ψ)) = 0 := by
    linear_combination h
  rw [← sub_eq_zero]
  ext d
  apply hinj
  rw [← MvPowerSeries.coeff_C_mul, h0, map_zero]

/-- (K3), coefficientwise: every coefficient of `ψ - ψ ^ p - L` lies in the ideal generated by
`ϖ` (audit line 151: "the omitted coefficients have strictly positive valuation, including
p=2"). -/
theorem coeff_psi_sub_pow_sub_mem {p : ℕ} (hp : p.Prime) {ϖ : O} (hϖ : ϖ ^ (p - 1) = -(p : O))
    (hinj : ∀ a : O, (p : O) * ϖ * a = 0 → a = 0) {ψ L : MvPowerSeries σ O}
    (hL : MvPowerSeries.constantCoeff L = 0)
    (h : (1 + MvPowerSeries.C ϖ * ψ) ^ p = 1 + MvPowerSeries.C ((p : O) * ϖ) * Exp₁ p ϖ L)
    (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (ψ - ψ ^ p - L) ∈ Ideal.span {ϖ} := by
  rw [psi_sub_pow_sub_eq hp hϖ hinj hL h, MvPowerSeries.coeff_C_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- (K3), equation (4) of the audit (line 149), for every prime `p` including `2`: modulo any
ideal `𝔪` containing `ϖ`, the reductions satisfy `ψ̄ - ψ̄ ^ p = L̄`. -/
theorem map_psi_sub_pow_eq {p : ℕ} (hp : p.Prime) {ϖ : O} (hϖ : ϖ ^ (p - 1) = -(p : O))
    (hinj : ∀ a : O, (p : O) * ϖ * a = 0 → a = 0) {𝔪 : Ideal O} (hϖ𝔪 : ϖ ∈ 𝔪)
    {ψ L : MvPowerSeries σ O} (hL : MvPowerSeries.constantCoeff L = 0)
    (h : (1 + MvPowerSeries.C ϖ * ψ) ^ p = 1 + MvPowerSeries.C ((p : O) * ϖ) * Exp₁ p ϖ L) :
    MvPowerSeries.map (Ideal.Quotient.mk 𝔪) ψ - MvPowerSeries.map (Ideal.Quotient.mk 𝔪) ψ ^ p =
      MvPowerSeries.map (Ideal.Quotient.mk 𝔪) L := by
  have h1 := congrArg (MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk 𝔪))
    (psi_sub_pow_sub_eq hp hϖ hinj hL h)
  rw [map_mul, MvPowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hϖ𝔪, map_zero, zero_mul,
    map_sub, map_sub, map_pow, sub_eq_zero] at h1
  exact h1

/-! ### (K4) The polynomial form -/

/-- (K4) Equation (4) of the audit (line 149) as a polynomial identity: if the reductions of `ψ`
and `L` modulo `𝔪` are the polynomials `P` and `Q`, then `P - P ^ p = Q` in
`MvPolynomial σ (O ⧸ 𝔪)`. -/
theorem polynomial_psi_sub_pow_eq {p : ℕ} (hp : p.Prime) {ϖ : O}
    (hϖ : ϖ ^ (p - 1) = -(p : O)) (hinj : ∀ a : O, (p : O) * ϖ * a = 0 → a = 0)
    {𝔪 : Ideal O} (hϖ𝔪 : ϖ ∈ 𝔪) {ψ L : MvPowerSeries σ O}
    (hL : MvPowerSeries.constantCoeff L = 0)
    (h : (1 + MvPowerSeries.C ϖ * ψ) ^ p = 1 + MvPowerSeries.C ((p : O) * ϖ) * Exp₁ p ϖ L)
    {P Q : MvPolynomial σ (O ⧸ 𝔪)}
    (hP : MvPowerSeries.map (Ideal.Quotient.mk 𝔪) ψ = (P : MvPowerSeries σ (O ⧸ 𝔪)))
    (hQ : MvPowerSeries.map (Ideal.Quotient.mk 𝔪) L = (Q : MvPowerSeries σ (O ⧸ 𝔪))) :
    P - P ^ p = Q := by
  apply MvPolynomial.coe_injective
  have hsub : ((P - P ^ p : MvPolynomial σ (O ⧸ 𝔪)) : MvPowerSeries σ (O ⧸ 𝔪)) =
      (P : MvPowerSeries σ (O ⧸ 𝔪)) - (P : MvPowerSeries σ (O ⧸ 𝔪)) ^ p := by
    rw [← MvPolynomial.coe_pow]
    exact map_sub MvPolynomial.coeToMvPowerSeries.ringHom P (P ^ p)
  rw [hsub, ← hP, ← hQ]
  exact map_psi_sub_pow_eq hp hϖ hinj hϖ𝔪 hL h

/-! ### The link with the exponential series -/

/-- In one variable over a `ℚ`-algebra `K`: the image of `1 + p ϖ · expSeries` under a ring
homomorphism `φ : O → K` is the exponential series rescaled by `φ (p ϖ)`, that is
`exp (p ϖ X)`. It uses `n ! * e n = p ^ (n - 1)`. -/
theorem map_one_add_mul_expSeries {p : ℕ} (hp : p.Prime)
    (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) (ϖ : O)
    {K : Type*} [CommRing K] [Algebra ℚ K] (φ : O →+* K) :
    PowerSeries.map φ (1 + PowerSeries.C ((p : O) * ϖ) * expSeries p ϖ) =
      PowerSeries.rescale (φ ((p : O) * ϖ)) (PowerSeries.exp K) := by
  ext n
  rw [PowerSeries.coeff_map, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, expSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : n ≠ 0 := hn.ne'
    have hfac : (n ! : K) * φ (expCoeff p O n) = (p : K) ^ (n - 1) := by
      have := congrArg φ (factorial_mul_expCoeff (O := O) hp hunit hn0)
      simpa using this
    have hne : IsUnit (n ! : K) := by
      have : (n ! : K) = algebraMap ℚ K (n ! : ℚ) := by simp
      rw [this]
      exact (IsUnit.mk0 _ (by exact_mod_cast Nat.factorial_ne_zero n)).map _
    have hinv : algebraMap ℚ K (1 / (n ! : ℚ)) * (n ! : K) = 1 := by
      rw [show (n ! : K) = algebraMap ℚ K (n ! : ℚ) by simp, ← map_mul,
        one_div_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero n), map_one]
    simp only [hn0, ite_false, zero_add, map_mul, map_pow, map_natCast]
    apply hne.mul_left_cancel
    have hsplit : (p : K) ^ n * φ ϖ ^ n = (p : K) * φ ϖ * ((p : K) ^ (n - 1) * φ ϖ ^ (n - 1)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [mul_pow]
    linear_combination ((p : K) * φ ϖ * φ ϖ ^ (n - 1)) * hfac - hsplit -
      ((p : K) ^ n * φ ϖ ^ n) * hinv

/-- The characteristic property of `Exp₁`, justifying its name (audit line 147, "`exp (p log
χ)`" with `log χ = ϖ L`): for a ring homomorphism `φ : O → K` to a `ℚ`-algebra, if every natural
number prime to `p` is a unit of `O` and `L` has constant coefficient zero, the image of
`1 + p ϖ Exp₁ L` in `MvPowerSeries σ K` is the exponential series evaluated at the image of
`p ϖ L`. -/
theorem map_one_add_mul_Exp₁ {p : ℕ} (hp : p.Prime)
    (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) (ϖ : O)
    {K : Type*} [CommRing K] [Algebra ℚ K] (φ : O →+* K) {L : MvPowerSeries σ O}
    (hL : MvPowerSeries.constantCoeff L = 0) :
    MvPowerSeries.map φ (1 + MvPowerSeries.C ((p : O) * ϖ) * Exp₁ p ϖ L) =
      (PowerSeries.exp K).subst (MvPowerSeries.map φ (MvPowerSeries.C ((p : O) * ϖ) * L)) := by
  have ha : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero hL
  have hM : MvPowerSeries.constantCoeff (MvPowerSeries.map φ L) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hL, map_zero]
  have hb : PowerSeries.HasSubst (MvPowerSeries.map φ L) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hM
  have hlhs : (1 : MvPowerSeries σ O) + MvPowerSeries.C ((p : O) * ϖ) * Exp₁ p ϖ L =
      (1 + PowerSeries.C ((p : O) * ϖ) * expSeries p ϖ).subst L := by
    rw [PowerSeries.subst_add ha, PowerSeries.subst_mul ha, PowerSeries.subst_C, Exp₁,
      ← map_one PowerSeries.C, PowerSeries.subst_C, map_one]
  have hrhs : MvPowerSeries.map φ (MvPowerSeries.C ((p : O) * ϖ) * L) =
      (φ ((p : O) * ϖ) • (PowerSeries.X : PowerSeries K)).subst (MvPowerSeries.map φ L) := by
    rw [PowerSeries.subst_smul hb, PowerSeries.subst_X hb, map_mul, MvPowerSeries.map_C,
      MvPowerSeries.smul_eq_C_mul]
  rw [hlhs, PowerSeries.map_subst ha, map_one_add_mul_expSeries hp hunit, hrhs,
    PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' _) hb]

end Tate.CharacterReduction

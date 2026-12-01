import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Finset.Prod

/-!
# The Hecke action on Fourier coefficient systems

Shimura, *The special values of the zeta functions associated with Hilbert modular forms* (1978),
(2.20)–(2.23), as used by Dasgupta–Kakde, §7.2: on the Fourier coefficients `c(m)` of a Hilbert
modular form of weight `k` and nebentypus `ψ`, indexed by the nonzero integral ideals `m`, the Hecke
operator of a prime `q` acts by

`c(m, T_q f) = c(q m, f) + ψ(q) N(q)^(k-1) c(m / q, f)`,

the second term being absent when `q ∤ m`, and for every nonzero ideal `n`

`c(m, T_n f) = ∑_{a ∣ m, a ∣ n} ψ(a) N(a)^(k-1) c(m n / a², f)`.

This file proves the algebra of these operators, with no modular form in it. The index set is any
commutative cancellative monoid `M` (for forms: the nonzero ideals), the weight is any multiplicative
map `w : M →* R` (for forms: `w a = ψ(a) N(a)^(k-1)`, extended by zero at the level), and the
coefficients lie in any `R`-module `V`.

* `shift n` is `c ↦ (m ↦ c (n m))` and `back w a` is `c ↦ (m ↦ w a • c (m / a))`, zero when `a ∤ m`.
  Both are multiplicative in their index, `shift a ∘ back w a = w a`, and `shift b` commutes with
  `back w a` when `a ∣ b m` implies `a ∣ m` (`DvdCancels a b`).
* `heckePrime w q = shift q + back w q`; two of them commute (`commute_heckePrime`).
* `hecke w n = ∑_{a b = n} back w a ∘ shift b`; `hecke_apply` is the formula above,
  `hecke_apply_one` says `c(1, T_n f) = c(n, f)`, and `hecke_irreducible` identifies `hecke w q`
  with `heckePrime w q`.
* `hecke_prime_pow` and `heckePrime_mul_hecke_prime_pow`:
  `T_q T_{q^(r+1)} = T_{q^(r+2)} + w(q) T_{q^r}`.
* `hecke_mul_of_isRelPrime`: `T_{m n} = T_m T_n` for `m` prime to `n`, in a monoid where every
  element is primal.
* `hecke_prime_pow_mem_adjoin`: `T_{q^r}` is a polynomial in `T_q`.
-/

open Finset

namespace New.BrumerStark.HeckeCoeff

variable {M R V : Type*} [CommMonoid M] [IsLeftCancelMul M] [CommSemiring R]
  [AddCommMonoid V] [Module R V]

/-- The quotient `m / a` of a multiple `m` of `a`. -/
noncomputable def quot (a m : M) (h : a ∣ m) : M := h.choose

omit [IsLeftCancelMul M] in
theorem mul_quot {a m : M} (h : a ∣ m) : a * quot a m h = m := h.choose_spec.symm

theorem quot_eq {a m b : M} (h : a ∣ m) (hb : a * b = m) : quot a m h = b :=
  mul_left_cancel ((mul_quot h).trans hb.symm)

variable (R V) in
/-- The operator `c ↦ (m ↦ c (n m))` on coefficient systems. -/
def shift (n : M) : Module.End R (M → V) where
  toFun c m := c (n * m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsLeftCancelMul M] in
@[simp] theorem shift_apply (n : M) (c : M → V) (m : M) : shift R V n c m = c (n * m) := rfl

open Classical in
/-- The operator `c ↦ (m ↦ w a • c (m / a))`, with value zero at the `m` that `a` does not
divide. -/
noncomputable def back (w : M →* R) (a : M) : Module.End R (M → V) where
  toFun c m := if h : a ∣ m then w a • c (quot a m h) else 0
  map_add' c d := by
    funext m
    by_cases h : a ∣ m
    · simp only [h, ↓reduceDIte, Pi.add_apply, smul_add]
    · simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' r c := by
    funext m
    by_cases h : a ∣ m
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
      exact smul_comm (w a) r _
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_zero]

omit [IsLeftCancelMul M] in
theorem back_apply_of_dvd (w : M →* R) {a m : M} (h : a ∣ m) (c : M → V) :
    back w a c m = w a • c (quot a m h) := by
  simp only [back, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]

omit [IsLeftCancelMul M] in
theorem back_apply_of_not_dvd (w : M →* R) {a m : M} (h : ¬a ∣ m) (c : M → V) :
    back w a c m = 0 := by
  simp only [back, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]

theorem back_apply_mul (w : M →* R) (a m : M) (c : M → V) :
    back w a c (a * m) = w a • c m := by
  rw [back_apply_of_dvd w (Dvd.intro m rfl), quot_eq _ rfl]

omit [IsLeftCancelMul M] in
theorem shift_one : shift R V (1 : M) = 1 := by
  refine LinearMap.ext fun c ↦ funext fun m ↦ ?_
  show c (1 * m) = c m
  rw [one_mul]

omit [IsLeftCancelMul M] in
theorem shift_mul (a b : M) : shift R V (a * b) = shift R V a * shift R V b := by
  refine LinearMap.ext fun c ↦ funext fun m ↦ ?_
  show c (a * b * m) = c (b * (a * m))
  rw [mul_comm a b, mul_assoc]

theorem back_one (w : M →* R) : back (V := V) w 1 = 1 := by
  refine LinearMap.ext fun c ↦ funext fun m ↦ ?_
  show back w 1 c m = c m
  rw [back_apply_of_dvd w (one_dvd m), quot_eq _ (one_mul m), map_one, one_smul]

theorem back_mul (w : M →* R) (a b : M) :
    back (V := V) w (a * b) = back w a * back w b := by
  refine LinearMap.ext fun c ↦ funext fun m ↦ ?_
  show back w (a * b) c m = back w a (back w b c) m
  by_cases h : a * b ∣ m
  · obtain ⟨t, rfl⟩ := h
    rw [back_apply_mul, mul_assoc, back_apply_mul, back_apply_mul, map_mul, smul_smul]
  · rw [back_apply_of_not_dvd w h]
    by_cases ha : a ∣ m
    · obtain ⟨s, rfl⟩ := ha
      rw [back_apply_mul, back_apply_of_not_dvd w fun hb ↦ h (mul_dvd_mul_left a hb), smul_zero]
    · rw [back_apply_of_not_dvd w ha]

variable (R V) in
/-- `shift` as a homomorphism of monoids. -/
def shiftHom : M →* Module.End R (M → V) where
  toFun := shift R V
  map_one' := shift_one
  map_mul' := shift_mul

/-- `back w` as a homomorphism of monoids. -/
noncomputable def backHom (w : M →* R) : M →* Module.End R (M → V) where
  toFun := back w
  map_one' := back_one w
  map_mul' := back_mul w

omit [IsLeftCancelMul M] in
theorem shift_pow (a : M) (r : ℕ) : shift R V (a ^ r) = shift R V a ^ r :=
  map_pow (shiftHom R V) a r

theorem back_pow (w : M →* R) (a : M) (r : ℕ) : back (V := V) w (a ^ r) = back w a ^ r :=
  map_pow (backHom w) a r

/-- Moving back by `a` and then shifting by `a` is multiplication by the weight of `a`. -/
theorem shift_mul_back_self (w : M →* R) (a : M) :
    shift R V a * back w a = w a • (1 : Module.End R (M → V)) := by
  refine LinearMap.ext fun c ↦ funext fun m ↦ ?_
  show back w a c (a * m) = w a • c m
  exact back_apply_mul w a m c

/-- `a ∣ b m` only when `a ∣ m`: the form of "`a` is prime to `b`" that the operators use. -/
def DvdCancels (a b : M) : Prop := ∀ m : M, a ∣ b * m → a ∣ m

theorem shift_mul_back_of_dvdCancels (w : M →* R) {a b : M} (h : DvdCancels a b) :
    shift R V b * back w a = back w a * shift R V b := by
  refine LinearMap.ext fun c ↦ funext fun m ↦ ?_
  show back w a c (b * m) = back w a (shift R V b c) m
  by_cases ha : a ∣ m
  · obtain ⟨s, rfl⟩ := ha
    rw [mul_left_comm, back_apply_mul, back_apply_mul]
    rfl
  · rw [back_apply_of_not_dvd w ha, back_apply_of_not_dvd w fun h' ↦ ha (h m h')]

/-- The Hecke operator of a prime on coefficient systems,
`c ↦ (m ↦ c (q m) + w q • c (m / q))`. -/
noncomputable def heckePrime (w : M →* R) (q : M) : Module.End R (M → V) :=
  shift R V q + back w q

theorem heckePrime_apply_mul (w : M →* R) (q m : M) (c : M → V) :
    heckePrime w q c (q * m) = c (q * (q * m)) + w q • c m := by
  show c (q * (q * m)) + back w q c (q * m) = _
  rw [back_apply_mul]

omit [IsLeftCancelMul M] in
theorem heckePrime_apply_of_not_dvd (w : M →* R) {q m : M} (h : ¬q ∣ m) (c : M → V) :
    heckePrime w q c m = c (q * m) := by
  show c (q * m) + back w q c m = _
  rw [back_apply_of_not_dvd w h, add_zero]

/-- The Hecke operators of two elements prime to each other commute. -/
theorem commute_heckePrime (w : M →* R) {q q' : M} (h : DvdCancels q q')
    (h' : DvdCancels q' q) :
    Commute (heckePrime (V := V) w q) (heckePrime w q') := by
  have e1 : shift R V q * shift R V q' = shift R V q' * shift R V q := by
    rw [← shift_mul, ← shift_mul, mul_comm]
  have e2 : back (V := V) w q * back w q' = back w q' * back w q := by
    rw [← back_mul, ← back_mul, mul_comm]
  have e3 : shift R V q * back w q' = back w q' * shift R V q :=
    shift_mul_back_of_dvdCancels w h'
  have e4 : shift R V q' * back w q = back w q * shift R V q' :=
    shift_mul_back_of_dvdCancels w h
  show (shift R V q + back w q) * (shift R V q' + back w q') =
    (shift R V q' + back w q') * (shift R V q + back w q)
  simp only [add_mul, mul_add]
  rw [e1, e2, e3, e4]
  abel

/-- The recurrence of the sums `∑ Bⁱ S^(r-i)` when `S B = ω`. No commutation is used. -/
theorem sum_pow_mul_pow_recurrence {A : Type*} [Semiring A] {S B ω : A} (h : S * B = ω) (r : ℕ) :
    (S + B) * ∑ i ∈ range (r + 2), B ^ i * S ^ (r + 1 - i) =
      ∑ i ∈ range (r + 3), B ^ i * S ^ (r + 2 - i) +
        ω * ∑ i ∈ range (r + 1), B ^ i * S ^ (r - i) := by
  have hS : S * ∑ i ∈ range (r + 2), B ^ i * S ^ (r + 1 - i) =
      S ^ (r + 2) + ω * ∑ i ∈ range (r + 1), B ^ i * S ^ (r - i) := by
    rw [sum_range_succ', mul_add, mul_sum, mul_sum, add_comm]
    congr 1
    · rw [pow_zero, one_mul, Nat.sub_zero, ← pow_succ']
    · refine sum_congr rfl fun i _ ↦ ?_
      have e : r + 1 - (i + 1) = r - i := by omega
      rw [e, pow_succ', ← mul_assoc, ← mul_assoc, h, mul_assoc]
  have hB : B * ∑ i ∈ range (r + 2), B ^ i * S ^ (r + 1 - i) =
      ∑ i ∈ range (r + 2), B ^ (i + 1) * S ^ (r + 2 - (i + 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have e : r + 2 - (i + 1) = r + 1 - i := by omega
    rw [e, ← mul_assoc, ← pow_succ']
  rw [add_mul, hS, hB, sum_range_succ' _ (r + 2)]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  abel

/-- Every element has finitely many factorisations into two factors. -/
class FiniteFactorizations (M : Type*) [Mul M] : Prop where
  finite_pairs : ∀ n : M, {p : M × M | p.1 * p.2 = n}.Finite

/-- The pairs `(a, b)` with `a b = n`. -/
noncomputable def factorPairs [FiniteFactorizations M] (n : M) : Finset (M × M) :=
  (FiniteFactorizations.finite_pairs n).toFinset

omit [IsLeftCancelMul M] in
@[simp] theorem mem_factorPairs [FiniteFactorizations M] {n : M} {p : M × M} :
    p ∈ factorPairs n ↔ p.1 * p.2 = n := by
  simp [factorPairs]

/-- The Hecke operator of `n` on coefficient systems: `∑_{a b = n} back w a ∘ shift b`. -/
noncomputable def hecke [FiniteFactorizations M] (w : M →* R) (n : M) : Module.End R (M → V) :=
  ∑ p ∈ factorPairs n, back w p.1 * shift R V p.2

omit [IsLeftCancelMul M] in
/-- `c(m, T_n f) = ∑_{a b = n, a ∣ m} w(a) c(b (m / a), f)`: the term of `(a, b)` is
`back w a (shift b c) m`. -/
theorem hecke_apply [FiniteFactorizations M] (w : M →* R) (n : M) (c : M → V) (m : M) :
    hecke w n c m = ∑ p ∈ factorPairs n, back w p.1 (shift R V p.2 c) m := by
  unfold hecke
  rw [LinearMap.sum_apply, Finset.sum_apply]
  rfl

section TrivialUnits

variable [Subsingleton Mˣ]

/-- The coefficient of index `1` of `T_n f` is the coefficient of index `n` of `f`. -/
theorem hecke_apply_one [FiniteFactorizations M] (w : M →* R) (n : M) (c : M → V) :
    hecke w n c 1 = c n := by
  rw [hecke_apply, Finset.sum_eq_single (1, n)]
  · show back w 1 (shift R V n c) 1 = c n
    rw [back_one]
    show c (n * 1) = c n
    rw [mul_one]
  · intro p hp hne
    refine back_apply_of_not_dvd w (fun hdvd ↦ hne ?_) _
    have h1 : p.1 = 1 := isUnit_iff_eq_one.1 (isUnit_of_dvd_one hdvd)
    have h2 := mem_factorPairs.1 hp
    rw [h1, one_mul] at h2
    exact Prod.ext h1 h2
  · intro h
    exact absurd (mem_factorPairs.2 (one_mul n)) h

/-- At an irreducible element the operator `hecke` is the prime Hecke operator. -/
theorem hecke_irreducible [FiniteFactorizations M] (w : M →* R) {q : M} (hq : Irreducible q) :
    hecke (V := V) w q = heckePrime w q := by
  classical
  have hq1 : q ≠ 1 := fun h ↦ hq.not_isUnit (h ▸ isUnit_one)
  have hpairs : factorPairs q = {(1, q), (q, 1)} := by
    ext p
    rw [mem_factorPairs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases hq.isUnit_or_isUnit h.symm with h1 | h2
      · have e := isUnit_iff_eq_one.1 h1
        rw [e, one_mul] at h
        exact Or.inl (Prod.ext e h)
      · have e := isUnit_iff_eq_one.1 h2
        rw [e, mul_one] at h
        exact Or.inr (Prod.ext h e)
    · rintro (rfl | rfl)
      · exact one_mul q
      · exact mul_one q
  have hne : ((1 : M), q) ≠ (q, 1) := fun h ↦ hq1 (congrArg Prod.fst h).symm
  unfold hecke
  rw [hpairs, Finset.sum_pair hne, back_one, shift_one, one_mul, mul_one]
  rfl

/-- The form of "`q` is prime" used here: not a unit, and it divides a factor of every product it
divides. -/
structure IsPrimeElt (q : M) : Prop where
  not_isUnit : ¬IsUnit q
  dvd_or_dvd : ∀ {a b : M}, q ∣ a * b → q ∣ a ∨ q ∣ b

omit [Subsingleton Mˣ] in
theorem IsPrimeElt.pow_injective {q : M} (hq : IsPrimeElt q) : Function.Injective (q ^ · : ℕ → M) := by
  have key : ∀ i j : ℕ, i ≤ j → q ^ i = q ^ j → i = j := by
    intro i j hij h
    by_contra hne
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hd : d ≠ 0 := fun h0 ↦ hne (by rw [h0, add_zero])
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have h1 : q ^ (e + 1) = 1 := by
      rw [pow_add] at h
      exact (mul_left_cancel ((mul_one _).trans h)).symm
    exact hq.not_isUnit (isUnit_of_dvd_one ⟨q ^ e, by rw [← h1, pow_succ']⟩)
  intro i j h
  rcases le_total i j with hij | hji
  · exact key i j hij h
  · exact (key j i hji h.symm).symm

/-- The factorisations of a power of a prime are the pairs of powers. -/
theorem IsPrimeElt.eq_pow_of_mul_eq_pow {q : M} (hq : IsPrimeElt q) :
    ∀ (r : ℕ) (a b : M), a * b = q ^ r → ∃ i ≤ r, a = q ^ i ∧ b = q ^ (r - i) := by
  intro r
  induction r with
  | zero =>
    intro a b h
    rw [pow_zero] at h
    have ha : a = 1 := isUnit_iff_eq_one.1 (isUnit_of_dvd_one ⟨b, h.symm⟩)
    have hb : b = 1 := by rw [ha, one_mul] at h; exact h
    exact ⟨0, le_rfl, by rw [ha, pow_zero], by rw [hb, pow_zero]⟩
  | succ r ih =>
    intro a b h
    have hdvd : q ∣ a * b := ⟨q ^ r, by rw [h, pow_succ']⟩
    rcases hq.dvd_or_dvd hdvd with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · have h' : a' * b = q ^ r := by
        rw [mul_assoc, pow_succ'] at h
        exact mul_left_cancel h
      obtain ⟨i, hi, rfl, rfl⟩ := ih a' b h'
      exact ⟨i + 1, Nat.succ_le_succ hi, by rw [pow_succ'], by rw [Nat.add_sub_add_right]⟩
    · have h' : a * b' = q ^ r := by
        rw [mul_left_comm, pow_succ'] at h
        exact mul_left_cancel h
      obtain ⟨i, hi, rfl, rfl⟩ := ih a b' h'
      refine ⟨i, Nat.le_succ_of_le hi, rfl, ?_⟩
      rw [← pow_succ', Nat.succ_sub hi]

theorem factorPairs_prime_pow [DecidableEq M] [FiniteFactorizations M] {q : M} (hq : IsPrimeElt q) (r : ℕ) :
    factorPairs (q ^ r) = (range (r + 1)).image fun i ↦ (q ^ i, q ^ (r - i)) := by
  ext p
  rw [mem_factorPairs, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨i, hi, h1, h2⟩ := hq.eq_pow_of_mul_eq_pow r p.1 p.2 h
    exact ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), Prod.ext h1.symm h2.symm⟩
  · rintro ⟨i, hi, rfl⟩
    show q ^ i * q ^ (r - i) = q ^ r
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

/-- `T_{q^r} = ∑_{i ≤ r} (back w q)ⁱ (shift q)^(r-i)` at a prime `q`. -/
theorem hecke_prime_pow [FiniteFactorizations M] (w : M →* R) {q : M} (hq : IsPrimeElt q) (r : ℕ) :
    hecke (V := V) w (q ^ r) = ∑ i ∈ range (r + 1), back w q ^ i * shift R V q ^ (r - i) := by
  classical
  unfold hecke
  rw [factorPairs_prime_pow hq, Finset.sum_image]
  · exact sum_congr rfl fun i _ ↦ by rw [back_pow, shift_pow]
  · intro i _ j _ h
    exact hq.pow_injective (congrArg Prod.fst h)

/-- The recurrence of the Hecke operators of the powers of a prime:
`T_q T_{q^(r+1)} = T_{q^(r+2)} + w(q) T_{q^r}`. -/
theorem heckePrime_mul_hecke_prime_pow [FiniteFactorizations M] (w : M →* R) {q : M}
    (hq : IsPrimeElt q) (r : ℕ) :
    heckePrime (V := V) w q * hecke w (q ^ (r + 1)) =
      hecke w (q ^ (r + 2)) + w q • hecke w (q ^ r) := by
  rw [hecke_prime_pow w hq, hecke_prime_pow w hq, hecke_prime_pow w hq, heckePrime,
    sum_pow_mul_pow_recurrence (shift_mul_back_self w q), smul_mul_assoc, one_mul]

end TrivialUnits

section Coprime

variable [Subsingleton Mˣ]

/-- Two elements that divide each other are equal. -/
theorem eq_of_dvd_of_dvd {a b : M} (h₁ : a ∣ b) (h₂ : b ∣ a) : a = b := by
  obtain ⟨c, rfl⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hcd : c * d = 1 := mul_left_cancel (a := a) (by rw [← mul_assoc, ← hd, mul_one])
  have hc : c = 1 := isUnit_iff_eq_one.1 (isUnit_of_dvd_one ⟨d, hcd.symm⟩)
  rw [hc, mul_one]

variable [DecompositionMonoid M]

omit [IsLeftCancelMul M] [Subsingleton Mˣ] in
theorem dvdCancels_of_isRelPrime {a b : M} (h : IsRelPrime a b) : DvdCancels a b :=
  fun _ hm ↦ h.dvd_of_dvd_mul_left hm

/-- For `m` prime to `n`, the factorisations of `m n` are the products of a factorisation of `m`
and one of `n`, each obtained once. -/
theorem factorPairs_mul_injOn [FiniteFactorizations M] {m n : M} (h : IsRelPrime m n) :
    Set.InjOn (fun x : (M × M) × (M × M) ↦ (x.1.1 * x.2.1, x.1.2 * x.2.2))
      (factorPairs m ×ˢ factorPairs n : Finset ((M × M) × (M × M))) := by
  rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ hy hxy
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_factorPairs] at hx hy
  obtain ⟨hm, hn⟩ := hx
  obtain ⟨hm', hn'⟩ := hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨ha, -⟩ := hxy
  have r1 : IsRelPrime a₁ a₂' :=
    (h.of_dvd_left (Dvd.intro b₁ hm)).of_dvd_right (Dvd.intro b₂' hn')
  have r2 : IsRelPrime a₁' a₂ :=
    (h.of_dvd_left (Dvd.intro b₁' hm')).of_dvd_right (Dvd.intro b₂ hn)
  have e1 : a₁ = a₁' :=
    eq_of_dvd_of_dvd (r1.dvd_of_dvd_mul_right ⟨a₂, ha.symm⟩) (r2.dvd_of_dvd_mul_right ⟨a₂', ha⟩)
  subst e1
  have e2 : a₂ = a₂' := mul_left_cancel ha
  subst e2
  have e3 : b₁ = b₁' := mul_left_cancel (hm.trans hm'.symm)
  have e4 : b₂ = b₂' := mul_left_cancel (hn.trans hn'.symm)
  rw [e3, e4]

omit [Subsingleton Mˣ] in
theorem factorPairs_mul [DecidableEq M] [FiniteFactorizations M] (m n : M) :
    factorPairs (m * n) =
      (factorPairs m ×ˢ factorPairs n).image fun x ↦ (x.1.1 * x.2.1, x.1.2 * x.2.2) := by
  ext p
  rw [mem_factorPairs, Finset.mem_image]
  constructor
  · intro hp
    obtain ⟨a₁, a₂, ⟨b₁, rfl⟩, ⟨b₂, rfl⟩, e⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (Dvd.intro p.2 hp)
    have hb : p.2 = b₁ * b₂ := by
      rw [e] at hp
      exact mul_left_cancel (hp.trans (mul_mul_mul_comm a₁ b₁ a₂ b₂))
    exact ⟨((a₁, b₁), (a₂, b₂)), Finset.mem_product.2 ⟨mem_factorPairs.2 rfl, mem_factorPairs.2 rfl⟩,
      Prod.ext e.symm hb.symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    rw [mem_factorPairs] at h1 h2
    show x.1.1 * x.2.1 * (x.1.2 * x.2.2) = m * n
    rw [mul_mul_mul_comm, h1, h2]

/-- `T_{m n} = T_m T_n` when `m` is prime to `n`. -/
theorem hecke_mul_of_isRelPrime [FiniteFactorizations M] (w : M →* R) {m n : M}
    (h : IsRelPrime m n) : hecke (V := V) w (m * n) = hecke w m * hecke w n := by
  classical
  unfold hecke
  rw [factorPairs_mul, Finset.sum_image (factorPairs_mul_injOn h), Finset.sum_mul_sum,
    Finset.sum_product]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  rw [mem_factorPairs] at hx hy
  have r : IsRelPrime y.1 x.2 :=
    (h.symm.of_dvd_left (Dvd.intro y.2 hy)).of_dvd_right (Dvd.intro_left x.1 hx)
  calc back w (x.1 * y.1) * shift R V (x.2 * y.2)
      = back w x.1 * (back w y.1 * shift R V x.2) * shift R V y.2 := by
        rw [back_mul, shift_mul]
        simp only [mul_assoc]
    _ = back w x.1 * (shift R V x.2 * back w y.1) * shift R V y.2 := by
        rw [shift_mul_back_of_dvdCancels w (dvdCancels_of_isRelPrime r)]
    _ = back w x.1 * shift R V x.2 * (back w y.1 * shift R V y.2) := by
        simp only [mul_assoc]

end Coprime

section Adjoin

variable {R' V' : Type*} [CommRing R'] [AddCommGroup V'] [Module R' V'] [Subsingleton Mˣ]
  [FiniteFactorizations M]

/-- `T_1` is the identity. -/
theorem hecke_one (w : M →* R) : hecke (V := V) w 1 = 1 := by
  classical
  have hpairs : factorPairs (1 : M) = {(1, 1)} := by
    ext p
    rw [mem_factorPairs, Finset.mem_singleton]
    constructor
    · intro h
      have h1 : p.1 = 1 := isUnit_iff_eq_one.1 (isUnit_of_dvd_one ⟨p.2, h.symm⟩)
      have h2 : p.2 = 1 := by rw [h1, one_mul] at h; exact h
      exact Prod.ext h1 h2
    · rintro rfl
      exact one_mul 1
  unfold hecke
  rw [hpairs, Finset.sum_singleton, back_one, shift_one, one_mul]

/-- The Hecke operators of the powers of a prime are polynomials in the Hecke operator of the
prime. -/
theorem hecke_prime_pow_mem_adjoin (w : M →* R') {q : M} (hq : IsPrimeElt q) (r : ℕ) :
    hecke (V := V') w (q ^ r) ∈ Algebra.adjoin R' {heckePrime (V := V') w q} := by
  have hirr : Irreducible q := by
    refine ⟨hq.not_isUnit, fun a b hab ↦ ?_⟩
    obtain ⟨i, hi, ha, hb⟩ := hq.eq_pow_of_mul_eq_pow 1 a b (by rw [pow_one, hab])
    interval_cases i
    · left; rw [ha, pow_zero]; exact isUnit_one
    · right; rw [hb, pow_zero]; exact isUnit_one
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, ih with
    | 0, _ => rw [pow_zero, hecke_one]; exact Subalgebra.one_mem _
    | 1, _ => rw [pow_one, hecke_irreducible w hirr]; exact Algebra.subset_adjoin rfl
    | r + 2, ih =>
      have h := heckePrime_mul_hecke_prime_pow (V := V') w hq r
      have e : hecke (V := V') w (q ^ (r + 2)) =
          heckePrime w q * hecke w (q ^ (r + 1)) - w q • hecke w (q ^ r) := by
        rw [h, add_sub_cancel_right]
      rw [e]
      exact Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) (ih (r + 1) (by omega)))
        (Subalgebra.smul_mem _ (ih r (by omega)) _)

end Adjoin

end New.BrumerStark.HeckeCoeff

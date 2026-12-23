import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Smooth.Basic

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.RingTheory.AdditivePolynomial
section
/-!
# Additive polynomials

`IsAdditivePolynomial p f` says the univariate polynomial has only terms
of p-power degree. Over any commutative ring of prime characteristic p, these are additive;
the converse is proved here for infinite domains (on pointwise evaluation there).
-/

section

namespace OAI.RingTheory

open Polynomial

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {f g : R[X]} {h : S[X]}

/-- Additive polynomials in characteristic p, by p-power exponent support. -/
def IsAdditivePolynomial (p : ℕ) (f : R[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → ∃ n : ℕ, i = p ^ n

theorem IsAdditivePolynomial.zero : IsAdditivePolynomial p (0 : R[X]) := by
  simp [IsAdditivePolynomial]

theorem IsAdditivePolynomial.coeff_eq_zero (hf : IsAdditivePolynomial p f) {i : ℕ}
    (hi : ¬ ∃ n : ℕ, i = p ^ n) : f.coeff i = 0 :=
  not_ne_iff.mp (mt (hf i) hi)

theorem IsAdditivePolynomial.of_support_subset (hf : IsAdditivePolynomial p f)
    (hs : h.support ⊆ f.support) : IsAdditivePolynomial p h :=
  fun _ hi => hf _ (mem_support_iff.mp (hs (mem_support_iff.mpr hi)))

theorem IsAdditivePolynomial.map (hf : IsAdditivePolynomial p f) (φ : R →+* S) :
    IsAdditivePolynomial p (f.map φ) :=
  hf.of_support_subset (support_map_subset ..)

theorem IsAdditivePolynomial.add (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f + g) := by
  intro i hi
  by_contra h
  exact hi (by rw [coeff_add, hf.coeff_eq_zero h, hg.coeff_eq_zero h, add_zero])

theorem IsAdditivePolynomial.neg (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (-f) :=
  hf.of_support_subset (by simp)

theorem IsAdditivePolynomial.sub (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem IsAdditivePolynomial.C_mul (hf : IsAdditivePolynomial p f) (a : R) :
    IsAdditivePolynomial p (C a * f) := by
  intro i hi
  exact hf _ fun h => hi (by rw [coeff_C_mul, h, mul_zero])

theorem IsAdditivePolynomial.sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, IsAdditivePolynomial p (f i)) :
    IsAdditivePolynomial p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsAdditivePolynomial.add) .zero hf

theorem IsAdditivePolynomial.X_pow (p n : ℕ) : IsAdditivePolynomial p ((X : R[X]) ^ p ^ n) := by
  intro i hi
  rw [coeff_X_pow] at hi
  exact ⟨n, by_contra fun h => hi (ite_eq_right h)⟩

theorem IsAdditivePolynomial.X : IsAdditivePolynomial p (X : R[X]) := by
  simpa using IsAdditivePolynomial.X_pow (R := R) p 0

theorem IsAdditivePolynomial.natDegree (hf : IsAdditivePolynomial p f) (hf0 : f ≠ 0) :
    ∃ n : ℕ, f.natDegree = p ^ n :=
  hf _ (leadingCoeff_ne_zero.mpr hf0)

theorem IsAdditivePolynomial.coeff_zero [NeZero p] (hf : IsAdditivePolynomial p f) :
    f.coeff 0 = 0 :=
  hf.coeff_eq_zero (by rintro ⟨_, h⟩; exact pow_ne_zero _ (NeZero.ne p) h.symm)

theorem IsAdditivePolynomial.eval_zero [NeZero p] (hf : IsAdditivePolynomial p f) : f.eval 0 = 0 :=
  (coeff_zero_eq_eval_zero f).symm.trans hf.coeff_zero

/-- Induction on additive polynomials reduced to one Frobenius-power monomial. -/

theorem IsAdditivePolynomial.induction {P : R[X] → Prop} (hf : IsAdditivePolynomial p f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (monomial : ∀ a (n : ℕ), P (C a * Polynomial.X ^ p ^ n)) : P f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ _ add zero fun i hi => ?_
  obtain ⟨_, rfl⟩ := hf i (mem_support_iff.mp hi)
  exact monomial ..

variable [Fact p.Prime]

section
variable [CharP R p]

theorem IsAdditivePolynomial.pow (hf : IsAdditivePolynomial p f) (n : ℕ) :
    IsAdditivePolynomial p (f ^ p ^ n) := by
  refine hf.induction (P := fun f => IsAdditivePolynomial p (f ^ p ^ n)) ?_ ?_ ?_
  · rw [zero_pow (pow_ne_zero _ (NeZero.ne p))]
    exact .zero
  · intro _ _ hi hj
    rw [add_pow_char_pow]
    exact hi.add hj
  · intro a i
    rw [mul_pow, ← pow_mul, ← pow_add, ← map_pow]
    exact (IsAdditivePolynomial.X_pow _ _).C_mul _

theorem IsAdditivePolynomial.comp (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f.comp g) := by
  refine hf.induction (P := fun f => IsAdditivePolynomial p (f.comp g)) ?_ ?_ ?_
  · rw [zero_comp]
    exact .zero
  · intro _ _ hi hj
    rw [add_comp]
    exact hi.add hj
  · intro a i
    rw [mul_comp, C_comp, X_pow_comp]
    exact (hg.pow i).C_mul _

omit [Fact p.Prime] in
theorem IsAdditivePolynomial.derivative (hf : IsAdditivePolynomial p f) :
    derivative f = C (f.coeff 1) := by
  ext i
  rw [coeff_derivative, coeff_C]
  cases i with
  | zero => simp
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    by_cases hi : f.coeff (i + 1 + 1) = 0
    · rw [hi, zero_mul]
    obtain ⟨n, hn⟩ := hf _ hi
    rw [← Nat.cast_add_one, hn, (CharP.cast_eq_zero_iff R p _).mpr ?_, mul_zero]
    exact dvd_pow_self p (by rintro rfl; rw [pow_zero] at hn; omega)

omit [Fact p.Prime] in
theorem IsAdditivePolynomial.coeff_one_comp (hf : IsAdditivePolynomial p f) (g : R[X]) :
    (f.comp g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  have h := congrArg (fun f : R[X] => f.coeff 0) (derivative_comp f g)
  rw [mul_comm]
  simpa only [coeff_derivative, hf.derivative, C_comp, coeff_mul_C, Nat.cast_zero,
    zero_add, mul_one] using h

theorem IsAdditivePolynomial.eval_add (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x + y) = f.eval x + f.eval y := by
  refine hf.induction (P := fun f => f.eval (x + y) = f.eval x + f.eval y) ?_ ?_ ?_
  · simp
  · intro _ _ hi hj
    rw [Polynomial.eval_add, hi, hj, add_add_add_comm, Polynomial.eval_add, Polynomial.eval_add]
  · intro a i
    simp only [eval_mul, eval_C, eval_pow, eval_X, add_pow_char_pow, mul_add]

theorem IsAdditivePolynomial.eval_neg (hf : IsAdditivePolynomial p f) (x : R) :
    f.eval (-x) = -f.eval x :=
  eq_neg_of_add_eq_zero_left (by rw [← hf.eval_add, neg_add_cancel, hf.eval_zero])

theorem IsAdditivePolynomial.eval_sub (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x - y) = f.eval x - f.eval y :=
  eq_sub_of_add_eq (by rw [← hf.eval_add, sub_add_cancel])

theorem IsAdditivePolynomial.eval_sum (hf : IsAdditivePolynomial p f) {ι : Type*} (s : Finset ι) (x : ι → R) :
    f.eval (∑ i ∈ s, x i) = ∑ i ∈ s, f.eval (x i) :=
  map_sum (⟨⟨fun x => f.eval x, hf.eval_zero⟩, hf.eval_add⟩ : R →+ R) x s

end

theorem IsAdditivePolynomial.eval₂_add [CharP S p] (hf : IsAdditivePolynomial p f)
    (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x + y) = f.eval₂ φ x + f.eval₂ φ y := by
  simpa only [eval_map] using (hf.map φ).eval_add x y

theorem IsAdditivePolynomial.aeval_add [Algebra R S] [CharP S p]
    (hf : IsAdditivePolynomial p f) (x y : S) :
    aeval (x + y) f = aeval x f + aeval y f :=
  hf.eval₂_add _ x y

variable [CharP R p] [IsDomain R] [Infinite R]

theorem IsAdditivePolynomial.of_eval_add
    (h : ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x : R) : taylor x f = f + C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply, eval_comp, Polynomial.eval_add, eval_X, eval_C,
      Polynomial.eval_add, eval_C, h]
  -- Positive-order Hasse derivatives are constant.
  have hd (i : ℕ) (hi : i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, ht, eval_C, coeff_add, coeff_C, ite_eq_right hi, add_zero]
  intro n hn
  have hpos : n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega), coeff_C, ite_eq_right (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))

theorem isAdditivePolynomial_iff :
    IsAdditivePolynomial p f ↔ ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y :=
  ⟨IsAdditivePolynomial.eval_add, IsAdditivePolynomial.of_eval_add⟩

theorem IsAdditivePolynomial.aeval_zero {p : ℕ} [NeZero p] {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {f : R[X]} (hf : IsAdditivePolynomial p f) :
    aeval (0 : S) f = 0 := by
  simpa [aeval_def,eval_map] using (hf.map (algebraMap R S)).eval_zero

theorem IsAdditivePolynomial.natDegree_pos {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {f : Polynomial R} (hf : IsAdditivePolynomial p f) (hne : f ≠ 0) :
    0 < f.natDegree := by
  obtain ⟨n,hn⟩ := hf.natDegree hne
  rw [hn]
  exact pow_pos (Fact.out : p.Prime).pos _

end OAI.RingTheory
end
-- <<< OAI.RingTheory.AdditivePolynomial


-- >>> OAI.RingTheory.AdditiveSubstitution.Basic
section
/-!
# Twisted additive substitutions

An additive substitution `(n, c)` acts on one-variable series by raising coefficients to
the power `q = p ^ n` and substituting the separable additive polynomial `c` for `X`.
This describes an additive cover of the line without adjoining `q`-th roots to the field.
After adjoining these roots, the polynomial obtained by extracting the roots of the
coefficients of `c` defines the cover.

We define composition and prove two lemmas about the image of a semilinear projection
on the polynomial ring.
-/

section

noncomputable section

namespace OAI.RingTheory

open Polynomial

/-- A substitution, consisting of a Frobenius exponent `n` and a separable
additive polynomial `c`. -/

structure AdditiveSubstitution (p : ℕ) (K : Type*) [Field K] where
  twist : ℕ
  cover : Polynomial K
  isAdditive : IsAdditivePolynomial p cover
  linear_ne_zero : cover.coeff 1 ≠ 0

namespace AdditiveSubstitution

variable {p : ℕ} {K L : Type*} [Field K] [Field L]

theorem ext {A B : AdditiveSubstitution p K} (h1 : A.twist = B.twist) (h2 : A.cover = B.cover) :
    A = B := by
  cases A; cases B; congr

/-- Trivial substitution. -/
def id (p : ℕ) (K : Type*) [Field K] : AdditiveSubstitution p K where
  twist := 0
  cover := X
  isAdditive := .X
  linear_ne_zero := by simp

@[simp] theorem twist_id : (id p K).twist = 0 := rfl
@[simp] theorem cover_id : (id p K).cover = X := rfl

variable (A B : AdditiveSubstitution p K)

theorem natDegree_cover_pos : 0 < A.cover.natDegree :=
  le_natDegree_of_ne_zero A.linear_ne_zero

/-- Transport of a substitution along a field embedding. -/
def map (φ : K →+* L) : AdditiveSubstitution p L where
  twist := A.twist
  cover := A.cover.map φ
  isAdditive := A.isAdditive.map φ
  linear_ne_zero := by rw [coeff_map]; exact (map_ne_zero φ).mpr A.linear_ne_zero

@[simp] theorem twist_map (φ : K →+* L) : (A.map φ).twist = A.twist := rfl
@[simp] theorem cover_map (φ : K →+* L) : (A.map φ).cover = A.cover.map φ := rfl

variable [Fact p.Prime]

theorem q_ne_zero : p ^ A.twist ≠ 0 :=
  pow_ne_zero _ (NeZero.ne p)

theorem q_pos : 0 < p ^ A.twist :=
  Nat.pos_of_ne_zero A.q_ne_zero

section
variable [CharP K p]

/-- Composition of substitutions. The action on series applies A first, then B. -/
def trans : AdditiveSubstitution p K where
  twist := A.twist + B.twist
  cover := (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover
  isAdditive := (A.isAdditive.map _).comp B.isAdditive
  linear_ne_zero := by
    rw [(A.isAdditive.map _).coeff_one_comp, coeff_map]
    exact mul_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr A.linear_ne_zero) B.linear_ne_zero

@[simp] theorem twist_trans : (A.trans B).twist = A.twist + B.twist := rfl

theorem cover_trans :
    (A.trans B).cover = (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover := rfl

theorem natDegree_cover_trans :
    (A.trans B).cover.natDegree = A.cover.natDegree * B.cover.natDegree := by
  rw [cover_trans, natDegree_comp, natDegree_map_eq_of_injective (RingHom.injective _)]

@[simp] theorem trans_id : A.trans (id p K) = A := by
  apply AdditiveSubstitution.ext
  · simp
  · simp [cover_trans]

@[simp] theorem id_trans : (id p K).trans A = A := by
  apply AdditiveSubstitution.ext
  · simp
  · simp [cover_trans]

theorem trans_assoc (C : AdditiveSubstitution p K) : (A.trans B).trans C = A.trans (B.trans C) := by
  apply AdditiveSubstitution.ext
  · simp [add_assoc]
  · rw [cover_trans, cover_trans, cover_trans, cover_trans, map_comp, comp_assoc, twist_trans, add_comm B.twist, iterateFrobenius_add, Polynomial.map_map]

end

/-! Two algebraic helpers for the polynomial projection arguments. -/

variable {R : Type*} [CommRing R] [CharP R p]

theorem mem_of_eval₂_pow_mem (S : Subring R) (C : K →+* R)
    (hcoeff : ∀ i, C (A.cover.coeff i) ∈ S)
    (hinv : C ((A.cover.coeff 1)⁻¹) ∈ S)
    {x : R} (he : A.cover.eval₂ C x ∈ S)
    (n : ℕ) (hx : x ^ p ^ n ∈ S) : x ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    apply ih
    suffices (C (A.cover.coeff 1) * x) ^ p ^ n ∈ S by
      have h := S.mul_mem (S.pow_mem hinv (p ^ n)) this
      rwa [← mul_pow, ← mul_assoc, ← map_mul, inv_mul_cancel₀ A.linear_ne_zero,
          map_one, one_mul] at h
    have h := S.pow_mem he (p ^ n)
    rw [eval₂_eq_sum, Polynomial.sum_def, sum_pow_char_pow,
      ← Finset.add_sum_erase _ _ (mem_support_iff.mpr A.linear_ne_zero), pow_one] at h
    have sub {a b : R} (hab : a + b ∈ S) (hb : b ∈ S) : a ∈ S := by
      simpa using S.sub_mem hab hb
    apply sub h
    apply S.sum_mem
    intro i hi
    rw [mul_pow]
    apply S.mul_mem (S.pow_mem (hcoeff i) _)
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨j, rfl⟩ := A.isAdditive _ (mem_support_iff.mp hi)
    cases j with
    | zero => exact (hne (pow_zero p)).elim
    | succ j =>
      rw [← pow_mul, ← pow_add, show j + 1 + n = n + 1 + j by omega, pow_add, pow_mul]
      exact S.pow_mem hx _

/-- If π is a semilinear projection along α then π maps B[X] into
T, provided X, Y and π(B) lie in T. -/
theorem exists_project_mem (C : K →+* R) (X Y : R) (α : R →+* R) (π : R →+ R)
    (αX : α X = A.cover.eval₂ C X) (αY : α Y = X ^ p ^ A.twist)
    (projection : ∀ x y, π (α x * y) = x * π y)
    (B : Subring K) (hB : ∀ i, A.cover.coeff i ∈ B) (hlinear : (A.cover.coeff 1)⁻¹ ∈ B)
    (T : Subring R) (hC : ∀ a ∈ B, π (C a) ∈ T) (hX : X ∈ T) (hY : Y ∈ T) :
    ∃ S : Subring R, X ∈ S ∧ (∀ a ∈ B, C a ∈ S) ∧ ∀ z ∈ S, π z ∈ T := by
  let P (z : R) := ∀ a ∈ B, π (C a * z) ∈ T
  let S : Subring R := {
    carrier := {x | ∀ z, P z → P (x * z)}
    zero_mem' := by intro _ _ _ _; simp
    one_mem' := by intro z _; rwa [one_mul]
  , add_mem' := by
      intro x y hx hy z hz a ha
      rw [add_mul, mul_add, map_add]
      exact T.add_mem (hx z hz a ha) (hy z hz a ha)
    neg_mem' := by
      intro x hx z hz a ha
      rw [neg_mul, mul_neg, map_neg]
      exact T.neg_mem (hx z hz a ha)
    mul_mem' := by
      intro x y hx hy z hz
      rw [mul_assoc]
      exact hx _ (hy z hz)
  }
  have con (a) (ha : a ∈ B) : C a ∈ S := by
    intro z hz b hb
    rw [← mul_assoc, ← map_mul]
    exact hz _ (B.mul_mem hb ha)
  have act (x) (hx : x ∈ T) : α x ∈ S := by
    intro z hz a ha
    rw [mul_left_comm, projection]
    exact T.mul_mem hx (hz a ha)
  refine ⟨S, A.mem_of_eval₂_pow_mem S C (fun i => con _ (hB i)) (con _ hlinear)
    (αX ▸ act X hX) A.twist (αY ▸ act Y hY), con, fun z hz => ?_⟩
  have h1 : P 1 := by intro a ha; rw [mul_one]; exact hC a ha
  simpa using hz 1 h1 1 B.one_mem

end AdditiveSubstitution

end OAI.RingTheory
end
-- <<< OAI.RingTheory.AdditiveSubstitution.Basic

-- >>> OAI.RingTheory.CommonField.Domination
section
/-!
# Domination and localization in a field

`DominatedBy R S` expresses that the inclusion `R ≤ S` reflects units.
For local rings this is the usual domination relation. `LocalizationOf A R`
says that every element of `R` has a denominator in `A` that is a unit in `R`.

`PreservesLocalizations A B` requires each local ring obtained by localizing
`B` to be a localization of `A`. This is the stalk property of the inclusions
arising from overlaps of affine charts.
-/

section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A unit in an ambient subalgebra. -/
structure UnitIn (R : Subalgebra k K) (x : K) : Prop where
  mem : x ∈ R
  inv_mem : x⁻¹ ∈ R
  ne_zero : x ≠ 0

/-- `DominatedBy R S`: the inclusion reflects units (for local rings, `S` dominates `R`). -/
structure DominatedBy (R S : Subalgebra k K) : Prop where
  le : R ≤ S
  reflects_units : ∀ x ∈ R, UnitIn S x → UnitIn R x

/-- `R` is a localization of `A` (at some multiplicative set). -/
structure LocalizationOf (A R : Subalgebra k K) : Prop where
  le : A ≤ R
  exists_denominator : ∀ x ∈ R, ∃ d ∈ A, UnitIn R d ∧ d * x ∈ A

/-- `A ≤ B` induces isomorphisms on local rings. Used for affine open overlaps.
This only asserts the stalk condition, not literally an open immersion. -/
structure PreservesLocalizations (A B : Subalgebra k K) : Prop where
  le : A ≤ B
  localization : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf B R → LocalizationOf A R

variable {A B R S T : Subalgebra k K} {x y : K}

namespace UnitIn

lemma one (R : Subalgebra k K) : UnitIn R 1 :=
  ⟨one_mem _, by rw [inv_one]; exact one_mem _, one_ne_zero⟩

lemma mul (hx : UnitIn R x) (hy : UnitIn R y) : UnitIn R (x * y) :=
  ⟨mul_mem hx.mem hy.mem, by rw [mul_inv_rev]; exact mul_mem hy.inv_mem hx.inv_mem,
    mul_ne_zero hx.ne_zero hy.ne_zero⟩

lemma inv (hx : UnitIn R x) : UnitIn R x⁻¹ :=
  ⟨hx.inv_mem, by rw [inv_inv]; exact hx.mem, inv_ne_zero hx.ne_zero⟩

lemma div (hx : UnitIn R x) (hy : UnitIn R y) : UnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma pow (hx : UnitIn R x) (n : ℕ) : UnitIn R (x ^ n) :=
  ⟨pow_mem hx.mem _, by rw [← inv_pow]; exact pow_mem hx.inv_mem _, pow_ne_zero _ hx.ne_zero⟩

lemma mono (hx : UnitIn R x) (h : R ≤ S) : UnitIn S x :=
  ⟨h hx.mem, h hx.inv_mem, hx.ne_zero⟩

lemma mul_mem_iff (hx : UnitIn R x) : x * y ∈ R ↔ y ∈ R :=
  ⟨fun h ↦ by rw [← inv_mul_cancel_left₀ hx.ne_zero y]; exact mul_mem hx.inv_mem h, mul_mem hx.mem⟩

lemma isUnit (hx : UnitIn R x) : IsUnit (⟨x, hx.mem⟩ : R) :=
  isUnit_iff_exists_inv.mpr ⟨⟨_, hx.inv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx.ne_zero)⟩

lemma coe_iff {x : R} : UnitIn R (x : K) ↔ IsUnit x := by
  refine ⟨fun h ↦ h.isUnit, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  refine ⟨x.prop, ?_, fun hx ↦ h.ne_zero (Subtype.ext hx)⟩
  rw [inv_eq_of_mul_eq_one_right (show (x : K) * y = 1 from congrArg Subtype.val hy)]
  exact y.prop

end UnitIn

namespace DominatedBy

lemma refl (R : Subalgebra k K) : DominatedBy R R :=
  ⟨le_rfl, fun _ _ ↦ id⟩

lemma trans (h : DominatedBy R S) (g : DominatedBy S T) : DominatedBy R T :=
  ⟨h.le.trans g.le, fun x hx hu ↦ h.reflects_units x hx (g.reflects_units x (h.le hx) hu)⟩

lemma isLocalHom (h : DominatedBy R S) : IsLocalHom (Subalgebra.inclusion h.le) := by
  constructor
  intro x hx
  exact UnitIn.coe_iff.mp (h.reflects_units x x.prop (UnitIn.coe_iff.mpr hx))

lemma of_isLocalHom (h : R ≤ S) (h' : IsLocalHom (Subalgebra.inclusion h)) :
    DominatedBy R S := by
  refine ⟨h, fun x hx hu ↦ UnitIn.coe_iff.mpr
    (IsUnit.of_map (Subalgebra.inclusion h) (⟨x, hx⟩ : R) ?_)⟩
  exact UnitIn.coe_iff.mp hu

end DominatedBy

lemma local_of_algHom {P Q : Type*} [CommRing P] [CommRing Q]
    [Algebra k P] [Algebra k Q] [Nontrivial P] [IsLocalRing Q]
    (f : P →ₐ[k] Q) (hf : IsLocalHom f) :
    IsLocalRing P := by
  constructor
  intro a b hab
  rw [← isUnit_map_iff f, ← isUnit_map_iff f b]
  exact IsLocalRing.isUnit_or_isUnit_of_add_one (by rw [← map_add, hab, map_one])

lemma DominatedBy.isLocalRing (h : DominatedBy R S) [IsLocalRing S] : IsLocalRing R :=
  local_of_algHom _ h.isLocalHom

namespace LocalizationOf

lemma refl (A : Subalgebra k K) : LocalizationOf A A :=
  ⟨le_rfl, fun _ hx ↦ ⟨1, one_mem _, UnitIn.one _, mul_mem (one_mem _) hx⟩⟩

lemma trans (h : LocalizationOf A B) (g : LocalizationOf B R) : LocalizationOf A R := by
  refine ⟨h.le.trans g.le, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hdu, hdx⟩ := g.exists_denominator x hx
  obtain ⟨a, ha, hau, had⟩ := h.exists_denominator _ hd
  obtain ⟨b, hb, hbu, hbdx⟩ := h.exists_denominator _ hdx
  refine ⟨b * (a * d), mul_mem hb had, (hbu.mono g.le).mul ((hau.mono g.le).mul hdu), ?_⟩
  rw [mul_left_comm b a d, mul_assoc, mul_assoc]
  exact mul_mem ha hbdx

lemma mono_left (h : LocalizationOf A R) (hAB : A ≤ B) (hBR : B ≤ R) : LocalizationOf B R := by
  refine ⟨hBR, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact ⟨d, hAB hd, hdu, hAB hdx⟩

lemma le_of_units (h : LocalizationOf A R) (hAS : A ≤ S)
    (hunit : ∀ d ∈ A, UnitIn R d → UnitIn S d) : R ≤ S := by
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact (hunit d hd hdu).mul_mem_iff.mp (hAS hdx)

lemma minimal (h : LocalizationOf A R) (hAS : A ≤ S) (hSR : DominatedBy S R) : R ≤ S :=
  h.le_of_units hAS (fun x hx ↦ hSR.reflects_units x (hAS hx))

lemma preservesLocalizations (h : LocalizationOf A B) : PreservesLocalizations A B :=
  ⟨h.le, fun _ _ g ↦ h.trans g⟩

end LocalizationOf

lemma PreservesLocalizations.refl (A : Subalgebra k K) : PreservesLocalizations A A :=
  (LocalizationOf.refl A).preservesLocalizations

lemma PreservesLocalizations.trans (h : PreservesLocalizations A B)
    (g : PreservesLocalizations B R) : PreservesLocalizations A R :=
  ⟨h.le.trans g.le, fun S _ hS ↦ h.localization S (g.localization S hS)⟩

section Extension

variable {L : Type*} [Field L] [Algebra k L]
variable {C D : Subalgebra k L}

/-- Unit test upon contraction from a larger field. -/
lemma unitIn_comap (f : K →ₐ[k] L) : UnitIn (C.comap f) x ↔ UnitIn C (f x) := by
  constructor
  · rintro ⟨h, hi, h0⟩
    exact ⟨h, (map_inv₀ f x) ▸ hi, (map_ne_zero f).mpr h0⟩
  · rintro ⟨h, hi, h0⟩
    exact ⟨h, show f x⁻¹ ∈ C from (map_inv₀ f x).symm ▸ hi,
      fun hx ↦ h0 (by rw [hx, map_zero])⟩

lemma DominatedBy.comap (h : DominatedBy C D) (f : K →ₐ[k] L) :
    DominatedBy (C.comap f) (D.comap f) :=
  ⟨fun _ hx ↦ h.le hx, fun x hx hu ↦
    (unitIn_comap f).mpr (h.reflects_units (f x) hx ((unitIn_comap f).mp hu))⟩

/-- Inclusion from the preimage subalgebra to the original one. -/
def comapHom (f : K →ₐ[k] L) (C : Subalgebra k L) : C.comap f →ₐ[k] C :=
  (f.comp (C.comap f).val).codRestrict _ (fun x ↦ x.prop)

lemma coe_comapHom (f : K →ₐ[k] L) (x : C.comap f) :
    (comapHom f C x : L) = f x := rfl

lemma comapHom_isLocalHom (f : K →ₐ[k] L) (C : Subalgebra k L) :
    IsLocalHom (comapHom f C) :=
  ⟨fun _ hx ↦ UnitIn.coe_iff.mp ((unitIn_comap f).mpr (UnitIn.coe_iff.mpr hx))⟩

lemma isLocalRing_comap (f : K →ₐ[k] L) (C : Subalgebra k L) [IsLocalRing C] :
    IsLocalRing (C.comap f) :=
  local_of_algHom _ (comapHom_isLocalHom f C)

lemma UnitIn.map (hx : UnitIn A x) (f : K →ₐ[k] L) (h : A ≤ C.comap f) :
    UnitIn C (f x) :=
  (unitIn_comap f).mp (hx.mono h)

end Extension

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.Domination


-- >>> OAI.AlgebraicGeometry.Resolution.Atlas.FunctionField
section
open AlgebraicGeometry
/-!
# Constructing a ring atlas

Coordinate rings and stalks realized in the function field.
The atlas format asks for a condition relating affine opens to the supremum of
their coordinate rings. To see this, use uniqueness of centers of local rings on a
separated scheme. Any local ring T in the function field containing an affine
coordinate ring has a center in that affine open and dominates the local ring
there. If T contains two such coordinate rings, the center lies in the overlap, so its local ring
also contains their supremum. If T is a localization of that supremum, T coincides
with that local ring and so is a localization of both coordinate rings, as desired.
-/

open OAI.RingTheory.CommonField

universe u


namespace OAI.AlgebraicGeometry.Resolution.Atlas

section

/-- Realize affine section rings and stalks inside a common field. The embeddings
intertwine the germ maps with subalgebra inclusions. Each local ring obtained by
localizing an affine coordinate ring occurs as the image of a stalk. -/
structure Realization (X : Scheme.{u}) (k K ι : Type u) [Field k] [Field K] [Algebra k K] where
  chart : ι → X.affineOpens
  nonempty : ∀ i, Nonempty (chart i).1
  cover : ∀ x : X, ∃ i, x ∈ (chart i).1
  coordRing : ι → Subalgebra k K
  finiteType : ∀ i, Algebra.FiniteType k (coordRing i)
  fractionRing : ∀ i, IsFractionRing (coordRing i) K
  overlap : ∀ i j, PreservesLocalizations (coordRing i) (coordRing i ⊔ coordRing j)
  coordEquiv : ∀ i, Γ(X, (chart i).1) ≃+* coordRing i
  localRing : X → Subalgebra k K
  stalkEquiv : ∀ x : X, X.presheaf.stalk x ≃+* localRing x
  map_germ : ∀ {x : X} {i} (h : x ∈ (chart i).1) (f : Γ(X, (chart i).1)),
    (stalkEquiv x (X.presheaf.germ _ _ h f) : K) = coordEquiv i f
  localization : ∀ {x : X} {i}, x ∈ (chart i).1 → LocalizationOf (coordRing i) (localRing x)
  exists_point : ∀ {i} {T : Subalgebra k K} [IsLocalRing T], LocalizationOf (coordRing i) T →
    ∃ x : X, x ∈ (chart i).1 ∧ localRing x = T
  mem_of_le : ∀ {x : X} {i}, coordRing i ≤ localRing x → x ∈ (chart i).1

variable {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
  (D : Realization X k K ι)

instance Realization.instIsLocalRing (x : X) : IsLocalRing (D.localRing x) :=
  IsLocalRing.of_surjective' (D.stalkEquiv x).toRingHom (D.stalkEquiv x).surjective

lemma Realization.iSup_eq_top : ⨆ i, (D.chart i).1 = ⊤ := by
  apply top_unique
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr (D.cover x)

lemma Realization.map_germ_eq_inclusion {x : X} {i} (h : x ∈ (D.chart i).1) (f : Γ(X, (D.chart i).1)) :
    D.stalkEquiv x (X.presheaf.germ _ _ h f) = Subalgebra.inclusion (D.localization h).le (D.coordEquiv i f) :=
  Subtype.ext (D.map_germ h f)

end

open CategoryTheory TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k]

namespace InFunctionField

variable (π : X ⟶ Spec (.of k))

noncomputable def const (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso _).inv ≫ π.appLE ⊤ U (by exact le_top)).hom

omit [IsIntegral X] in
lemma const_finiteType [LocallyOfFiniteType π] (U : X.Opens) (hU : IsAffineOpen U) :
    (const π U).FiniteType :=
  (π.finiteType_appLE (isAffineOpen_top _) hU (by exact le_top)).comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2)

omit [IsIntegral X] in
lemma const_eq (U : X.Opens) (b : k) :
    const π U b = X.presheaf.map (homOfLE le_top).op (const π ⊤ b) := by
  have H := π.appLE_map (U := ⊤) (V := ⊤) (by exact le_top) (V' := U) (homOfLE le_top).op
  exact ConcreteCategory.congr_hom H.symm ((Scheme.ΓSpecIso _).inv b)

local instance : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩

variable [Algebra k X.functionField]

/-- The scalar map to the function field sends `b` to the generic germ
of the constant section obtained from the structural morphism. -/
class CompatibleScalars (π : X ⟶ Spec (.of k)) : Prop where
  germ_const_top (b : k) :
    X.germToFunctionField ⊤ (const π ⊤ b) = algebraMap k X.functionField b

variable [CompatibleScalars π]

lemma germ_const (U : X.Opens) [Nonempty U] (b : k) :
    X.germToFunctionField U (const π U b) = algebraMap k X.functionField b := by
  rw [const_eq, ← CompatibleScalars.germ_const_top (π := π)]
  exact X.presheaf.germ_res_apply _ _ _ _

/-- Coordinate rings as subrings of the function field. -/
noncomputable def coordRing (U : X.Opens) [Nonempty U] : Subalgebra k X.functionField where
  __ := (X.germToFunctionField U).hom.range
  algebraMap_mem' b := ⟨_, germ_const π U b⟩

noncomputable def rangeEquiv {S T : Type u} [CommRing S] [CommRing T]
    (f : S →+* T) (hf : Function.Injective f) : S ≃+* f.range :=
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

noncomputable def coordEquiv (U : X.Opens) [Nonempty U] : Γ(X, U) ≃+* coordRing π U :=
  rangeEquiv _ (X.germToFunctionField_injective U)

lemma coordRing_finiteType [LocallyOfFiniteType π] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    Algebra.FiniteType k (coordRing π U) := by
  have c : algebraMap k (coordRing π U) = (coordEquiv π U).toRingHom.comp (const π U) :=
    RingHom.ext fun b ↦ Subtype.ext (germ_const π U b).symm
  rw [← RingHom.finiteType_algebraMap, c]
  exact .comp (.of_surjective _ (coordEquiv π U).surjective) (const_finiteType π U hU)

lemma fractionRing {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    IsFractionRing (coordRing π U) X.functionField := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  refine IsFractionRing.of_ringEquiv_left (coordEquiv π U).symm (fun x ↦ ?_)
  obtain ⟨f, rfl⟩ := (coordEquiv π U).surjective x
  rw [RingEquiv.symm_apply_apply]
  rfl

/-- Stalks as subrings of the function field. -/
noncomputable def localRing (x : X) : Subalgebra k X.functionField where
  __ := (algebraMap (X.presheaf.stalk x) X.functionField).range
  algebraMap_mem' b := ⟨_, (X.algebraMap_germ_eq_germToFunctionField (x := x)
    (U := ⊤) trivial _).trans (germ_const π ⊤ b)⟩

noncomputable def stalkEquiv (x : X) : X.presheaf.stalk x ≃+* localRing π x :=
  rangeEquiv _ (IsFractionRing.injective _ _)

local instance (x : X) : IsLocalRing (localRing π x) :=
  IsLocalRing.of_surjective' (stalkEquiv π x).toRingHom (stalkEquiv π x).surjective

lemma map_germ {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) (f : Γ(X, U)) :
    (stalkEquiv π x (X.presheaf.germ _ _ hx f) : X.functionField) = coordEquiv π U f :=
  X.algebraMap_germ_eq_germToFunctionField hx f

lemma coordRing_le_localRing {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) : coordRing π U ≤ localRing π x := by
  rintro _ ⟨f, rfl⟩
  exact ⟨_, map_germ π hx f⟩

lemma localization {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    LocalizationOf (coordRing π U) (localRing π x) := by
  refine ⟨coordRing_le_localRing π hx, ?_⟩
  rintro _ ⟨z, rfl⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨f, d⟩, hz⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl z
  refine ⟨coordEquiv π U d, (coordEquiv π U d).property, ?_, ?_⟩
  · rw [← map_germ π hx, UnitIn.coe_iff]
    exact (IsLocalization.map_units _ d).map _
  change (coordEquiv π U d : X.functionField) * (stalkEquiv π x z : X.functionField) ∈ _
  change z * X.presheaf.germ U x hx d = X.presheaf.germ U x hx f at hz
  rw [← map_germ π hx, mul_comm, ← Subalgebra.coe_mul, ← map_mul, hz, map_germ]
  exact (coordEquiv π U f).property

open IsLocalRing

noncomputable def inc (T : Subalgebra k X.functionField) :
    CommRingCat.of T ⟶ X.functionField :=
  CommRingCat.ofHom T.val.toRingHom

/-- The local ring T has center x on X, expressed via scheme morphisms. -/
def Center (T : Subalgebra k X.functionField) [IsLocalRing T] (x : X) : Prop :=
  ∃ f : Spec (.of T) ⟶ X,
    Spec.map (inc T) ≫ f = X.fromSpecStalk (genericPoint X) ∧ f (closedPoint T) = x

omit [CompatibleScalars π] in
lemma Center.unique [X.IsSeparated] {T : Subalgebra k X.functionField} [IsLocalRing T]
    {x y : X} (hx : Center T x) (hy : Center T y) : x = y := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  have : IsDominant (Spec.map (inc T)) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (inc T).hom).mpr ?_⟩
    intro x hx
    have : x = 0 := Subtype.ext hx
    exact this.symm ▸ Ideal.zero_mem _
  rw [ext_of_isDominant _ (hf.trans hg.symm)]

lemma center_localRing (x : X) : Center (localRing π x) x := by
  let g : X.presheaf.stalk x ⟶ CommRingCat.of (localRing π x) :=
    CommRingCat.ofHom (stalkEquiv π x).toRingHom
  have : IsLocalHom g.hom := ⟨fun _ hu ↦ (isUnit_map_iff (stalkEquiv π x) _).mp hu⟩
  refine ⟨Spec.map g ≫ X.fromSpecStalk x, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec X).specializes trivial)
  · erw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

lemma exists_center {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {T : Subalgebra k X.functionField} [IsLocalRing T] (h : coordRing π U ≤ T) :
    ∃ x : X, x ∈ U ∧ Center T x := by
  let g : Γ(X, U) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom ((Subalgebra.inclusion h).toRingHom.comp (coordEquiv π U).toRingHom)
  let f := Spec.map g ≫ hU.fromSpec
  refine ⟨f (closedPoint T), ?_, f, ?_, rfl⟩
  · exact hU.range_fromSpec.le (Set.mem_range_self _)
  · dsimp only [f]
    rw [← Spec.map_comp_assoc]
    exact hU.fromSpecStalk_eq_fromSpecStalk
      (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›))

lemma Center.dominatedBy {T : Subalgebra k X.functionField} [IsLocalRing T]
    {x : X} (hx : Center T x) : DominatedBy (localRing π x) T := by
  obtain ⟨f, hf, rfl⟩ := hx
  have hs : genericPoint X ⤳ f (closedPoint T) := (genericPoint_spec X).specializes trivial
  have hh : Scheme.stalkClosedPointTo f ≫ inc T = X.presheaf.stalkSpecializes hs := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk _)).mp
    rw [Spec.map_comp_assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hf]
  have a (z : X.presheaf.stalk (f (closedPoint T))) :
      (Scheme.stalkClosedPointTo f z : X.functionField) = stalkEquiv π _ z :=
    ConcreteCategory.congr_hom hh z
  constructor
  · rintro _ ⟨z, rfl⟩
    change (stalkEquiv π _ z : X.functionField) ∈ T
    exact (a z) ▸ (Scheme.stalkClosedPointTo f z).property
  · rintro _ ⟨z, rfl⟩ u
    apply (UnitIn.coe_iff (x := stalkEquiv π _ z)).mpr
    apply IsUnit.map
    apply (isUnit_map_iff (Scheme.stalkClosedPointTo f).hom z).mp
    apply UnitIn.coe_iff.mp
    rwa [a]

lemma exists_point {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {T : Subalgebra k X.functionField} [IsLocalRing T] (h : LocalizationOf (coordRing π U) T) :
    ∃ x : X, x ∈ U ∧ localRing π x = T := by
  obtain ⟨x, hx, c⟩ := exists_center π hU h.le
  exact ⟨x, hx, (c.dominatedBy π).le.antisymm (h.minimal (coordRing_le_localRing π hx) (c.dominatedBy π))⟩

variable [X.IsSeparated]

lemma mem_of_le {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {x : X} (h : coordRing π U ≤ localRing π x) : x ∈ U := by
  obtain ⟨y, hy, c⟩ := exists_center π hU h
  exact c.unique (center_localRing π x) ▸ hy

lemma overlap {U V : X.Opens} [Nonempty U] [Nonempty V]
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    PreservesLocalizations (coordRing π U) (coordRing π U ⊔ coordRing π V) := by
  refine ⟨le_sup_left, ?_⟩
  intro T _ h
  obtain ⟨x, hx, c⟩ := exists_center π hU (sup_le_iff.mp h.le).1
  obtain ⟨y, hy, d⟩ := exists_center π hV (sup_le_iff.mp h.le).2
  obtain rfl := c.unique d
  rw [← (c.dominatedBy π).le.antisymm
    (h.minimal (sup_le (coordRing_le_localRing π hx) (coordRing_le_localRing π hy)) (c.dominatedBy π))]
  exact localization π hU hx

lemma of_cover [LocallyOfFiniteType π] {ι : Type u} (U : ι → X.affineOpens)
    (hne : ∀ i, Nonempty (U i).1) (cover : ∀ x : X, ∃ i, x ∈ (U i).1) :
    Nonempty (Realization X k X.functionField ι) :=
  ⟨{ chart := U
     nonempty := hne
     cover := cover
     coordRing := fun i ↦ coordRing π (U i).1
     finiteType := fun i ↦ coordRing_finiteType π (U i).2
     fractionRing := fun i ↦ fractionRing π (U i).2
     overlap := fun i j ↦ overlap π (U i).2 (U j).2
     coordEquiv := fun i ↦ coordEquiv π (U i).1
     localRing := localRing π
     stalkEquiv := stalkEquiv π
     map_germ := map_germ π
     localization := fun {_ i} ↦ localization π (U i).2
     exists_point := fun {i} ↦ exists_point π (U i).2
     mem_of_le := fun {_ i} ↦ mem_of_le π (U i).2 }⟩

end InFunctionField

open InFunctionField in
/-- A separated finite-type integral scheme admits a finite nonempty affine
cover whose rings and stalks embed compatibly in the function field. -/
theorem Realization.exists_of_separated (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π]
    [IsSeparated π] :
    ∃ (K ι : Type u) (_ : Field K) (_ : Algebra k K) (_ : Finite ι) (_ : Nonempty ι),
      Nonempty (Realization X k K ι) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : X.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from π]
    infer_instance
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((X.germToFunctionField ⊤).hom.comp (const π ⊤)).toAlgebra
  have : CompatibleScalars π := ⟨fun _ ↦ rfl⟩
  have haff (x : X) : ∃ U : X.affineOpens, x ∈ U.1 :=
    Opens.mem_iSup.mp (by rw [iSup_affineOpens_eq_top]; trivial)
  choose U hU using haff
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (U x).1)
    (fun x ↦ (U x).1.isOpen.mem_nhds (hU x))
  have hc (x : X) : ∃ i : t, x ∈ (U i).1 := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht.ge (show x ∈ ⊤ from trivial))
    exact ⟨⟨y, hy⟩, hxy⟩
  exact ⟨_, t, _, _, inferInstance, ⟨(hc (genericPoint X)).choose⟩,
    of_cover π _ (fun i ↦ ⟨⟨_, hU i⟩⟩) hc⟩

end OAI.AlgebraicGeometry.Resolution.Atlas
end
-- <<< OAI.AlgebraicGeometry.Resolution.Atlas.FunctionField

-- >>> OAI.RingTheory.CommonField.Localization
section
/-!
# Localizations inside a field

`LocalizationOf.isLocalization` identifies the denominator condition with
localization at the elements of the smaller ring that become units in the larger.
The subalgebra `primeLocalization A p` realizes the localization of `A` at a
prime ideal `p` in the ambient field. A local overring dominates the localization
at its `centerPrime`, with equality if the overring is itself a localization.
-/

section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {A B R S : Subalgebra k K} {x : K}

/-- Algebra structure from a subalgebra inclusion. Not globally installed. -/
abbrev inclusionAlgebra (h : A ≤ R) : Algebra A R :=
  (Subalgebra.inclusion h).toRingHom.toAlgebra

lemma inclusionAlgebra_tower (h : A ≤ R) :
    letI := inclusionAlgebra h
    IsScalarTower k A R :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

lemma inclusionAlgebra_tower_right (h : A ≤ R) :
    letI := inclusionAlgebra h
    IsScalarTower A R K :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

/-- The elements of the smaller algebra which are units in the larger one. -/
def localizationUnits (h : A ≤ R) : Submonoid A :=
  (IsUnit.submonoid R).comap (Subalgebra.inclusion h)

lemma mem_localizationUnits {x : A} (h : A ≤ R) :
    x ∈ localizationUnits h ↔ UnitIn R (x : K) :=
  (UnitIn.coe_iff (x := Subalgebra.inclusion h x)).symm

lemma isLocalization_inclusion (h : A ≤ R) (M : Submonoid A)
    (hunit : ∀ d ∈ M, UnitIn R (d : K))
    (hden : ∀ x ∈ R, ∃ d ∈ M, (d : K) * x ∈ A) :
    letI := inclusionAlgebra h
    IsLocalization M R := by
  let := inclusionAlgebra h
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro d
    exact UnitIn.coe_iff.mp (hunit _ d.prop)
  · intro x
    obtain ⟨d, hd, hdx⟩ := hden x x.prop
    exact ⟨(⟨_, hdx⟩, ⟨d, hd⟩), Subtype.ext (mul_comm (x : K) d)⟩
  · intro x y hxy
    have e : x = y := Subtype.ext (congrArg (fun z : R ↦ (z : K)) hxy)
    exact ⟨1, by rw [e]⟩

lemma LocalizationOf.isLocalization (h : LocalizationOf A R) :
    letI := inclusionAlgebra h.le
    IsLocalization (localizationUnits h.le) R := by
  refine isLocalization_inclusion h.le _ (fun d hd ↦ (mem_localizationUnits _).mp hd) ?_
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact ⟨⟨d, hd⟩, (mem_localizationUnits _).mpr hdu, hdx⟩

lemma LocalizationOf.essFiniteType [Algebra.EssFiniteType k A] (h : LocalizationOf A R) :
    Algebra.EssFiniteType k R := by
  let := inclusionAlgebra h.le
  have := inclusionAlgebra_tower h.le
  have := h.isLocalization
  have := Algebra.EssFiniteType.of_isLocalization R (localizationUnits h.le)
  exact Algebra.EssFiniteType.comp k A R

lemma LocalizationOf.of_isLocalization (h : A ≤ R) (M : Submonoid A)
    (hM : letI := inclusionAlgebra h; IsLocalization M R) : LocalizationOf A R := by
  let := inclusionAlgebra h
  refine ⟨h, fun x hx ↦ ?_⟩
  obtain ⟨⟨a, d⟩, e⟩ := IsLocalization.surj M (⟨x, hx⟩ : R)
  have e' : x * (d.val : K) = a := congrArg (fun z : R ↦ (z : K)) e
  exact ⟨d.val, d.val.prop, UnitIn.coe_iff.mpr (IsLocalization.map_units R d),
    by rw [mul_comm, e']; exact a.prop⟩

/-- Denominator subalgebra. If `M` contains zero this will be the entire field;
the localization statements require `0 ∉ M`. -/
def localizedSubalgebra (A : Subalgebra k K) (M : Submonoid A) : Subalgebra k K := {
  carrier := {x | ∃ d ∈ M, (d : K) * x ∈ A}
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    change (a : K) * b * (x * y) ∈ A
    rw [mul_mul_mul_comm]
    exact mul_mem hx hy
, add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    change (a : K) * b * (x + y) ∈ A
    rw [mul_add, mul_assoc, mul_assoc, mul_left_comm (a : K) b x]
    exact add_mem (mul_mem b.prop hx) (mul_mem a.prop hy)
  algebraMap_mem' c :=
    ⟨1, M.one_mem, mul_mem (one_mem _) (A.algebraMap_mem c)⟩
}

lemma mem_localizedSubalgebra (M : Submonoid A) :
    x ∈ localizedSubalgebra A M ↔ ∃ d ∈ M, (d : K) * x ∈ A := Iff.rfl

lemma le_localizedSubalgebra (M : Submonoid A) : A ≤ localizedSubalgebra A M :=
  fun _ hx ↦ ⟨1, M.one_mem, mul_mem (one_mem _) hx⟩

lemma isLocalization_localizedSubalgebra (M : Submonoid A) (hM : 0 ∉ M) :
    letI := inclusionAlgebra (le_localizedSubalgebra M)
    IsLocalization M (localizedSubalgebra A M) := by
  refine isLocalization_inclusion _ _ (fun d hd ↦ ?_) (fun _ hx ↦ hx)
  have hd0 : (d : K) ≠ 0 := fun e ↦ hM ((show d = 0 from Subtype.ext e) ▸ hd)
  exact ⟨le_localizedSubalgebra M d.prop, ⟨d, hd, by rw [mul_inv_cancel₀ hd0]; exact one_mem _⟩, hd0⟩

lemma localizationOf_localizedSubalgebra (M : Submonoid A) (hM : 0 ∉ M) :
    LocalizationOf A (localizedSubalgebra A M) :=
  LocalizationOf.of_isLocalization _ _ (isLocalization_localizedSubalgebra M hM)

section Prime

/-- The localization at a prime in the ambient field. -/
def primeLocalization (A : Subalgebra k K) (p : Ideal A) [p.IsPrime] : Subalgebra k K :=
  localizedSubalgebra A p.primeCompl

variable (p : Ideal A) [p.IsPrime]

lemma mem_primeLocalization :
    x ∈ primeLocalization A p ↔ ∃ d : A, d ∉ p ∧ (d : K) * x ∈ A := Iff.rfl

lemma le_primeLocalization : A ≤ primeLocalization A p :=
  le_localizedSubalgebra p.primeCompl

lemma isLocalization_primeLocalization :
    letI := inclusionAlgebra (le_primeLocalization p)
    IsLocalization.AtPrime (primeLocalization A p) p :=
  isLocalization_localizedSubalgebra p.primeCompl (fun h ↦ h p.zero_mem)

lemma localizationOf_primeLocalization : LocalizationOf A (primeLocalization A p) :=
  LocalizationOf.of_isLocalization _ _ (isLocalization_primeLocalization p)

instance : IsLocalRing (primeLocalization A p) :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  IsLocalization.AtPrime.isLocalRing _ p

lemma unitIn_primeLocalization (x : A) :
    UnitIn (primeLocalization A p) (x : K) ↔ x ∉ p := by
  let := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  exact UnitIn.coe_iff.trans (IsLocalization.AtPrime.isUnit_to_map_iff (primeLocalization A p) p x)

/-- Comparison with the usual localization type. -/
noncomputable def primeLocalizationEquiv :
    Localization.AtPrime p ≃ₐ[k] primeLocalization A p :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := inclusionAlgebra_tower (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  (IsLocalization.algEquiv p.primeCompl _ _).restrictScalars k

lemma primeLocalizationEquiv_algebraMap (x : A) :
    primeLocalizationEquiv p (algebraMap A _ x) = Subalgebra.inclusion (le_primeLocalization p) x :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (primeLocalization A p)).commutes x

end Prime

section Center

variable [IsLocalRing R]

/-- Center of a local overring in the smaller algebra. -/
def centerPrime (h : A ≤ R) : Ideal A :=
  Ideal.comap (Subalgebra.inclusion h) (IsLocalRing.maximalIdeal R)

instance (h : A ≤ R) : (centerPrime h).IsPrime :=
  Ideal.IsPrime.comap _

lemma notMem_centerPrime (h : A ≤ R) (x : A) :
    x ∉ centerPrime h ↔ UnitIn R (x : K) :=
  not_not.trans (UnitIn.coe_iff (x := Subalgebra.inclusion h x)).symm

lemma primeLocalization_center_le (h : A ≤ R) :
    primeLocalization A (centerPrime h) ≤ R :=
  (localizationOf_primeLocalization _).le_of_units h (fun x hx hu ↦
    (notMem_centerPrime h ⟨x, hx⟩).mp ((unitIn_primeLocalization _ _).mp hu))

end Center

lemma LocalizationOf.dominatedBy (h : LocalizationOf A R) (hRS : R ≤ S)
    (hunit : ∀ x ∈ A, UnitIn S x → UnitIn R x) :
    DominatedBy R S := by
  refine ⟨hRS, fun x hx hu ↦ ?_⟩
  obtain ⟨d, -, hdu, hdx⟩ := h.exists_denominator x hx
  have hdxu := hunit _ hdx ((hdu.mono hRS).mul hu)
  simpa only [inv_mul_cancel_left₀ hdu.ne_zero] using hdu.inv.mul hdxu

section Center

variable [IsLocalRing R]

lemma primeLocalization_center_dominatedBy (h : A ≤ R) :
    DominatedBy (primeLocalization A (centerPrime h)) R :=
  (localizationOf_primeLocalization _).dominatedBy (primeLocalization_center_le h) (fun x hx hu ↦
    (unitIn_primeLocalization _ ⟨x, hx⟩).mpr ((notMem_centerPrime h _).mpr hu))

/-- The local overring equals localization at its center iff it's already a localization. -/
lemma LocalizationOf.primeLocalization_center_eq (h : LocalizationOf A R) :
    primeLocalization A (centerPrime h.le) = R :=
  le_antisymm (primeLocalization_center_le h.le)
    (h.minimal (le_primeLocalization _) (primeLocalization_center_dominatedBy h.le))

lemma centerPrime_primeLocalization (p : Ideal A) [p.IsPrime] :
    centerPrime (le_primeLocalization p) = p := by
  ext x
  rw [← not_iff_not, notMem_centerPrime, unitIn_primeLocalization]

lemma LocalizationOf.isLocalization_center (h : LocalizationOf A R) :
    letI := inclusionAlgebra h.le
    IsLocalization.AtPrime R (centerPrime h.le) := by
  let := inclusionAlgebra h.le
  have e : (centerPrime h.le).primeCompl = localizationUnits h.le :=
    SetLike.ext fun x ↦ (notMem_centerPrime h.le x).trans (mem_localizationUnits _).symm
  change IsLocalization (centerPrime h.le).primeCompl R
  rw [e]
  exact h.isLocalization

lemma exists_localizationOf_dominatedBy (h : A ≤ R) :
    ∃ S : Subalgebra k K, IsLocalRing S ∧ LocalizationOf A S ∧ DominatedBy S R :=
  ⟨_, inferInstance, localizationOf_primeLocalization _, primeLocalization_center_dominatedBy h⟩

lemma LocalizationOf.of_minimal (h : A ≤ R)
    (min : ∀ S : Subalgebra k K, [IsLocalRing S] → A ≤ S → DominatedBy S R → R ≤ S) :
    LocalizationOf A R := by
  obtain ⟨S, _, hS, g⟩ := exists_localizationOf_dominatedBy h
  exact (le_antisymm g.le (min S hS.le g)) ▸ hS

end Center

section Map

variable {C : Type*} [CommRing C] [Algebra k C]

/-- A homomorphism extends to a localization once it sends each denominator to a unit. -/
lemma LocalizationOf.exists_extension (h : LocalizationOf A R) (f : A →ₐ[k] C)
    (hf : ∀ x : A, UnitIn R x → IsUnit (f x)) :
    ∃ g : R →ₐ[k] C, ∀ x : A, g (Subalgebra.inclusion h.le x) = f x := by
  let := inclusionAlgebra h.le
  have := inclusionAlgebra_tower h.le
  have := h.isLocalization
  have hu : ∀ x : localizationUnits h.le, IsUnit (f x) :=
    fun x ↦ hf _ ((mem_localizationUnits _).mp x.prop)
  refine ⟨IsLocalization.liftAlgHom hu, fun x ↦ ?_⟩
  exact IsLocalization.lift_eq hu x

lemma LocalizationOf.isLocalHom (h : LocalizationOf A R) (g : R →ₐ[k] C)
    (hu : ∀ x : A, IsUnit (g (Subalgebra.inclusion h.le x)) → UnitIn R x) :
    IsLocalHom g := by
  constructor
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x x.prop
  have hunit : IsUnit (g ((⟨d, h.le hd⟩ : R) * x)) := by
    rw [map_mul]
    exact (hdu.isUnit.map g).mul hx
  have hxu := hdu.inv.mul (hu ⟨_, hdx⟩ hunit)
  exact UnitIn.coe_iff.mp (by simpa only [inv_mul_cancel_left₀ hdu.ne_zero] using hxu)

/-- Any homomorphism to a local ring extends to a local homomorphism on the localization
at the preimage of the maximal ideal. -/
lemma exists_localizationOf_extension [IsLocalRing C] (f : A →ₐ[k] C) :
    ∃ (R : Subalgebra k K) (_ : IsLocalRing R) (h : LocalizationOf A R) (g : R →ₐ[k] C),
      IsLocalHom g ∧ ∀ x : A, g (Subalgebra.inclusion h.le x) = f x := by
  let p := Ideal.comap f (IsLocalRing.maximalIdeal C)
  have : p.IsPrime := Ideal.IsPrime.comap _
  have hu (x : A) : UnitIn (primeLocalization A p) x ↔ IsUnit (f x) :=
    (unitIn_primeLocalization p x).trans not_not
  obtain ⟨g, hg⟩ := (localizationOf_primeLocalization p).exists_extension f (fun x ↦ (hu x).mp)
  refine ⟨_, inferInstance, localizationOf_primeLocalization p, g,
    (localizationOf_primeLocalization p).isLocalHom g ?_, hg⟩
  intro x
  rw [hg]
  exact (hu x).mpr

end Map

section Overlap

lemma PreservesLocalizations.exists_denominator [IsLocalRing R]
    (h : PreservesLocalizations A B) (hBR : B ≤ R) (hx : x ∈ B) :
    ∃ d ∈ A, UnitIn R d ∧ d * x ∈ A := by
  obtain ⟨_, _, hS, g⟩ := exists_localizationOf_dominatedBy hBR
  obtain ⟨d, hd, hu, hm⟩ := (h.localization _ hS).exists_denominator _ (hS.le hx)
  exact ⟨d, hd, hu.mono g.le, hm⟩

lemma PreservesLocalizations.le_of_dominatedBy [IsLocalRing R] (h : PreservesLocalizations A B)
    (hBR : B ≤ R) (hAS : A ≤ S) (hSR : DominatedBy S R) :
    B ≤ S := by
  intro x hx
  obtain ⟨d, hd, hu, hm⟩ := h.exists_denominator hBR hx
  exact (hSR.reflects_units d (hAS hd) hu).mul_mem_iff.mp (hAS hm)

lemma PreservesLocalizations.sup_left (h : PreservesLocalizations A B) (C : Subalgebra k K) :
    PreservesLocalizations (C ⊔ A) (C ⊔ B) := by
  have h' : C ⊔ A ≤ C ⊔ B := sup_le_sup le_rfl h.le
  refine ⟨h', fun R _ g ↦ LocalizationOf.of_minimal (h'.trans g.le) ?_⟩
  intro S _ hS hSR
  refine g.minimal (sup_le (le_sup_left.trans hS) ?_) hSR
  exact h.le_of_dominatedBy (le_sup_right.trans g.le) (le_sup_right.trans hS) hSR

end Overlap

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.Localization


-- >>> OAI.RingTheory.CommonField.RationalExtension
section
/-!
# Subalgebras of a rational function field

A `RationalExtension` presents a field by a coefficient embedding and a finite
family of independent variables. The homogeneous parts of a subalgebra generated
by monomials form a direct sum decomposition, and their coefficients can be
recovered by linear projections.

Adjoining nonzero scalar multiples of the variables to a coefficient ring gives
a polynomial algebra. When the coefficient ring is local with fraction field
equal to the coefficient field, specializing each scaled variable to one yields
a local extension that retracts onto the coefficient ring. This construction
lets a comparison of blowup charts take place in a single field.
-/

section

noncomputable section

universe u

namespace OAI.RingTheory.CommonField

/-- Data presenting `Ω` as `K(t j | j : J)`, over `k`. -/
structure RationalExtension
    (k K J Ω : Type u) [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
    [Fintype J] where
  /-- Copy of `K` inside `Ω`. -/
  ι : K →ₐ[k] Ω
  /-- Variables. -/
  t : J → Ω
  eval_injective : Function.Injective (MvPolynomial.aevalTower ι t)
  eval_fraction (x : Ω) : ∃ p q, x = MvPolynomial.aevalTower ι t p / MvPolynomial.aevalTower ι t q

namespace RationalExtension

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
  [Fintype J] (β : RationalExtension k K J Ω)

open MvPolynomial

/-- Monomial with coefficient. -/
def term (d : J → ℕ) (c : K) : Ω := β.ι c * ∏ j, β.t j ^ d j

/-- Construct an abstract rational function field, staying in the same universe. -/
theorem exists_extension (k K J : Type u) [Field k] [Field K] [Algebra k K] [Fintype J] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω), Nonempty (RationalExtension k K J Ω) := by
  refine ⟨FractionRing (MvPolynomial J K), inferInstance, inferInstance, ?_⟩
  let f := IsScalarTower.toAlgHom k (MvPolynomial J K) (FractionRing (MvPolynomial J K))
  let ι := f.comp (IsScalarTower.toAlgHom k K (MvPolynomial J K))
  let t (j : J) := f (X j)
  have h : aevalTower ι t = f := by
    apply AlgHom.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C => rw [aevalTower_C]; rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul_X _ _ hx => rw [map_mul, map_mul, hx, aevalTower_X]
  refine ⟨ι, t, ?_, ?_⟩
  · rw [h]
    exact IsFractionRing.injective _ _
  · intro x
    rw [h]
    obtain ⟨p, q, -, hx⟩ := IsFractionRing.div_surjective (MvPolynomial J K) x
    exact ⟨p, q, hx.symm⟩

/-- To prove that `Ω` is the fraction field of some subalgebra, check containment
of the coefficient field and variables in any intermediate field containing that
subalgebra. -/
theorem isFractionRing (B : Subalgebra k Ω)
    (hB : ∀ L : IntermediateField k Ω, B ≤ L.toSubalgebra →
      (∀ x, β.ι x ∈ L) ∧ (∀ j, β.t j ∈ L)) :
    IsFractionRing B Ω := by
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ IntermediateField.adjoin k (B : Set Ω) := by
    obtain ⟨hK, ht⟩ := hB _ (IntermediateField.subset_adjoin k (B : Set Ω))
    have hev (p) : aevalTower β.ι β.t p ∈ IntermediateField.adjoin k (B : Set Ω) :=
      eval₂_mem (f := β.ι.toRingHom) (fun _ _ ↦ hK _) ht
    obtain ⟨p, q, rfl⟩ := β.eval_fraction x
    exact div_mem (hev p) (hev q)
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hx
  obtain ⟨a, ha, b, hb, h⟩ := hx
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩

section Monomials

theorem t_ne_zero (j : J) : β.t j ≠ 0 := by
  rw [← aevalTower_X β.ι β.t j]
  exact (map_ne_zero_iff _ β.eval_injective).mpr (X_ne_zero j)

theorem term_zero_degree (c : K) : β.term 0 c = β.ι c := by
  simp [term]

theorem term_zero (d : J → ℕ) : β.term d 0 = 0 := by
  simp [term]

theorem term_single [DecidableEq J] (j : J) (n : ℕ) (c : K) :
    β.term (Pi.single j n) c = β.ι c * β.t j ^ n := by
  unfold term
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ h; rw [Pi.single_eq_of_ne h, pow_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem term_mul_term (d e : J → ℕ) (c c' : K) :
    β.term d c * β.term e c' = β.term (d + e) (c * c') := by
  unfold term
  rw [mul_mul_mul_comm, map_mul, ← Finset.prod_mul_distrib]
  simp_rw [Pi.add_apply, pow_add]

/-- Sending a coefficient to the corresponding monomial in fixed degree. -/
def termLinear (d : J → ℕ) : K →ₗ[k] Ω where
  toFun := β.term d
  map_add' _ _ := by rw [term, term, term, map_add, add_mul]
  map_smul' _ _ := by rw [term, term, map_smul, smul_mul_assoc]; rfl

/-- A choice extending monomial coefficient extraction `k`-linearly to all of `Ω`.
Only used on polynomials. -/
def coeff (d : J → ℕ) : Ω →ₗ[k] K :=
  ((lcoeff K (Finsupp.equivFunOnFinite.symm d)).restrictScalars k).comp
    (aevalTower β.ι β.t).toLinearMap.leftInverse

theorem coeff_eval (d : J → ℕ) (p : MvPolynomial J K) :
    β.coeff d (aevalTower β.ι β.t p) =
      p.coeff (Finsupp.equivFunOnFinite.symm d) := by
  change ((aevalTower β.ι β.t).toLinearMap.leftInverse
    ((aevalTower β.ι β.t).toLinearMap p)).coeff _ = _
  rw [LinearMap.leftInverse_apply_of_inj]
  exact LinearMap.ker_eq_bot.mpr β.eval_injective

theorem coeff_term (d e : J → ℕ) [Decidable (d = e)] (c : K) :
    β.coeff d (β.term e c) = if d = e then c else 0 := by
  classical
  have h : aevalTower β.ι β.t (monomial (Finsupp.equivFunOnFinite.symm e) c) = β.term e c := by
    change eval₂ _ _ _ = _
    rw [eval₂_monomial, Finsupp.prod_pow]
    rfl
  rw [← h, coeff_eval, coeff_monomial]
  exact if_congr ((Equiv.apply_eq_iff_eq _).trans eq_comm) rfl rfl

theorem coeff_term_self (d : J → ℕ) (c : K) : β.coeff d (β.term d c) = c := by
  classical
  rw [coeff_term, ite_eq_left rfl]

theorem term_eq_zero (d : J → ℕ) (c : K) : β.term d c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by rw [← β.coeff_term_self d c, h, map_zero], by rintro rfl; exact β.term_zero d⟩

end Monomials

section Grading

/-- The homogeneous monomials (of fixed degree) belonging to a subalgebra. -/
def homogeneousPart (B : Subalgebra k Ω) (d : J → ℕ) : Submodule k Ω :=
  B.toSubmodule ⊓ (β.termLinear d).range

theorem mem_homogeneousPart {B : Subalgebra k Ω} {d : J → ℕ} {x : Ω} :
    x ∈ β.homogeneousPart B d ↔ x ∈ B ∧ ∃ c, β.term d c = x := Iff.rfl

theorem one_mem_homogeneousPart (B : Subalgebra k Ω) : (1 : Ω) ∈ β.homogeneousPart B 0 :=
  β.mem_homogeneousPart.mpr ⟨B.one_mem, 1, by rw [term_zero_degree, map_one]⟩

theorem homogeneousPart_mul_le (B : Subalgebra k Ω) (d e : J → ℕ) :
    β.homogeneousPart B d * β.homogeneousPart B e ≤ β.homogeneousPart B (d + e) := by
  rw [Submodule.mul_le]
  simp only [mem_homogeneousPart]
  rintro _ ⟨hx, c, rfl⟩ _ ⟨hy, c', rfl⟩
  exact ⟨B.mul_mem hx hy, _, (β.term_mul_term d e c c').symm⟩

theorem iSupIndep_homogeneousPart (B : Subalgebra k Ω) : iSupIndep (β.homogeneousPart B) := by
  classical
  intro d
  have h : (⨆ e, ⨆ (_ : e ≠ d), β.homogeneousPart B e) ≤ LinearMap.ker (β.coeff d) := by
    refine iSup_le fun e ↦ iSup_le fun h x hx ↦ ?_
    obtain ⟨-, c, rfl⟩ := β.mem_homogeneousPart.mp hx
    rw [LinearMap.mem_ker, coeff_term, ite_eq_right (Ne.symm h)]
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨-, c, rfl⟩ := β.mem_homogeneousPart.mp hx
  have hc := h hx'
  rw [LinearMap.mem_ker, coeff_term_self] at hc
  rw [hc, term_zero]

omit [Fintype J] in
private theorem adjoin_le_sum {s : Set Ω} (P : (J → ℕ) → Submodule k Ω) (h1 : 1 ∈ P 0)
    (hm : ∀ d e, P d * P e ≤ P (d + e)) (hs : ∀ x ∈ s, ∃ d, x ∈ P d) :
    (Algebra.adjoin k s).toSubmodule ≤ ⨆ d, P d := by
  let M := ⨆ d, P d
  have hone : (1 : Ω) ∈ M := le_iSup P 0 h1
  have hmul : M * M ≤ M := by
    rw [show M = ⨆ d, P d from rfl, Submodule.iSup_mul]
    refine iSup_le fun d ↦ ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun e ↦ (hm d e).trans (le_iSup P _)
  change Algebra.adjoin k s ≤ M.toSubalgebra hone (fun x y hx hy ↦
    Submodule.mul_le.mp hmul x hx y hy)
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨d, hd⟩ := hs x hx
  exact le_iSup P d hd

/-- Generation by monomials implies homogeneity. -/
theorem iSup_homogeneousPart_adjoin {s : Set Ω} (hs : ∀ x ∈ s, ∃ d c, β.term d c = x) :
    (⨆ d, β.homogeneousPart (Algebra.adjoin k s) d) = (Algebra.adjoin k s).toSubmodule := by
  apply le_antisymm (iSup_le fun _ ↦ inf_le_left)
  apply adjoin_le_sum _ (β.one_mem_homogeneousPart _) (β.homogeneousPart_mul_le _)
  intro x hx
  obtain ⟨d, hd⟩ := hs x hx
  exact ⟨d, β.mem_homogeneousPart.mpr ⟨Algebra.subset_adjoin hx, hd⟩⟩

/-- If the allowed coefficients are closed under multiplication, and an algebra
is generated by monomials with allowed coefficients, every monomial belonging
to the algebra has allowed coefficient. -/
theorem coeff_mem_adjoin {s : Set Ω} (M : (J → ℕ) → Submodule k K) (h1 : 1 ∈ M 0)
    (hm : ∀ d e, M d * M e ≤ M (d + e))
    (hs : ∀ x ∈ s, ∃ d c, c ∈ M d ∧ β.term d c = x)
    {d : J → ℕ} {c : K} (hx : β.term d c ∈ Algebra.adjoin k s) : c ∈ M d := by
  let P e := (M e).map (β.termLinear e)
  have mem (e) (x) : x ∈ P e ↔ ∃ c ∈ M e, β.term e c = x := Iff.rfl
  have hsum : (Algebra.adjoin k s).toSubmodule ≤ ⨆ e, P e := by
    apply adjoin_le_sum
    · exact (mem ..).mpr ⟨1, h1, by rw [term_zero_degree, map_one]⟩
    · intro e f
      rw [Submodule.mul_le]
      simp only [mem]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, Submodule.mul_le.mp (hm e f) a ha b hb, (β.term_mul_term e f a b).symm⟩
    · simpa only [mem] using hs
  have hcoeff : (⨆ e, P e) ≤ (M d).comap (β.coeff d) := by
    refine iSup_le fun e y hy ↦ ?_
    obtain ⟨b, hb, rfl⟩ := (mem ..).mp hy
    classical
    rw [Submodule.mem_comap, coeff_term]
    split
    · subst e; exact hb
    · exact Submodule.zero_mem _
  rw [← β.coeff_term_self d c]
  exact hcoeff (hsum hx)

end Grading

section PolynomialRing

variable (R : Subalgebra k K) (g : J → K)

/-- Evaluate polynomials over `R` using the scaled variables `g j * t j`. -/
def scaledEval : MvPolynomial J R →ₐ[k] Ω :=
  aevalTower (β.ι.comp R.val) (fun j ↦ β.ι (g j) * β.t j)

theorem scaledEval_C (x : R) : β.scaledEval R g (C x) = β.ι x := aevalTower_C ..

theorem scaledEval_X (j : J) :
    β.scaledEval R g (X j) = β.ι (g j) * β.t j := aevalTower_X ..

theorem scaledEval_monomial (d : J →₀ ℕ) (a : R) :
    β.scaledEval R g (monomial d a) = β.term d (a * ∏ j, g j ^ d j) := by
  change eval₂ _ _ _ = _
  rw [eval₂_monomial, Finsupp.prod_pow, term, map_mul, map_prod, mul_assoc (β.ι _),
    ← Finset.prod_mul_distrib]
  simp_rw [map_pow, mul_pow]
  rfl

theorem coeff_scaledEval (d : J →₀ ℕ) (p : MvPolynomial J R) :
    β.coeff d (β.scaledEval R g p) = p.coeff d * (∏ j, g j ^ d j : K) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [scaledEval_monomial, coeff_term, coeff_monomial]
    by_cases h : e = d
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun h' ↦ h (DFunLike.coe_injective h'.symm)), ite_eq_right h]
      exact (zero_mul _).symm
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← add_mul, AddMonoidAlgebra.coeff_add]
    rfl

theorem scaledEval_injective (hg : ∀ j, g j ≠ 0) : Function.Injective (β.scaledEval R g) := by
  intro p q h
  apply MvPolynomial.ext
  intro d
  have hd := congrArg (β.coeff d) h
  rw [coeff_scaledEval, coeff_scaledEval] at hd
  exact Subtype.ext (mul_right_cancel₀
    (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ (hg j))) hd)

/-- Adjoin `g j * t j` to a copy of `R` in `Ω`. -/
def scaledPolynomialRing : Subalgebra k Ω := (β.scaledEval R g).range

theorem map_le_scaledPolynomialRing : R.map β.ι ≤ β.scaledPolynomialRing R g := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, β.scaledEval_C R g ⟨x, hx⟩⟩

theorem var_mem_scaledPolynomialRing (j : J) : β.ι (g j) * β.t j ∈ β.scaledPolynomialRing R g :=
  ⟨_, β.scaledEval_X R g j⟩

variable {R g}

theorem scaledPolynomialRing_le {S : Subalgebra k Ω} (h : R.map β.ι ≤ S)
    (ht : ∀ j, β.ι (g j) * β.t j ∈ S) : β.scaledPolynomialRing R g ≤ S := by
  rintro _ ⟨p, rfl⟩
  exact eval₂_mem (f := (β.ι.comp R.val).toRingHom) (p := p)
    (fun _ _ ↦ h ⟨_, (p.coeff _).property, rfl⟩) ht

variable (R)

/-- When the scale factors are nonzero this gives a polynomial algebra over `R`. -/
def scaledPolynomialRingEquiv (hg : ∀ j, g j ≠ 0) : MvPolynomial J R ≃ₐ[k] β.scaledPolynomialRing R g :=
  AlgEquiv.ofInjective _ (β.scaledEval_injective R g hg)

theorem coe_scaledPolynomialRingEquiv_apply (hg : ∀ j, g j ≠ 0) (p : MvPolynomial J R) :
    (β.scaledPolynomialRingEquiv R hg p : Ω) = β.scaledEval R g p := rfl

theorem formallySmooth_scaledPolynomialRing [Algebra.FormallySmooth k R] (hg : ∀ j, g j ≠ 0) :
    Algebra.FormallySmooth k (β.scaledPolynomialRing R g) := by
  have : Algebra.FormallySmooth k (MvPolynomial J R) := .comp k R _
  exact .of_equiv (β.scaledPolynomialRingEquiv R hg)

/-- There is a retraction evaluating each scaled variable to one. -/
theorem exists_retract_scaledPolynomialRing (hg : ∀ j, g j ≠ 0) :
    ∃ φ : β.scaledPolynomialRing R g →ₐ[k] R,
      (∀ (x : R) (hx : β.ι x ∈ β.scaledPolynomialRing R g), φ ⟨_, hx⟩ = x) ∧
      ∀ j, φ ⟨_, β.var_mem_scaledPolynomialRing R g j⟩ = 1 := by
  let e := β.scaledPolynomialRingEquiv R hg
  let v := aevalTower (AlgHom.id k R) (fun _ : J ↦ 1)
  refine ⟨v.comp e.symm.toAlgHom, ?_, ?_⟩
  · intro x hx
    have h : e (C x) = ⟨_, hx⟩ := Subtype.ext (β.scaledEval_C R g x)
    rw [← h]
    change v (e.symm _) = _
    rw [e.symm_apply_apply]
    exact aevalTower_C ..
  · intro j
    have h : e (X j) = ⟨_, β.var_mem_scaledPolynomialRing R g j⟩ := Subtype.ext (β.scaledEval_X R g j)
    rw [← h]
    change v (e.symm _) = _
    rw [e.symm_apply_apply]
    exact aevalTower_X ..

end PolynomialRing

end RationalExtension

section VariableMultiple

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
  [Fintype J]

/-- The copy of `U` multiplied by the variable `β.t j`. -/
def variableMultiple (β : RationalExtension k K J Ω) (U : Submodule k K) (j : J) : Submodule k Ω :=
  U.map β.ι.toLinearMap * (k ∙ β.t j)

variable {β : RationalExtension k K J Ω} {U : Submodule k K} {j : J}

theorem mem_variableMultiple {x : Ω} :
    x ∈ variableMultiple β U j ↔ ∃ c ∈ U, β.ι c * β.t j = x := by
  rw [variableMultiple, Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
    exact ⟨c, hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hx⟩

theorem mul_mem_variableMultiple {c : K} (h : c ∈ U) : β.ι c * β.t j ∈ variableMultiple β U j :=
  mem_variableMultiple.mpr ⟨c, h, rfl⟩

theorem variableMultiple_le {V : Submodule k Ω} :
    variableMultiple β U j ≤ V ↔ ∀ c ∈ U, β.ι c * β.t j ∈ V := by
  constructor
  · exact fun h _ hc ↦ h (mul_mem_variableMultiple hc)
  · intro h x hx
    obtain ⟨_, hc, rfl⟩ := mem_variableMultiple.mp hx
    exact h _ hc

end VariableMultiple

/-! ### Local retraction after adjoining scaled variables -/

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]

/-- A retraction implies that the smaller ring equals the contraction
of the larger, assuming fullness of the smaller fraction field. -/
private theorem contraction {R : Subalgebra k K} [IsFractionRing R K]
    (ι : K →ₐ[k] Ω) {S : Subalgebra k Ω}
    (f : R →ₐ[k] S) (hf : ∀ x, (f x : Ω) = ι x)
    (φ : S →ₐ[k] R) (hφ : Function.LeftInverse φ f) :
    S.comap ι = R := by
  apply le_antisymm
  · intro x hx
    let y : S := ⟨ι x, hx⟩
    obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj (nonZeroDivisors R) x
    change x * (b.val : K) = a at he
    have hb : (b.val : K) ≠ 0 := fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property) (Subtype.ext h)
    have hy : y * f b.val = f a := by
      apply Subtype.ext
      change ι x * (f b.val : Ω) = _
      rw [hf, hf, ← map_mul, he]
    have h := congrArg φ hy
    rw [map_mul, hφ, hφ] at h
    have eq : (φ y : K) = x :=
      mul_right_cancel₀ hb ((congrArg (fun z : R ↦ (z : K)) h).trans he.symm)
    exact eq ▸ (φ y).property
  · intro x hx
    change ι (⟨x, hx⟩ : R) ∈ S
    exact hf ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).property

/-- Lift `R` to a local ring in `Ω`, by localizing the polynomial ring
on scaled variables at the center of their specialization to `1`. -/
theorem RationalExtension.exists_localizationOf_scaledPolynomialRing [Fintype J]
    (β : RationalExtension k K J Ω) (R : Subalgebra k K) [IsLocalRing R] [IsFractionRing R K]
    {g : J → K} (hg : ∀ j, g j ≠ 0) :
    ∃ (S : Subalgebra k Ω) (_ : IsLocalRing S),
      LocalizationOf (β.scaledPolynomialRing R g) S ∧ S.comap β.ι = R ∧
        (∀ j, UnitIn S (β.ι (g j) * β.t j)) ∧
        ∃ (f : R →ₐ[k] S) (φ : S →ₐ[k] R),
          (∀ x, (f x : Ω) = β.ι x) ∧ IsLocalHom φ ∧ Function.LeftInverse φ f := by
  obtain ⟨v, hv, ht⟩ := β.exists_retract_scaledPolynomialRing R hg
  obtain ⟨S, hS, hl, φ, hφ, he⟩ := exists_localizationOf_extension v
  let f₀ : R →ₐ[k] β.scaledPolynomialRing R g :=
    (β.ι.comp R.val).codRestrict _ (fun x ↦ β.map_le_scaledPolynomialRing R g ⟨_, x.property, rfl⟩)
  let f := (Subalgebra.inclusion hl.le).comp f₀
  have hf : Function.LeftInverse φ f := fun x ↦ (he (f₀ x)).trans (hv x (f₀ x).property)
  refine ⟨S, hS, hl, contraction β.ι f (fun _ ↦ rfl) φ hf, ?_, f, φ, fun _ ↦ rfl, hφ, hf⟩
  intro j
  have hu : IsUnit (Subalgebra.inclusion hl.le ⟨_, β.var_mem_scaledPolynomialRing R g j⟩) := by
    rw [← isUnit_map_iff φ, he, ht]
    exact isUnit_one
  exact UnitIn.coe_iff.mpr hu

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.RationalExtension


-- >>> OAI.RingTheory.CommonField.Span
section
/-!
# Spans over subalgebras of a common field

Let `K` be a field extension of `k` and `A` a `k`-subalgebra of `K`. For
a `k`-subspace `M` of `K`, the product `extendSpan A M = A.toSubmodule * M` is
the smallest subspace containing `M` that is closed under multiplication by `A`.
Keeping the scalar field `k` fixed lets us compare such spans for different rings.

* `Stable A M` says `M` is already closed under multiplication by `A`.
* `FinitelyGenerated`, `Principal` and `UnitSpan` describe the span over `A`.
* `ideal` and `ofIdeal` identify the stable subspaces contained in `A` with its ideals.

These constructions require neither a common denominator for `M` nor the
assumption that `K` is the fraction field of `A`.
-/

section
noncomputable section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

section Definitions

variable (A M)

/-- Extension to the coefficient ring `A`. -/
def extendSpan : Submodule k K := A.toSubmodule * M

/-- Already stable under the coefficient ring. -/
def Stable : Prop := extendSpan A M = M

/-- Span (over `A`) of a generating set. -/
def ringSpan (s : Set K) : Submodule k K := extendSpan A (Submodule.span k s)

/-- Span (over `A`) of one generator. -/
def principalSpan (x : K) : Submodule k K := ringSpan A {x}

/-- Extension is finitely generated. -/
def FinitelyGenerated : Prop := ∃ s : Set K, s.Finite ∧ extendSpan A M = ringSpan A s

/-- Extension is principal (including zero). -/
def Principal : Prop := ∃ x : K, extendSpan A M = principalSpan A x

/-- Extension is the unit ideal. -/
def UnitSpan : Prop := extendSpan A M = A.toSubmodule

end Definitions

/-! ### Extension -/

lemma mul_mem_extendSpan (hx : x ∈ A) (hy : y ∈ M) : x * y ∈ extendSpan A M :=
  Submodule.mul_mem_mul (show x ∈ A.toSubmodule from hx) hy

lemma le_extendSpan (A : Subalgebra k K) (M : Submodule k K) : M ≤ extendSpan A M := by
  intro x hx
  simpa only [one_mul] using mul_mem_extendSpan (one_mem A) hx

lemma mem_extendSpan (A : Subalgebra k K) (hx : x ∈ M) : x ∈ extendSpan A M :=
  le_extendSpan A M hx


lemma extendSpan_induction (hx : x ∈ extendSpan A M) {p : ∀ x, x ∈ extendSpan A M → Prop}
    (mul : ∀ x (hx : x ∈ A) y (hy : y ∈ M), p (x * y) (mul_mem_extendSpan hx hy))
    (add : ∀ x hx y hy, p x hx → p y hy → p (x + y) (add_mem hx hy)) :
    p x hx :=
  Submodule.mul_induction_on' (C := p) mul add hx

lemma extendSpan_mono₂ (h : A ≤ B) (h' : M ≤ N) : extendSpan A M ≤ extendSpan B N :=
  mul_le_mul' (show A.toSubmodule ≤ B.toSubmodule from h) h'

lemma extendSpan_mono (A : Subalgebra k K) (h : M ≤ N) : extendSpan A M ≤ extendSpan A N :=
  extendSpan_mono₂ le_rfl h

lemma extendSpan_sup_ring (A B : Subalgebra k K) (M : Submodule k K) :
    extendSpan (A ⊔ B) M = extendSpan A (extendSpan B M) := by
  rw [extendSpan, extendSpan, extendSpan, ← mul_assoc, Subalgebra.mul_toSubmodule]

lemma extendSpan_trans (h : A ≤ B) (M : Submodule k K) :
    extendSpan B (extendSpan A M) = extendSpan B M := by
  rw [← extendSpan_sup_ring, sup_eq_left.mpr h]

lemma extendSpan_idem (A : Subalgebra k K) (M : Submodule k K) :
    extendSpan A (extendSpan A M) = extendSpan A M :=
  extendSpan_trans le_rfl M

lemma extendSpan_toSubmodule (h : A ≤ B) :
    extendSpan B A.toSubmodule = B.toSubmodule := by
  rw [extendSpan, Subalgebra.mul_toSubmodule, sup_eq_left.mpr h]

lemma extendSpan_le_of_le (h : A ≤ B) (h' : extendSpan A M ≤ extendSpan A N) :
    extendSpan B M ≤ extendSpan B N := by
  simpa only [extendSpan_trans h] using extendSpan_mono B h'

lemma extendSpan_eq_of_le (h : A ≤ B) (h' : extendSpan A M = extendSpan A N) :
    extendSpan B M = extendSpan B N := by
  rw [← extendSpan_trans h, h', extendSpan_trans h]

lemma extendSpan_zero (A : Subalgebra k K) : extendSpan A 0 = 0 := mul_zero _

lemma extendSpan_one (A : Subalgebra k K) : extendSpan A 1 = A.toSubmodule := mul_one _

lemma extendSpan_eq_zero : extendSpan A M = 0 ↔ M = 0 :=
  ⟨fun h => (le_extendSpan A M).trans_eq h |>.antisymm bot_le, fun h => h ▸ extendSpan_zero A⟩

lemma extendSpan_ne_zero : extendSpan A M ≠ 0 ↔ M ≠ 0 := extendSpan_eq_zero.not

lemma toSubmodule_ne_zero (A : Subalgebra k K) : A.toSubmodule ≠ 0 :=
  (Submodule.ne_bot_iff _).mpr ⟨1, one_mem A, one_ne_zero⟩

/-! ### Stability -/

lemma Stable.eq (h : Stable A M) : extendSpan A M = M := h

lemma Stable.mk (h : ∀ x ∈ A, ∀ y ∈ M, x * y ∈ M) : Stable A M :=
  le_antisymm (Submodule.mul_le.mpr h) (le_extendSpan A M)

lemma Stable.mul_mem (h : Stable A M) (hx : x ∈ A) (hy : y ∈ M) : x * y ∈ M := by
  rw [← h.eq]
  exact mul_mem_extendSpan hx hy

lemma Stable.mul_mem_right (h : Stable A M) (hx : x ∈ M) (hy : y ∈ A) : x * y ∈ M :=
  mul_comm y x ▸ h.mul_mem hy hx

lemma Stable.extendSpan_le (h : Stable A N) : extendSpan A M ≤ N ↔ M ≤ N :=
  ⟨fun e => (le_extendSpan _ _).trans e, fun e => (extendSpan_mono A e).trans_eq h.eq⟩

lemma Stable.of_le (h : Stable B M) (hAB : A ≤ B) : Stable A M :=
  .mk fun _ hx _ hy => h.mul_mem (hAB hx) hy

lemma stable_extendSpan (A : Subalgebra k K) (M : Submodule k K) : Stable A (extendSpan A M) :=
  extendSpan_idem A M

lemma stable_self (A : Subalgebra k K) : Stable A A.toSubmodule :=
  extendSpan_toSubmodule le_rfl

lemma extendSpan_le_self : extendSpan A M ≤ A.toSubmodule ↔ M ≤ A.toSubmodule :=
  (stable_self A).extendSpan_le

lemma extendSpan_le_extendSpan : extendSpan A M ≤ extendSpan A N ↔ M ≤ extendSpan A N :=
  (stable_extendSpan A N).extendSpan_le

/-! ### Generators -/

lemma stable_ringSpan (A : Subalgebra k K) (s : Set K) : Stable A (ringSpan A s) :=
  stable_extendSpan _ _

lemma mem_ringSpan (A : Subalgebra k K) (hx : x ∈ s) : x ∈ ringSpan A s :=
  mem_extendSpan A (Submodule.subset_span hx)

lemma Stable.ringSpan_le (h : Stable A M) : ringSpan A s ≤ M ↔ s ⊆ M := by
  rw [ringSpan, h.extendSpan_le, Submodule.span_le]

lemma ringSpan_mono (A : Subalgebra k K) (h : s ⊆ t) : ringSpan A s ≤ ringSpan A t :=
  extendSpan_mono A (Submodule.span_mono h)

lemma extendSpan_ringSpan (h : A ≤ B) (s : Set K) : extendSpan B (ringSpan A s) = ringSpan B s :=
  extendSpan_trans h _

lemma ringSpan_coe (A : Subalgebra k K) (M : Submodule k K) :
    ringSpan A (M : Set K) = extendSpan A M := by
  rw [ringSpan, Submodule.span_eq]

lemma stable_principalSpan (A : Subalgebra k K) (x : K) : Stable A (principalSpan A x) :=
  stable_ringSpan _ _

lemma extendSpan_principalSpan (h : A ≤ B) (x : K) :
    extendSpan B (principalSpan A x) = principalSpan B x :=
  extendSpan_ringSpan h _

lemma Stable.principalSpan_le (h : Stable A M) : principalSpan A x ≤ M ↔ x ∈ M := by
  rw [principalSpan, h.ringSpan_le, Set.singleton_subset_iff, SetLike.mem_coe]

lemma mem_principalSpan : y ∈ principalSpan A x ↔ ∃ r ∈ A, r * x = y :=
  Submodule.mem_mul_span_singleton

lemma mem_principalSpan_self (A : Subalgebra k K) (x : K) : x ∈ principalSpan A x :=
  mem_principalSpan.mpr ⟨1, one_mem A, one_mul x⟩

lemma mem_principalSpan_iff_div_mem (hx : x ≠ 0) : y ∈ principalSpan A x ↔ y / x ∈ A := by
  simp [mem_principalSpan, ← eq_div_iff hx]

lemma extendSpan_eq_principalSpan_of_le (h : A ≤ B) (h' : extendSpan A M = principalSpan A x) :
    extendSpan B M = principalSpan B x := by
  rw [← extendSpan_trans h, h', extendSpan_principalSpan h]

lemma extendSpan_eq_principalSpan :
    extendSpan A M = principalSpan A x ↔ x ∈ extendSpan A M ∧ M ≤ principalSpan A x := by
  rw [← (stable_principalSpan _ _).extendSpan_le, ← (stable_extendSpan _ _).principalSpan_le,
    and_comm, le_antisymm_iff]

lemma principalSpan_one (A : Subalgebra k K) : principalSpan A 1 = A.toSubmodule := by
  rw [principalSpan, ringSpan, ← Submodule.one_eq_span, extendSpan_one]

lemma principalSpan_zero (A : Subalgebra k K) : principalSpan A 0 = 0 := by
  rw [principalSpan, ringSpan, extendSpan_eq_zero]
  simp

lemma principalSpan_eq_zero : principalSpan A x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, principalSpan_zero]⟩
  have := mem_principalSpan_self A x
  rw [h] at this
  exact this

lemma generator_ne_zero (h : extendSpan A M = principalSpan A x) (hne : M ≠ 0) : x ≠ 0 := by
  rwa [Ne, ← principalSpan_eq_zero (A := A), ← h, extendSpan_eq_zero]

lemma unitSpan_iff : UnitSpan A M ↔ 1 ∈ extendSpan A M ∧ M ≤ A.toSubmodule := by
  rw [UnitSpan, ← principalSpan_one, extendSpan_eq_principalSpan]

lemma UnitSpan.eq (h : UnitSpan A M) : extendSpan A M = A.toSubmodule := h

lemma UnitSpan.one_mem (h : UnitSpan A M) : 1 ∈ extendSpan A M := (unitSpan_iff.mp h).1

lemma UnitSpan.le (h : UnitSpan A M) : M ≤ A.toSubmodule := (unitSpan_iff.mp h).2

/-! ### Genuine ideals -/

/-- Ideal given by intersecting the extension with `A`. See `ofIdeal_ideal` for
the common case `M ≤ A.toSubmodule`. -/
def ideal (A : Subalgebra k K) (M : Submodule k K) : Ideal A := {
  carrier := {x | (x : K) ∈ extendSpan A M}
  zero_mem' := (extendSpan A M).zero_mem
, add_mem' h h' := (extendSpan A M).add_mem h h'
  smul_mem' a _ h := (stable_extendSpan A M).mul_mem a.prop h
}

/-- View an ideal in the overfield. -/
def ofIdeal (I : Ideal A) : Submodule k K :=
  (I.restrictScalars k).map A.val.toLinearMap

lemma mem_ideal {x : A} : x ∈ ideal A M ↔ (x : K) ∈ extendSpan A M := Iff.rfl

lemma mem_ofIdeal {I : Ideal A} : x ∈ ofIdeal I ↔ ∃ y ∈ I, (y : K) = x :=
  Submodule.mem_map

lemma coe_mem_ofIdeal {I : Ideal A} {x : A} : (x : K) ∈ ofIdeal I ↔ x ∈ I := by
  simp [mem_ofIdeal]

lemma ofIdeal_le (I : Ideal A) : ofIdeal I ≤ A.toSubmodule := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_ofIdeal.mp hx
  exact y.prop

lemma stable_ofIdeal (I : Ideal A) : Stable A (ofIdeal I) := by
  apply Stable.mk
  intro x hx y hy
  obtain ⟨y, hy', rfl⟩ := mem_ofIdeal.mp hy
  exact mem_ofIdeal.mpr ⟨_, I.mul_mem_left ⟨x, hx⟩ hy', rfl⟩

lemma ideal_ofIdeal (I : Ideal A) : ideal A (ofIdeal I) = I := by
  ext
  rw [mem_ideal, (stable_ofIdeal I).eq, coe_mem_ofIdeal]

lemma ofIdeal_ideal (h : M ≤ A.toSubmodule) : ofIdeal (ideal A M) = extendSpan A M := by
  ext x
  rw [mem_ofIdeal]
  constructor
  · rintro ⟨_, h', rfl⟩
    exact h'
  · exact fun hx => ⟨⟨x, extendSpan_le_self.mpr h hx⟩, hx, rfl⟩

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.Span


-- >>> OAI.RingTheory.CommonField.Denominators
section
/-!
# Local criteria for spans in a common field

A finite family in the localized span of a subspace has a common denominator.
For one element, `denominatorIdeal` collects all denominators. This ideal
yields a criterion for membership at each prime and hence for membership in the
original span. We also characterize the localizations at which a span is the
unit ideal, and prove that generators of principal spans descend under domination.
-/

section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {A B R S : Subalgebra k K} {M N : Submodule k K} {x y : K}

lemma Stable.unit_mul_mem_iff (h : Stable R M) (hx : UnitIn R x) :
    x * y ∈ M ↔ y ∈ M :=
  ⟨fun hy ↦ by
    rw [← inv_mul_cancel_left₀ hx.ne_zero y]
    exact h.mul_mem hx.inv_mem hy, h.mul_mem hx.mem⟩

namespace LocalizationOf

lemma mem_extendSpan_iff (h : LocalizationOf A R) :
    x ∈ extendSpan R M ↔ ∃ d ∈ A, UnitIn R d ∧ d * x ∈ extendSpan A M := by
  constructor
  · intro hx
    induction hx using extendSpan_induction with
    | mul x hx y hy =>
      obtain ⟨d, hd, hu, hm⟩ := h.exists_denominator x hx
      exact ⟨d, hd, hu, by rw [← mul_assoc]; exact mul_mem_extendSpan hm hy⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨a, ha, hau, ham⟩ := ih
      obtain ⟨b, hb, hbu, hbm⟩ := jh
      refine ⟨a * b, mul_mem ha hb, hau.mul hbu, ?_⟩
      rw [mul_add, mul_assoc, mul_assoc, mul_left_comm a b]
      exact add_mem ((stable_extendSpan ..).mul_mem hb ham) ((stable_extendSpan ..).mul_mem ha hbm)
  · rintro ⟨d, -, hu, hm⟩
    exact ((stable_extendSpan ..).unit_mul_mem_iff hu).mp (extendSpan_mono₂ h.le le_rfl hm)

/-- Simultaneously clear the denominators of any finite subset of the extended span. -/
lemma exists_common_denominator_extendSpan (h : LocalizationOf A R) {s : Set K} (hs : s.Finite)
    (hm : s ⊆ extendSpan R M) :
    ∃ d ∈ A, UnitIn R d ∧ ∀ x ∈ s, d * x ∈ extendSpan A M := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, UnitIn.one _, fun _ hx ↦ hx.elim⟩
  | @insert x s _ _ ih =>
    rw [Set.insert_subset_iff] at hm
    obtain ⟨a, ha, hau, ham⟩ := h.mem_extendSpan_iff.mp hm.1
    obtain ⟨b, hb, hbu, hbm⟩ := ih hm.2
    refine ⟨a * b, mul_mem ha hb, hau.mul hbu, ?_⟩
    rintro y (rfl | hy)
    · rw [mul_assoc, mul_left_comm a b]
      exact (stable_extendSpan ..).mul_mem hb ham
    · rw [mul_assoc]
      exact (stable_extendSpan ..).mul_mem ha (hbm y hy)

lemma exists_common_denominator (h : LocalizationOf A R) {s : Set K} (hs : s.Finite)
    (hm : s ⊆ R) :
    ∃ d ∈ A, UnitIn R d ∧ ∀ x ∈ s, d * x ∈ A := by
  simpa only [extendSpan_one, Subalgebra.mem_toSubmodule] using
    h.exists_common_denominator_extendSpan (M := 1) hs (by rw [extendSpan_one]; exact hm)

end LocalizationOf

/-- Denominators taking `x` into the extension of `M`. -/
noncomputable def denominatorIdeal (A : Subalgebra k K) (M : Submodule k K) (x : K) : Ideal A := {
  carrier := {d | (d : K) * x ∈ extendSpan A M}
  zero_mem' := by change (0 : K) * x ∈ extendSpan A M; rw [zero_mul]; exact zero_mem _
, add_mem' {d e} hd he := by
    change ((d : K) + e) * x ∈ extendSpan A M
    rw [add_mul]
    exact add_mem hd he
  smul_mem' c d hd := by
    change (c : K) * d * x ∈ extendSpan A M
    rw [mul_assoc]
    exact (stable_extendSpan ..).mul_mem c.prop hd
}

lemma mem_denominatorIdeal {d : A} :
    d ∈ denominatorIdeal A M x ↔ (d : K) * x ∈ extendSpan A M := Iff.rfl

/-- Membership at a prime is detected by a denominator outside the prime. -/
lemma mem_extendSpan_primeLocalization (p : Ideal A) [p.IsPrime] :
    x ∈ extendSpan (primeLocalization A p) M ↔ ¬ denominatorIdeal A M x ≤ p := by
  rw [(localizationOf_primeLocalization p).mem_extendSpan_iff]
  constructor
  · rintro ⟨d, hd, hu, hm⟩ h
    exact (unitIn_primeLocalization p ⟨d, hd⟩).mp hu (h (mem_denominatorIdeal.mpr hm))
  · intro h
    obtain ⟨d, hd, hdp⟩ := SetLike.not_le_iff_exists.mp h
    exact ⟨d, d.prop, (unitIn_primeLocalization p d).mpr hdp, mem_denominatorIdeal.mp hd⟩

lemma mem_extendSpan_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → x ∈ extendSpan R M) :
    x ∈ extendSpan A M := by
  have e : denominatorIdeal A M x = ⊤ := by
    by_contra hn
    obtain ⟨p, _, hp⟩ := Ideal.exists_le_maximal _ hn
    exact (mem_extendSpan_primeLocalization p).mp (h _ (localizationOf_primeLocalization p)) hp
  have : (1 : K) * x ∈ extendSpan A M :=
    (mem_denominatorIdeal (d := 1)).mp (by rw [e]; exact trivial)
  rwa [one_mul] at this

lemma extendSpan_le_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → extendSpan R M ≤ extendSpan R N) :
    extendSpan A M ≤ extendSpan A N :=
  fun _ hx ↦ mem_extendSpan_of_localizationOf (fun R _ hr ↦ h R hr (extendSpan_mono₂ hr.le le_rfl hx))

lemma extendSpan_eq_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → extendSpan R M = extendSpan R N) :
    extendSpan A M = extendSpan A N :=
  le_antisymm (extendSpan_le_of_localizationOf (fun R _ hr ↦ (h R hr).le))
    (extendSpan_le_of_localizationOf (fun R _ hr ↦ (h R hr).ge))

lemma mem_of_mem_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → x ∈ R) :
    x ∈ A := by
  rw [← Subalgebra.mem_toSubmodule, ← extendSpan_one]
  exact mem_extendSpan_of_localizationOf (fun R _ hr ↦ by rw [extendSpan_one]; exact h R hr)

lemma unitSpan_of_unitIn (h : M ≤ R.toSubmodule) (hm : x ∈ extendSpan R M) (hu : UnitIn R x) :
    UnitSpan R M := by
  refine unitSpan_iff.mpr ⟨?_, h⟩
  rw [← inv_mul_cancel₀ hu.ne_zero]
  exact (stable_extendSpan ..).mul_mem hu.inv_mem hm

lemma unitSpan_of_mem_unitIn (h : M ≤ R.toSubmodule) (hm : x ∈ M) (hu : UnitIn R x) :
    UnitSpan R M :=
  unitSpan_of_unitIn h (mem_extendSpan R hm) hu

section Local

variable [IsLocalRing R]

lemma UnitSpan.exists_unitIn (h : UnitSpan R M) : ∃ x ∈ M, UnitIn R x := by
  by_contra hn
  have hM : M ≤ ofIdeal (IsLocalRing.maximalIdeal R) := by
    intro x hx
    refine mem_ofIdeal.mpr ⟨⟨x, h.le hx⟩, fun hu ↦ ?_, rfl⟩
    exact hn ⟨x, hx, UnitIn.coe_iff.mpr hu⟩
  have he := (stable_ofIdeal _).extendSpan_le.mpr hM
  have : (1 : R) ∈ IsLocalRing.maximalIdeal R :=
    coe_mem_ofIdeal.mp (he h.one_mem)
  exact this isUnit_one

lemma DominatedBy.of_unitSpan (h : DominatedBy S R) (hle : M ≤ S.toSubmodule) (hu : UnitSpan R M) :
    UnitSpan S M := by
  obtain ⟨x, hx, hu⟩ := hu.exists_unitIn
  exact unitSpan_of_mem_unitIn hle hx (h.reflects_units x (hle hx) hu)

lemma unitSpan_iff_center (h : A ≤ R) (hle : M ≤ A.toSubmodule) :
    UnitSpan R M ↔ ¬ ideal A M ≤ centerPrime h := by
  constructor
  · intro hu hc
    obtain ⟨x, hx, hu⟩ := hu.exists_unitIn
    exact (notMem_centerPrime h ⟨x, hle hx⟩).mpr hu (hc (mem_ideal.mpr (mem_extendSpan A hx)))
  · intro hc
    obtain ⟨x, hx, hu⟩ := SetLike.not_le_iff_exists.mp hc
    exact unitSpan_of_unitIn (fun _ hy ↦ h (hle hy))
      (extendSpan_mono₂ h le_rfl (mem_ideal.mp hx)) ((notMem_centerPrime h x).mp hu)

end Local

lemma unitSpan_primeLocalization_iff (p : Ideal A) [p.IsPrime] (hle : M ≤ A.toSubmodule) :
    UnitSpan (primeLocalization A p) M ↔ ¬ ideal A M ≤ p := by
  rw [unitSpan_iff_center (le_primeLocalization p) hle, centerPrime_primeLocalization]

/-- If `S` dominates `R`, an element of a principal `R`-span that generates
the extended span over `S` already generates over `R`. -/
lemma DominatedBy.generator_descends {g : K} (h : DominatedBy R S) (hp : Principal R M)
    (hg : g ∈ extendSpan R M)
    (he : extendSpan S M = principalSpan S g) (hg0 : g ≠ 0) :
    extendSpan R M = principalSpan R g := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨d, hd, hdg⟩ := mem_principalSpan.mp (hx ▸ hg)
  have hxs : x ∈ principalSpan S g := by
    rw [← he, extendSpan_eq_principalSpan_of_le h.le hx]
    exact mem_principalSpan_self _ _
  obtain ⟨b, hb, hbg⟩ := mem_principalSpan.mp hxs
  have hb' : d * b = 1 := mul_right_cancel₀ hg0 (by rw [mul_assoc, hbg, hdg, one_mul])
  have hdu : UnitIn S d :=
    ⟨h.le hd, by rw [inv_eq_of_mul_eq_one_right hb']; exact hb,
      fun hd0 ↦ zero_ne_one (by rw [← hb', hd0, zero_mul])⟩
  have hbR : b ∈ R :=
    inv_eq_of_mul_eq_one_right hb' ▸ (h.reflects_units d hd hdu).inv_mem
  refine le_antisymm ?_ ((stable_extendSpan ..).principalSpan_le.mpr hg)
  rw [hx, (stable_principalSpan R g).principalSpan_le]
  exact mem_principalSpan.mpr ⟨b, hbR, hbg⟩

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.Denominators


-- >>> OAI.RingTheory.CommonField.Operations
section
/-!
# Products and sums of spans

Extension to a subalgebra preserves binary products and arbitrary sums. The
multiplicative identity in `Submodule k K` is the image of `k`, which extends to
the whole coefficient ring. The congruences `extendSpan_pow_congr` and
`extendSpan_prod_congr` account for this also at exponent zero and for empty products.
-/

section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F G : ι → Submodule k K} {n : ℕ}

/-! ### Multiplication -/

lemma extendSpan_mul_left (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A M * N :=
  (mul_assoc _ _ _).symm

lemma extendSpan_mul_right (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = M * extendSpan A N :=
  mul_left_comm _ _ _

lemma extendSpan_mul (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A M * extendSpan A N := by
  rw [← extendSpan_mul_left, ← extendSpan_mul_right, extendSpan_idem]

lemma extendSpan_pow (A : Subalgebra k K) (M : Submodule k K) (hn : n ≠ 0) :
    extendSpan A (M ^ n) = (extendSpan A M) ^ n := by
  rw [extendSpan, extendSpan, mul_pow, A.isIdempotentElem_toSubmodule.pow_eq hn]

lemma extendSpan_pow_extendSpan (A : Subalgebra k K) (M : Submodule k K) (n : ℕ) :
    extendSpan A ((extendSpan A M) ^ n) = extendSpan A (M ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← extendSpan_pow A M hn, extendSpan_idem]

lemma extendSpan_pow_mono (h : extendSpan A M ≤ extendSpan A N) (n : ℕ) :
    extendSpan A (M ^ n) ≤ extendSpan A (N ^ n) := by
  simpa only [extendSpan_pow_extendSpan] using extendSpan_mono A (pow_le_pow_left' h n)

lemma extendSpan_pow_congr (h : extendSpan A M = extendSpan A N) (n : ℕ) :
    extendSpan A (M ^ n) = extendSpan A (N ^ n) := by
  rw [← extendSpan_pow_extendSpan, h, extendSpan_pow_extendSpan]

lemma extendSpan_prod (A : Subalgebra k K) (F : ι → Submodule k K) (hu : u.Nonempty) :
    extendSpan A (∏ i ∈ u, F i) = ∏ i ∈ u, extendSpan A (F i) := by
  simp only [extendSpan, Finset.prod_mul_distrib, Finset.prod_const,
    A.isIdempotentElem_toSubmodule.pow_eq hu.card_pos.ne']

lemma extendSpan_prod_extendSpan (A : Subalgebra k K) (u : Finset ι) (F : ι → Submodule k K) :
    extendSpan A (∏ i ∈ u, extendSpan A (F i)) = extendSpan A (∏ i ∈ u, F i) := by
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp
  · rw [← extendSpan_prod A F hu, extendSpan_idem]

lemma extendSpan_prod_mono (h : ∀ i ∈ u, extendSpan A (F i) ≤ extendSpan A (G i)) :
    extendSpan A (∏ i ∈ u, F i) ≤ extendSpan A (∏ i ∈ u, G i) := by
  simpa only [extendSpan_prod_extendSpan] using extendSpan_mono A (Finset.prod_le_prod h)

lemma extendSpan_prod_congr (h : ∀ i ∈ u, extendSpan A (F i) = extendSpan A (G i)) :
    extendSpan A (∏ i ∈ u, F i) = extendSpan A (∏ i ∈ u, G i) := by
  rw [← extendSpan_prod_extendSpan, Finset.prod_congr rfl h, extendSpan_prod_extendSpan]

lemma prod_mem_prodSubmodule {z : ι → K} (h : ∀ i ∈ u, z i ∈ F i) :
    (∏ i ∈ u, z i) ∈ ∏ i ∈ u, F i := by
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.prod_span_singleton]
  exact Finset.prod_le_prod fun i hi => (Submodule.span_singleton_le_iff_mem _ _).mpr (h i hi)

lemma prod_mem_extendSpan {z : ι → K} (h : ∀ i ∈ u, z i ∈ extendSpan A (F i)) :
    (∏ i ∈ u, z i) ∈ extendSpan A (∏ i ∈ u, F i) := by
  rw [← extendSpan_prod_extendSpan]
  exact mem_extendSpan _ (prod_mem_prodSubmodule h)

lemma pow_mem_extendSpan (h : x ∈ extendSpan A M) (n : ℕ) : x ^ n ∈ extendSpan A (M ^ n) := by
  rw [← extendSpan_pow_extendSpan]
  exact mem_extendSpan _ (Submodule.pow_mem_pow _ h n)

lemma Stable.mul_left (h : Stable A M) (N : Submodule k K) : Stable A (M * N) := by
  rw [Stable, extendSpan_mul_left, h.eq]

lemma Stable.mul_right (h : Stable A M) (N : Submodule k K) : Stable A (N * M) := by
  rw [Stable, extendSpan_mul_right, h.eq]

lemma Stable.of_factor (h : Stable A M) (hd : M ∣ N) : Stable A N := by
  obtain ⟨_, rfl⟩ := hd
  exact h.mul_left _

lemma Stable.pow (h : Stable A M) (hn : n ≠ 0) : Stable A (M ^ n) := by
  rw [Stable, extendSpan_pow _ _ hn, h.eq]

lemma Stable.prod (hu : u.Nonempty) (h : ∀ i ∈ u, Stable A (F i)) :
    Stable A (∏ i ∈ u, F i) := by
  rw [Stable, extendSpan_prod _ _ hu]
  exact Finset.prod_congr rfl h

lemma Stable.mul_le (h : Stable A M) (hle : N ≤ A.toSubmodule) : M * N ≤ M :=
  Submodule.mul_le.mpr fun _ hx _ hy => h.mul_mem_right hx (hle hy)

lemma mul_le_toSubmodule (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    M * N ≤ A.toSubmodule :=
  (mul_le_mul' h le_rfl).trans ((stable_self _).mul_le h')

lemma one_le_toSubmodule (A : Subalgebra k K) : 1 ≤ A.toSubmodule :=
  Submodule.one_le.mpr (one_mem A)

lemma pow_le_toSubmodule (h : M ≤ A.toSubmodule) (n : ℕ) : M ^ n ≤ A.toSubmodule := by
  induction n with
  | zero => rw [pow_zero]; exact one_le_toSubmodule _
  | succ _ ih => rw [pow_succ]; exact mul_le_toSubmodule ih h

lemma prod_le_toSubmodule (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    (∏ i ∈ u, F i) ≤ A.toSubmodule :=
  Finset.prod_induction F (· ≤ A.toSubmodule) (fun _ _ => mul_le_toSubmodule) (one_le_toSubmodule A) h

lemma pow_le_extendSpan (h : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    M ^ n ≤ extendSpan A M := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact mul_le_mul' (pow_le_toSubmodule h a) le_rfl

lemma Stable.pow_le (h : Stable A M) (hle : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    M ^ n ≤ M :=
  (pow_le_extendSpan hle hn).trans_eq h.eq

/-! ### Sums -/

lemma extendSpan_sup (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M ⊔ N) = extendSpan A M ⊔ extendSpan A N :=
  Submodule.mul_sup _ _ _

lemma extendSpan_add (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M + N) = extendSpan A M + extendSpan A N :=
  mul_add _ _ _

lemma extendSpan_iSup {α : Sort*} (A : Subalgebra k K) (F : α → Submodule k K) :
    extendSpan A (⨆ i, F i) = ⨆ i, extendSpan A (F i) :=
  Submodule.mul_iSup _ _

lemma extendSpan_sum (A : Subalgebra k K) (u : Finset ι) (F : ι → Submodule k K) :
    extendSpan A (∑ i ∈ u, F i) = ∑ i ∈ u, extendSpan A (F i) :=
  Finset.mul_sum _ _ _

lemma stable_zero (A : Subalgebra k K) : Stable A 0 := extendSpan_zero A

lemma Stable.sup (h : Stable A M) (h' : Stable A N) : Stable A (M ⊔ N) := by
  rw [Stable, extendSpan_sup, h.eq, h'.eq]

lemma Stable.add (h : Stable A M) (h' : Stable A N) : Stable A (M + N) := h.sup h'

lemma Stable.iSup {α : Sort*} {F : α → Submodule k K} (h : ∀ i, Stable A (F i)) :
    Stable A (⨆ i, F i) := by
  rw [Stable, extendSpan_iSup]
  exact iSup_congr h

lemma Stable.sum (h : ∀ i ∈ u, Stable A (F i)) : Stable A (∑ i ∈ u, F i) := by
  rw [Stable, extendSpan_sum]
  exact Finset.sum_congr rfl h

/-! ### Quotients -/

lemma Stable.div (h : Stable A M) (N : Submodule k K) : Stable A (M / N) := by
  apply Stable.mk
  simp only [Submodule.mem_div_iff_forall_mul_mem]
  intro r hr x hx y hy
  rw [mul_assoc]
  exact h.mul_mem hr (hx _ hy)

lemma Stable.div_extendSpan (h : Stable A M) (N : Submodule k K) : M / extendSpan A N = M / N := by
  apply eq_of_forall_le_iff
  intro P
  rw [Submodule.le_div_iff_mul_le, ← extendSpan_mul_right, h.extendSpan_le,
    Submodule.le_div_iff_mul_le]

lemma extendSpan_div_le (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M / N) ≤ extendSpan A M / extendSpan A N := by
  rw [Submodule.le_div_iff_mul_le, ← extendSpan_mul]
  exact extendSpan_mono A (Submodule.le_div_iff_mul_le.mp le_rfl)

/-! ### Generators -/

lemma ringSpan_empty (A : Subalgebra k K) : ringSpan A ∅ = 0 := by
  rw [ringSpan, Submodule.span_empty]
  exact extendSpan_zero A

lemma ringSpan_union (A : Subalgebra k K) (s t : Set K) :
    ringSpan A (s ∪ t) = ringSpan A s ⊔ ringSpan A t := by
  rw [ringSpan, ringSpan, ringSpan, Submodule.span_union, extendSpan_sup]

lemma ringSpan_iUnion {α : Sort*} (A : Subalgebra k K) (s : α → Set K) :
    ringSpan A (⋃ i, s i) = ⨆ i, ringSpan A (s i) := by
  unfold ringSpan
  rw [Submodule.span_iUnion, extendSpan_iSup]

lemma ringSpan_mul (A : Subalgebra k K) (s t : Set K) :
    ringSpan A (s * t) = ringSpan A s * ringSpan A t := by
  rw [ringSpan, ringSpan, ringSpan, ← Submodule.span_mul_span, extendSpan_mul]

lemma principalSpan_mul (A : Subalgebra k K) (x y : K) :
    principalSpan A (x * y) = principalSpan A x * principalSpan A y := by
  rw [principalSpan, principalSpan, principalSpan, ← ringSpan_mul, Set.singleton_mul_singleton]

lemma extendSpan_span_singleton (A : Subalgebra k K) (x : K) :
    extendSpan A (k ∙ x) = principalSpan A x := rfl

lemma mul_principalSpan (h : extendSpan A M = principalSpan A x)
    (h' : extendSpan A N = principalSpan A y) :
    extendSpan A (M * N) = principalSpan A (x * y) := by
  rw [extendSpan_mul, h, h', principalSpan_mul]

lemma prod_principalSpan {z : ι → K} (h : ∀ i ∈ u, extendSpan A (F i) = principalSpan A (z i)) :
    extendSpan A (∏ i ∈ u, F i) = principalSpan A (∏ i ∈ u, z i) := by
  rw [← extendSpan_span_singleton, ← Submodule.prod_span_singleton]
  exact extendSpan_prod_congr h

lemma pow_principalSpan (h : extendSpan A M = principalSpan A x) (n : ℕ) :
    extendSpan A (M ^ n) = principalSpan A (x ^ n) := by
  rw [← extendSpan_span_singleton, ← Set.singleton_pow, ← Submodule.span_pow]
  exact extendSpan_pow_congr h n

lemma mem_principalSpan_mul : y ∈ principalSpan A x * M ↔ ∃ z ∈ extendSpan A M, x * z = y := by
  rw [← extendSpan_span_singleton, ← extendSpan_mul_left, extendSpan_mul_right,
    Submodule.mem_span_singleton_mul]

lemma mem_mul_principalSpan : y ∈ M * principalSpan A x ↔ ∃ z ∈ extendSpan A M, z * x = y := by
  rw [← extendSpan_span_singleton, ← extendSpan_mul_right, extendSpan_mul_left,
    Submodule.mem_mul_span_singleton]

lemma mul_mem_principalSpan_mul_iff (hx : x ≠ 0) :
    x * y ∈ principalSpan A x * M ↔ y ∈ extendSpan A M := by
  simp [mem_principalSpan_mul, hx]

lemma ringSpan_eq (A : Subalgebra k K) (s : Set K) :
    ringSpan A s = (Submodule.span A s).restrictScalars k := by
  let N : Submodule A K :=
    { (ringSpan A s).toAddSubmonoid with
      smul_mem' := fun r _ h => (stable_ringSpan A s).mul_mem r.prop h }
  apply le_antisymm
  · have h : Stable A ((Submodule.span A s).restrictScalars k) :=
      .mk fun r hr _ hx => (Submodule.span A s).smul_mem ⟨r, hr⟩ hx
    exact h.ringSpan_le.mpr fun _ hx => Submodule.subset_span hx
  · have h : Submodule.span A s ≤ N :=
      Submodule.span_le.mpr fun _ hx => mem_ringSpan A hx
    exact fun _ hx => h hx

lemma mem_ringSpan_iff : x ∈ ringSpan A s ↔ x ∈ Submodule.span A s := by
  rw [ringSpan_eq]
  rfl

lemma extendSpan_eq (A : Subalgebra k K) (M : Submodule k K) :
    extendSpan A M = (Submodule.span A (M : Set K)).restrictScalars k := by
  rw [← ringSpan_eq, ringSpan_coe]


lemma ringSpan_induction (hx : x ∈ ringSpan A s) {p : ∀ x, x ∈ ringSpan A s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (mem_ringSpan A hx))
    (zero : p 0 (zero_mem _))
    (add : ∀ x hx y hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (mul : ∀ x (hx : x ∈ A) y hy, p y hy → p (x * y) ((stable_ringSpan A s).mul_mem hx hy)) :
    p x hx :=
  Submodule.span_induction (p := fun x h => p x (mem_ringSpan_iff.mpr h)) mem zero
    (fun _ _ _ _ => add _ _ _ _) (fun a _ _ => mul _ a.prop _ _) (mem_ringSpan_iff.mp hx)

/-! ### Unit extensions -/

lemma unitSpan_one (A : Subalgebra k K) : UnitSpan A 1 :=
  extendSpan_one A

lemma unitSpan_self (A : Subalgebra k K) : UnitSpan A A.toSubmodule :=
  extendSpan_toSubmodule le_rfl

lemma unitSpan_extendSpan (h : A ≤ B) : UnitSpan B (extendSpan A M) ↔ UnitSpan B M := by
  rw [UnitSpan, UnitSpan, extendSpan_trans h]

lemma UnitSpan.ne_zero (h : UnitSpan A M) : M ≠ 0 := by
  rw [← extendSpan_ne_zero (A := A), h.eq]
  exact toSubmodule_ne_zero _

lemma UnitSpan.extend (h : UnitSpan A M) (hle : A ≤ B) : UnitSpan B M := by
  rw [UnitSpan, ← extendSpan_trans hle, h.eq, extendSpan_toSubmodule hle]

lemma UnitSpan.mono (h : UnitSpan A M) (hm : M ≤ N) (hn : N ≤ A.toSubmodule) : UnitSpan A N :=
  unitSpan_iff.mpr ⟨extendSpan_mono A hm h.one_mem, hn⟩

lemma UnitSpan.extendSpan_mul_cancel_left (h : UnitSpan A M) (N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A N := by
  rw [extendSpan_mul_left, h.eq]
  rfl

lemma UnitSpan.extendSpan_mul_cancel_right (h : UnitSpan A M) (N : Submodule k K) :
    extendSpan A (N * M) = extendSpan A N := by
  rw [mul_comm, h.extendSpan_mul_cancel_left]

lemma UnitSpan.mul (h : UnitSpan A M) (h' : UnitSpan A N) : UnitSpan A (M * N) := by
  rw [UnitSpan, h.extendSpan_mul_cancel_left, h'.eq]

lemma UnitSpan.pow (h : UnitSpan A M) (n : ℕ) : UnitSpan A (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact unitSpan_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma UnitSpan.prod (h : ∀ i ∈ u, UnitSpan A (F i)) : UnitSpan A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (UnitSpan A) (fun _ _ => UnitSpan.mul) (unitSpan_one _) h

lemma unitSpan_pow_iff (h : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    UnitSpan A (M ^ n) ↔ UnitSpan A M := by
  refine ⟨fun H => (unitSpan_extendSpan le_rfl).mp ?_, fun H => H.pow n⟩
  exact H.mono (pow_le_extendSpan h hn) (extendSpan_le_self.mpr h)

lemma unitSpan_mul_iff (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    UnitSpan A (M * N) ↔ UnitSpan A M ∧ UnitSpan A N := by
  constructor
  · intro H
    have h₁ : M * N ≤ extendSpan A M := by
      rw [mul_comm]
      exact mul_le_mul' h' le_rfl
    have h₂ : M * N ≤ extendSpan A N := mul_le_mul' h le_rfl
    exact ⟨(unitSpan_extendSpan le_rfl).mp (H.mono h₁ (extendSpan_le_self.mpr h)),
      (unitSpan_extendSpan le_rfl).mp (H.mono h₂ (extendSpan_le_self.mpr h'))⟩
  · exact fun H => H.1.mul H.2

lemma unitSpan_prod_iff (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    UnitSpan A (∏ i ∈ u, F i) ↔ ∀ i ∈ u, UnitSpan A (F i) := by
  classical
  refine ⟨?_, UnitSpan.prod⟩
  intro H i hi
  rw [← Finset.mul_prod_erase u F hi] at H
  have h' : ∏ j ∈ u.erase i, F j ≤ A.toSubmodule :=
    prod_le_toSubmodule fun j hj => h j (Finset.mem_of_mem_erase hj)
  exact ((unitSpan_mul_iff (h i hi) h').mp H).1

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.Operations


-- >>> OAI.RingTheory.CommonField.Ideal
section
/-!
# Ideals as subspaces of a field

For a subalgebra `A` of a field extension `K/k`, `ofIdeal` realizes each ideal
of `A` as a `k`-subspace of `K`. If `M ≤ A.toSubmodule`, then
`ofIdeal (ideal A M) = extendSpan A M`. This correspondence transports
generating sets, products and extensions of ideals along subalgebra inclusions.
-/

section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {I J : Ideal A} {n : ℕ}

/-! ### Comparisons -/

lemma Stable.ofIdeal_ideal_eq (h : Stable A M) (hle : M ≤ A.toSubmodule) :
    ofIdeal (ideal A M) = M :=
  (ofIdeal_ideal hle).trans h.eq

lemma ofIdeal_injective : Function.Injective (ofIdeal (A := A)) :=
  Function.LeftInverse.injective ideal_ofIdeal

lemma ofIdeal_inj : ofIdeal I = ofIdeal J ↔ I = J :=
  ofIdeal_injective.eq_iff

lemma ofIdeal_mono (h : I ≤ J) : ofIdeal I ≤ ofIdeal J :=
  Submodule.map_mono h

lemma ofIdeal_le_ofIdeal : ofIdeal I ≤ ofIdeal J ↔ I ≤ J :=
  ⟨fun h _ hx => coe_mem_ofIdeal.mp (h (coe_mem_ofIdeal.mpr hx)), ofIdeal_mono⟩

lemma ideal_mono (A : Subalgebra k K) (h : M ≤ N) : ideal A M ≤ ideal A N :=
  fun _ hx => mem_ideal.mpr (extendSpan_mono A h (mem_ideal.mp hx))

lemma ideal_congr (h : extendSpan A M = extendSpan A N) : ideal A M = ideal A N := by
  ext
  rw [mem_ideal, mem_ideal, h]

lemma ideal_extendSpan (h : A ≤ B) (M : Submodule k K) : ideal B (extendSpan A M) = ideal B M :=
  ideal_congr (extendSpan_trans h _)

lemma ideal_eq_iff (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A M = ideal A N ↔ extendSpan A M = extendSpan A N := by
  rw [← ofIdeal_inj, ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_eq (h : M ≤ A.toSubmodule) :
    ideal A M = I ↔ extendSpan A M = ofIdeal I := by
  rw [← ofIdeal_inj, ofIdeal_ideal h]

lemma le_ideal : I ≤ ideal A M ↔ ofIdeal I ≤ extendSpan A M := by
  constructor
  · intro h x hx
    obtain ⟨_, hy, rfl⟩ := mem_ofIdeal.mp hx
    exact mem_ideal.mp (h hy)
  · exact fun h _ hx => mem_ideal.mpr (h (coe_mem_ofIdeal.mpr hx))

lemma ideal_le (h : M ≤ A.toSubmodule) : ideal A M ≤ I ↔ M ≤ ofIdeal I := by
  rw [← ofIdeal_le_ofIdeal, ofIdeal_ideal h, (stable_ofIdeal I).extendSpan_le]

lemma ideal_le_ideal (h : M ≤ A.toSubmodule) :
    ideal A M ≤ ideal A N ↔ extendSpan A M ≤ extendSpan A N := by
  rw [le_ideal, ofIdeal_ideal h]

lemma ofIdeal_bot (A : Subalgebra k K) : ofIdeal (⊥ : Ideal A) = 0 := by
  ext
  simp [mem_ofIdeal, eq_comm]

lemma ofIdeal_eq_zero : ofIdeal I = 0 ↔ I = ⊥ := by
  rw [← ofIdeal_bot A, ofIdeal_inj]

lemma ofIdeal_ne_zero : ofIdeal I ≠ 0 ↔ I ≠ ⊥ := ofIdeal_eq_zero.not

lemma ideal_eq_bot (h : M ≤ A.toSubmodule) : ideal A M = ⊥ ↔ M = 0 := by
  rw [ideal_eq h, ofIdeal_bot, extendSpan_eq_zero]

lemma ideal_ne_bot (h : M ≤ A.toSubmodule) : ideal A M ≠ ⊥ ↔ M ≠ 0 :=
  (ideal_eq_bot h).not

lemma ofIdeal_top (A : Subalgebra k K) : ofIdeal (⊤ : Ideal A) = A.toSubmodule := by
  apply le_antisymm (ofIdeal_le _)
  exact fun x hx => mem_ofIdeal.mpr ⟨⟨x, hx⟩, trivial, rfl⟩

lemma ideal_eq_top (h : M ≤ A.toSubmodule) : ideal A M = ⊤ ↔ UnitSpan A M := by
  rw [ideal_eq h, ofIdeal_top, UnitSpan]

lemma unitSpan_ofIdeal : UnitSpan A (ofIdeal I) ↔ I = ⊤ := by
  rw [← ideal_eq_top (ofIdeal_le I), ideal_ofIdeal]

/-! ### Operations -/

lemma ofIdeal_sup (I J : Ideal A) : ofIdeal (I ⊔ J) = ofIdeal I ⊔ ofIdeal J := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_sup, Submodule.map_sup]

lemma ofIdeal_iSup {ι : Sort*} (I : ι → Ideal A) :
    ofIdeal (⨆ i, I i) = ⨆ i, ofIdeal (I i) := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_iSup, Submodule.map_iSup]

lemma ideal_sup (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A (M ⊔ N) = ideal A M ⊔ ideal A N := by
  rw [ideal_eq (sup_le h h'), extendSpan_sup, ofIdeal_sup, ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_iSup {ι : Sort*} {F : ι → Submodule k K} (h : ∀ i, F i ≤ A.toSubmodule) :
    ideal A (⨆ i, F i) = ⨆ i, ideal A (F i) := by
  rw [ideal_eq (iSup_le h), extendSpan_iSup, ofIdeal_iSup]
  exact iSup_congr fun i => (ofIdeal_ideal (h i)).symm

lemma ofIdeal_mul (I J : Ideal A) : ofIdeal (I * J) = ofIdeal I * ofIdeal J := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_mul, Submodule.map_mul]

lemma ideal_mul (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A (M * N) = ideal A M * ideal A N := by
  rw [ideal_eq (mul_le_toSubmodule h h'), extendSpan_mul, ofIdeal_mul,
    ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_one (A : Subalgebra k K) : ideal A 1 = 1 :=
  ((ideal_eq_top (one_le_toSubmodule A)).mpr (unitSpan_one A)).trans Ideal.one_eq_top.symm

lemma ideal_pow (h : M ≤ A.toSubmodule) (n : ℕ) :
    ideal A (M ^ n) = ideal A M ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ideal_one]
  | succ _ ih => rw [pow_succ, ideal_mul (pow_le_toSubmodule h _) h, ih, pow_succ]

/-- This power formula also holds at exponent zero because the right side
extends the scalar line to the whole coefficient ring. -/
lemma ofIdeal_pow_eq_extendSpan (I : Ideal A) (n : ℕ) :
    ofIdeal (I ^ n) = extendSpan A (ofIdeal I ^ n) := by
  rw [← ideal_ofIdeal I, ← ideal_pow (ofIdeal_le I),
    ofIdeal_ideal (pow_le_toSubmodule (ofIdeal_le I) n), ideal_ofIdeal]

lemma ofIdeal_pow (I : Ideal A) (hn : n ≠ 0) : ofIdeal (I ^ n) = ofIdeal I ^ n := by
  rw [ofIdeal_pow_eq_extendSpan, ((stable_ofIdeal I).pow hn).eq]

lemma Stable.mem_ideal_pow (h : Stable A M) (hle : M ≤ A.toSubmodule)
    (hn : n ≠ 0) {x : A} :
    x ∈ ideal A M ^ n ↔ (x : K) ∈ M ^ n := by
  rw [← ideal_pow hle, mem_ideal, (h.pow hn).eq]

lemma ideal_prod {ι : Type*} {u : Finset ι} {F : ι → Submodule k K}
    (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    ideal A (∏ i ∈ u, F i) = ∏ i ∈ u, ideal A (F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ideal_one]
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ideal_mul h.1 (prod_le_toSubmodule h.2), ih h.2]

/-! ### Generators -/

lemma ofIdeal_span (s : Set A) :
    ofIdeal (Ideal.span s) = ringSpan A ((↑) '' s : Set K) := by
  apply le_antisymm
  · rw [← (stable_ringSpan ..).eq, ← le_ideal, Ideal.span_le]
    exact fun x hx => mem_ideal.mpr (mem_extendSpan _ (mem_ringSpan _ ⟨x, hx, rfl⟩))
  · rw [(stable_ofIdeal _).ringSpan_le]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ofIdeal.mpr ⟨x, Ideal.subset_span hx, rfl⟩

lemma ofIdeal_span_singleton (x : A) :
    ofIdeal (Ideal.span {x}) = principalSpan A x := by
  rw [ofIdeal_span, Set.image_singleton, principalSpan]

lemma ideal_eq_span_iff (h : M ≤ A.toSubmodule) (s : Set A) :
    ideal A M = Ideal.span s ↔ extendSpan A M = ringSpan A ((↑) '' s : Set K) := by
  rw [ideal_eq h, ofIdeal_span]

lemma ideal_eq_span_singleton_iff (h : M ≤ A.toSubmodule) (x : A) :
    ideal A M = Ideal.span {x} ↔ extendSpan A M = principalSpan A x := by
  rw [ideal_eq h, ofIdeal_span_singleton]

lemma ideal_ringSpan (h : s ⊆ A) :
    ideal A (ringSpan A s) = Ideal.span ((↑) ⁻¹' s) := by
  have le : ringSpan A s ≤ A.toSubmodule := (stable_self A).ringSpan_le.mpr h
  have e : ((↑) '' ((↑) ⁻¹' s : Set A) : Set K) = s := by
    apply Set.Subset.antisymm (Set.image_preimage_subset ..)
    exact fun x hx => ⟨⟨x, h hx⟩, hx, rfl⟩
  rw [ideal_eq_span_iff le, e, (stable_ringSpan ..).eq]

lemma ideal_eq_span (h : M ≤ A.toSubmodule) :
    ideal A M = Ideal.span {x : A | (x : K) ∈ M} := by
  change ideal A M = Ideal.span ((↑) ⁻¹' (M : Set K))
  simpa only [ringSpan_coe, ideal_extendSpan le_rfl] using ideal_ringSpan (A := A) (s := M) h

lemma ideal_principalSpan (x : A) : ideal A (principalSpan A x) = Ideal.span {x} := by
  rw [← ofIdeal_span_singleton, ideal_ofIdeal]

lemma ideal_isPrincipal_iff (h : M ≤ A.toSubmodule) :
    (ideal A M).IsPrincipal ↔ Principal A M := by
  rw [Submodule.isPrincipal_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (ideal_eq_span_singleton_iff h x).mp hx⟩
  · rintro ⟨x, hx⟩
    have hx' : x ∈ A := extendSpan_le_self.mpr h (extendSpan_eq_principalSpan.mp hx).1
    exact ⟨⟨x, hx'⟩, (ideal_eq_span_singleton_iff h ⟨x, hx'⟩).mpr hx⟩

lemma principal_ofIdeal : Principal A (ofIdeal I) ↔ I.IsPrincipal := by
  rw [← ideal_isPrincipal_iff (ofIdeal_le I), ideal_ofIdeal]

/-! ### Inclusions -/

lemma coe_ofIdeal (I : Ideal A) : (ofIdeal I : Set K) = (↑) '' (I : Set A) :=
  Set.ext fun _ => mem_ofIdeal

lemma ofIdeal_map_eq {R : Type*} [CommRing R] {F : Type*} [FunLike F R B]
    [RingHomClass F R B] (f : F) (I : Ideal R) :
    ofIdeal (I.map f) = ringSpan B ((fun r => (f r : K)) '' (I : Set R)) := by
  rw [← Set.image_image (g := ((↑) : B → K)), ← ofIdeal_span]
  rfl

lemma ofIdeal_map (h : A ≤ B) (I : Ideal A) :
    ofIdeal (I.map (Subalgebra.inclusion h)) = extendSpan B (ofIdeal I) := by
  rw [ofIdeal_map_eq, ← ringSpan_coe, coe_ofIdeal]
  rfl

lemma ideal_ofIdeal_of_le (h : A ≤ B) (I : Ideal A) :
    ideal B (ofIdeal I) = I.map (Subalgebra.inclusion h) := by
  rw [← ideal_extendSpan (le_refl B), ← ofIdeal_map h, ideal_ofIdeal]

lemma map_ideal (h : A ≤ B) (hM : M ≤ A.toSubmodule) :
    (ideal A M).map (Subalgebra.inclusion h) = ideal B M := by
  rw [← ideal_ofIdeal_of_le, ofIdeal_ideal hM, ideal_extendSpan h]

end OAI.RingTheory.CommonField
end
-- <<< OAI.RingTheory.CommonField.Ideal


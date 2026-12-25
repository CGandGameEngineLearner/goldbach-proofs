import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Taylor/Index.lean -/
/-!
# Taylor packet indices

The Taylor packet index type records monomials within a weighted cutoff.
It is a direct analogue of a subtype; the dedicated structure allows an
unambiguous `Fintype` instance.
-/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor

variable {σ : Type*} (w : σ → ℕ) (n : ℕ)

/-- Monomial indices of weight ≤ n. -/
structure idx where
  val : σ →₀ ℕ
  property : val.weight w ≤ n

namespace idx

theorem ext {w : σ → ℕ} {n : ℕ} {a b : idx w n} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl

/-- Identify with the corresponding subtype. -/
def equivSubtype : idx w n ≃ {d : σ →₀ ℕ // d.weight w ≤ n} where
  toFun a := ⟨a.val, a.property⟩
  invFun d := ⟨d.val, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {w n}

instance : CoeOut (idx w n) (σ →₀ ℕ) := ⟨val⟩

theorem val_injective : Function.Injective (val : idx w n → _) :=
  fun _ _ h ↦ ext h

@[simp]
theorem val_inj {a b : idx w n} : a.val = b.val ↔ a = b :=
  val_injective.eq_iff

@[simp]
theorem weight_le (a : idx w n) : a.val.weight w ≤ n :=
  a.property

instance [DecidableEq σ] : DecidableEq (idx w n) :=
  fun _ _ ↦ decidable_of_iff _ val_inj

instance : Zero (idx w n) := ⟨⟨0, by simp⟩⟩

@[simp]
theorem val_zero : (0 : idx w n).val = 0 := rfl

@[simp]
theorem val_eq_zero (a : idx w n) : a.val = 0 ↔ a = 0 := val_inj (a := a) (b := 0)

instance : Inhabited (idx w n) := ⟨0⟩

theorem finite [Finite σ] (hw : ∀ i, 0 < w i) : Finite (idx w n) := by
  haveI : Finite {d : σ →₀ ℕ // d.weight w ≤ n} :=
    Finsupp.finite_of_nat_weight_le w (fun i ↦ (hw i).ne') n
  exact Finite.of_equiv _ (equivSubtype w n).symm

instance [Finite σ] [h : Fact (∀ i, 0 < w i)] : Fintype (idx w n) :=
  @Fintype.ofFinite _ (finite h.out)

end idx

section

variable {w}

theorem degree_le_weight (hw : ∀ i, 0 < w i) (d : σ →₀ ℕ) :
    d.degree ≤ d.weight w := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hw i)

end

/-- Standard weights: 1 in the curve direction `z`, `e` in other directions. -/
def weights (z : σ) (e : ℕ) : σ → ℕ :=
  by classical exact fun i ↦ if i = z then 1 else e

section

variable (z : σ) (e : ℕ)

@[simp]
theorem weights_self : weights z e z = 1 := by
  simp [weights]

variable {z} in
theorem weights_of_ne {i : σ} (hi : i ≠ z) : weights z e i = e := by
  simp [weights, hi]

theorem weights_apply [DecidableEq σ] (i : σ) :
    weights z e i = if i = z then 1 else e := by
  split
  · subst i; exact weights_self z e
  · exact weights_of_ne _ ‹_›

theorem weights_pos {e : ℕ} (he : 0 < e) (i : σ) : 0 < weights z e i := by
  classical
  rw [weights_apply]
  split
  · exact Nat.zero_lt_one
  · exact he

instance [NeZero e] : Fact (∀ i, 0 < weights z e i) :=
  ⟨weights_pos z (NeZero.pos e)⟩

end

instance : Fact (∀ i, 0 < (1 : σ → ℕ) i) :=
  ⟨fun _ ↦ Nat.zero_lt_one⟩

end Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Taylor/Core.lean -/
/-!
# Weighted Taylor rings

For any weight function `w : σ → ℕ`, bound `n : ℕ` (**inclusive**) and
commutative ring `R`, `Taylor w n R` is the algebra of power series truncated
to weight at most `n`. In our applications `σ` is finite and weights are
positive, so only finitely many coefficients survive. The truncation map
is `Taylor.cut w n` (a surjective algebra homomorphism).

This file constructs the ring; most of the API lives in `Taylor.Basic`.
-/

universe u v

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

variable {σ : Type u} (w : σ → ℕ) (n : ℕ) (R : Type v) [CommRing R]

namespace Taylor

-- Implementation: any ring with a surjection satisfying this kernel
-- condition. Downstream defeq doesn't need to see the quotient construction.
private structure Core where
  T : Type (max u v)
  [ring : CommRing T]
  mkHom : MvPowerSeries σ R →+* T
  surj : Function.Surjective mkHom
  ker : ∀ f, mkHom f = 0 ↔ ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = 0

private def ideal : Ideal (MvPowerSeries σ R) :=
  { carrier := {f | ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = 0},
    zero_mem' := fun d _ ↦ map_zero _, add_mem' := fun hf hg d h => by rw [map_add, hf d h, hg d h, add_zero],
    smul_mem' := fun f _ hg d h => by
      classical
      rw [smul_eq_mul, MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      have hab' : a + b = d := Finset.mem_antidiagonal.mp hab
      have hb : b.weight w ≤ n :=
        le_trans (by rw [← hab', map_add]; exact Nat.le_add_left ..) h
      exact mul_eq_zero_of_right _ (hg _ hb) }

private theorem core_nonempty : Nonempty (Core w n R) :=
  ⟨{ T := MvPowerSeries σ R ⧸ ideal w n R
     mkHom := Ideal.Quotient.mk _
     surj := Ideal.Quotient.mk_surjective
     ker := fun _ ↦ Ideal.Quotient.eq_zero_iff_mem }⟩

private def core : Core w n R := Classical.choice (core_nonempty w n R)

end Taylor

section

/-- Power series truncated to weight at most `n`. -/
def Taylor : Type (max u v) := (Taylor.core w n R).T

namespace Taylor

variable {w n R}

namespace Impl

def rawRing : CommRing (Taylor w n R) := (core w n R).ring

local instance {σ : Type u} {w : σ → ℕ} {n : ℕ} {R : Type v} [CommRing R] : CommRing (Taylor w n R) := rawRing

private def rawCut : MvPowerSeries σ R →+* Taylor w n R := (core w n R).mkHom

def rawC : R →+* Taylor w n R := rawCut.comp MvPowerSeries.C

-- Fix ℕ/ℤ algebra diamonds: align casts and scalar actions definitionally.
abbrev patch {A : Type*} [CommRing A] (f : R →+* A) : CommRing A where
  __ := (inferInstance : CommRing A)
  nsmul m x := f m * x
  zsmul m x := f m * x
  natCast m := f m
  intCast m := f m
  nsmul_zero x := show f (↑(0 : ℕ)) * x = 0 by simp
  nsmul_succ m x := show f ↑(m + 1) * x = f ↑m * x + x by simp [add_mul]
  zsmul_zero' x := show f (↑(0 : ℤ)) * x = 0 by simp
  zsmul_succ' m x := show f (↑(m.succ : ℤ)) * x = f (↑(m : ℤ)) * x + x by simp [add_mul]
  zsmul_neg' m x := show f (↑(Int.negSucc m)) * x = -(f (↑(m.succ : ℤ)) * x) by simp [add_mul]
  natCast_zero := show f (↑(0 : ℕ)) = 0 by simp
  natCast_succ m := show f ↑(m + 1) = f ↑m + 1 by simp
  intCast_ofNat m := show f (↑(m : ℤ)) = f ↑m by simp
  intCast_negSucc m := show f (↑(Int.negSucc m)) = -f ↑(m + 1) by simp

end Impl

instance : CommRing (Taylor w n R) :=
  letI : CommRing (Taylor w n R) := Impl.rawRing
  Impl.patch (Impl.rawC (R := R))

/-- Constants. -/
def C : R →+* Taylor w n R := { Impl.rawC with }

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

instance [Algebra A R] : Algebra A (Taylor w n R) :=
  (C.comp (algebraMap A R)).toAlgebra

theorem C_eq_algebraMap : C = algebraMap R (Taylor w n R) := rfl

theorem algebraMap_apply [Algebra A R] (a : A) :
    algebraMap A (Taylor w n R) a = C (algebraMap A R a) := rfl

instance [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R] :
    IsScalarTower A B (Taylor w n R) :=
  .of_algebraMap_eq fun a ↦ congrArg C (IsScalarTower.algebraMap_apply A B R a)

variable (w n)

/-- Truncate a series to the weighted Taylor ring. -/
def cut : MvPowerSeries σ R →ₐ[R] Taylor w n R where
  toRingHom := { Impl.rawCut with }
  commutes' _ := rfl

theorem cut_surjective : Function.Surjective (cut (R := R) w n) :=
  (core w n R).surj

theorem cut_eq_zero_iff (f : MvPowerSeries σ R) :
    cut w n f = 0 ↔ ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = 0 :=
  (core w n R).ker f

theorem cut_eq_cut_iff (f g : MvPowerSeries σ R) :
    cut w n f = cut w n g ↔ ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = g.coeff d := by
  rw [← sub_eq_zero, ← map_sub, cut_eq_zero_iff]
  simp only [map_sub, sub_eq_zero]

@[simp]
theorem cut_C (r : R) : cut w n (MvPowerSeries.C r) = C r :=
  (cut w n).commutes r

variable {w n}

/-- To prove something about a Taylor element, assume it is `cut w n f`. -/
theorem induction_on {motive : Taylor w n R → Prop} (x : Taylor w n R)
    (cut : ∀ f, motive (cut w n f)) : motive x := by
  obtain ⟨f, rfl⟩ := cut_surjective w n x
  exact cut f

end Taylor

end

end Conjectures.Bsd.ShaAvCoarseV1.SAV
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Taylor/Coeff.lean -/
/-!
# Coefficients in weighted Taylor rings

`Taylor.coeff d` extracts a coefficient; `Taylor.equiv` says these identify
the module with a product of copies of the coefficient ring indexed by
`Taylor.idx`. Also constants, variables and monomials.

The API and naming here and in `Taylor.Basic` intentionally follow the
mathlib `MvPowerSeries` API (in particular `Mathlib.RingTheory.MvPowerSeries.Basic`
by Johan Commelin and Kenny Lau, Copyright (c) 2019 Johan Commelin,
Apache 2.0) where applicable; i.e. some lemma names and statements
are adapted for these new rings.
-/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor

open Function

variable {σ : Type*} {w : σ → ℕ} {n : ℕ} {R : Type*} [CommRing R]

section Coeff

private def coeffAux (d : σ →₀ ℕ) (x : Taylor w n R) : R :=
  if d.weight w ≤ n then MvPowerSeries.coeff d (cut_surjective w n x).choose else 0

private theorem coeffAux_cut (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeffAux d (cut w n f) = if d.weight w ≤ n then f.coeff d else 0 := by
  unfold coeffAux
  split
  · exact (cut_eq_cut_iff w n ..).mp (cut_surjective w n _).choose_spec d ‹_›
  · rfl

/-- Coefficient, extended by zero outside the packet. -/
def coeff (d : σ →₀ ℕ) : Taylor w n R →ₗ[R] R where
  toFun := coeffAux d
  map_add' x y := by
    induction x using induction_on
    induction y using induction_on
    rw [← map_add, coeffAux_cut, coeffAux_cut, coeffAux_cut]
    split
    · rw [map_add]
    · rw [add_zero]
  map_smul' c x := by
    induction x using induction_on
    rw [← map_smul, coeffAux_cut, coeffAux_cut, RingHom.id_apply]
    split
    · rw [map_smul]
    · rw [smul_zero]

variable {d : σ →₀ ℕ}

theorem coeff_cut_eq_ite (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (cut w n f) = if d.weight w ≤ n then f.coeff d else 0 :=
  coeffAux_cut d f

@[simp]
theorem coeff_cut (hd : d.weight w ≤ n) (f : MvPowerSeries σ R) :
    coeff d (cut w n f) = f.coeff d := by
  rw [coeff_cut_eq_ite, if_pos hd]

theorem coeff_eq_zero (hd : n < d.weight w) (x : Taylor w n R) : x.coeff d = 0 := by
  induction x using induction_on
  rw [coeff_cut_eq_ite, if_neg (not_le.mpr hd)]

theorem ext {x y : Taylor w n R} (h : ∀ d : σ →₀ ℕ, d.weight w ≤ n → x.coeff d = y.coeff d) :
    x = y := by
  induction x using induction_on
  induction y using induction_on
  rw [cut_eq_cut_iff]
  exact fun d hd ↦ (coeff_cut hd _).symm.trans ((h d hd).trans (coeff_cut hd _))

theorem coeff_mul [DecidableEq σ] (hd : d.weight w ≤ n) (x y : Taylor w n R) :
    coeff d (x * y) =
      ∑ p ∈ Finset.antidiagonal d, x.coeff p.1 * y.coeff p.2 := by
  induction x using induction_on
  induction y using induction_on
  rw [← map_mul, coeff_cut hd, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, map_add] at hd
  rw [coeff_cut (le_trans (Nat.le_add_right ..) hd), coeff_cut (le_trans (Nat.le_add_left ..) hd)]

theorem coeff_smul {A : Type*} [CommSemiring A] [Algebra A R] (d : σ →₀ ℕ)
    (a : A) (x : Taylor w n R) :
    coeff d (a • x) = a • x.coeff d :=
  (coeff d).map_smul_of_tower a x

end Coeff

section Equiv

/-- Zero-extended series. -/
def toSeries : Taylor w n R →ₗ[R] MvPowerSeries σ R where
  toFun x d := x.coeff d
  map_add' x y := MvPowerSeries.ext fun _ ↦ map_add (coeff _) x y
  map_smul' r x := MvPowerSeries.ext fun _ ↦ map_smul (coeff _) r x

@[simp]
theorem coeff_toSeries (d : σ →₀ ℕ) (x : Taylor w n R) :
    MvPowerSeries.coeff d x.toSeries = x.coeff d := by
  exact Eq.refl _

@[simp]
theorem cut_toSeries (x : Taylor w n R) : cut w n x.toSeries = x := by
  apply Taylor.ext; intro d hd; rw [coeff_cut hd, coeff_toSeries]

theorem toSeries_injective : Injective (toSeries (w := w) (n := n) (R := R)) :=
  LeftInverse.injective cut_toSeries

variable (w n R)

/-- Coefficients identify the Taylor module with a product. -/
def equiv : Taylor w n R ≃ₗ[R] (idx w n → R) :=
  LinearEquiv.ofBijective (LinearMap.pi (fun d : idx w n ↦ coeff d)) (by
    constructor
    · exact fun _ _ h ↦ ext fun d hd ↦ congrFun h ⟨d, hd⟩
    · intro v
      let f : MvPowerSeries σ R := fun d ↦ if h : d.weight w ≤ n then v ⟨d, h⟩ else 0
      refine ⟨cut w n f, funext fun d ↦ ?_⟩
      change coeff d (cut w n f) = v d
      rw [coeff_cut d.property]
      exact dif_pos d.property)

variable {w n R}

@[simp]
theorem equiv_apply (x : Taylor w n R) (d : idx w n) :
    equiv w n R x d = coeff d x := by
  exact Eq.refl _

theorem coeff_equiv_symm_apply {d : σ →₀ ℕ} (hd : d.weight w ≤ n) (v : idx w n → R) :
    coeff d ((equiv w n R).symm v) = v ⟨d, hd⟩ := by
  simpa only [equiv_apply] using congrFun ((equiv w n R).apply_symm_apply v) ⟨d, hd⟩

end Equiv

section ConstantCoeff

theorem coeff_zero_C (r : R) : coeff 0 (C r : Taylor w n R) = r := by
  rw [← cut_C, coeff_cut (by simp), MvPowerSeries.coeff_zero_C]

theorem coeff_C [DecidableEq σ] (d : σ →₀ ℕ) (r : R) :
    coeff d (C r : Taylor w n R) = if d = 0 then r else 0 := by
  split
  next h => rw [h, coeff_zero_C]
  next h => rw [← cut_C, coeff_cut_eq_ite, MvPowerSeries.coeff_C, if_neg h, ite_self]

theorem coeff_one [DecidableEq σ] (d : σ →₀ ℕ) :
    coeff d (1 : Taylor w n R) = if d = 0 then 1 else 0 := by
  rw [← map_one (C (R := R)), coeff_C]

theorem coeff_C_mul (d : σ →₀ ℕ) (r : R) (x : Taylor w n R) :
    coeff d (C r * x) = r * x.coeff d := by
  rw [C_eq_algebraMap, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem coeff_mul_C (d : σ →₀ ℕ) (x : Taylor w n R) (r : R) :
    coeff d (x * C r) = x.coeff d * r := by
  rw [mul_comm, coeff_C_mul, mul_comm]

/-- Augmentation. -/
def constantCoeff : Taylor w n R →ₐ[R] R where
  toFun x := x.coeff 0
  map_one' := by classical simp [coeff_one]
  map_mul' x y := by classical simp [coeff_mul (by simp : (0 : σ →₀ ℕ).weight w ≤ n)]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' := coeff_zero_C

@[simp]
theorem coeff_zero_eq_constantCoeff (x : Taylor w n R) :
    x.coeff 0 = x.constantCoeff := by exact Eq.refl _

@[simp]
theorem constantCoeff_cut (f : MvPowerSeries σ R) :
    constantCoeff (cut w n f) = f.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff, coeff_cut (by simp),
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem constantCoeff_toSeries (x : Taylor w n R) :
    MvPowerSeries.constantCoeff x.toSeries = x.constantCoeff := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toSeries,
    coeff_zero_eq_constantCoeff]

@[simp]
theorem constantCoeff_C (r : R) : constantCoeff (C r : Taylor w n R) = r :=
  coeff_zero_C r

theorem C_injective : Injective (C (w := w) (n := n) (R := R)) :=
  LeftInverse.injective constantCoeff_C

theorem constantCoeff_surjective : Surjective (constantCoeff (w := w) (n := n) (R := R)) :=
  RightInverse.surjective constantCoeff_C

instance [Nontrivial R] : Nontrivial (Taylor w n R) :=
  C_injective.nontrivial

end ConstantCoeff

section Monomial

/-- A monomial (zero above the weight cutoff). -/
def monomial (d : σ →₀ ℕ) : R →ₗ[R] Taylor w n R :=
  (cut w n).toLinearMap.comp (MvPowerSeries.monomial d)

@[simp]
theorem cut_monomial (d : σ →₀ ℕ) (r : R) :
    cut w n (MvPowerSeries.monomial d r) = monomial d r := by exact Eq.refl _

@[simp]
theorem monomial_zero (r : R) : monomial 0 r = (C r : Taylor w n R) := by
  rw [← cut_monomial, MvPowerSeries.monomial_zero_eq_C_apply, cut_C]

theorem monomial_mul_monomial (d e : σ →₀ ℕ) (r s : R) :
    monomial d r * monomial e s = (monomial (d + e) (r * s) : Taylor w n R) := by
  rw [← cut_monomial, ← cut_monomial, ← map_mul, MvPowerSeries.monomial_mul_monomial, cut_monomial]

theorem coeff_monomial [DecidableEq σ] {d : σ →₀ ℕ} (hd : d.weight w ≤ n)
    (e : σ →₀ ℕ) (r : R) :
    coeff d (monomial e r : Taylor w n R) = if d = e then r else 0 := by
  rw [← cut_monomial, coeff_cut hd, MvPowerSeries.coeff_monomial]

theorem monomial_eq_zero {d : σ →₀ ℕ} (hd : n < d.weight w) (r : R) :
    (monomial d r : Taylor w n R) = 0 := by
  classical
  apply Taylor.ext; intro e he
  rw [coeff_monomial he, map_zero, if_neg]
  intro h
  exact hd.not_ge (h ▸ he)

theorem sum_monomial_eq [Fintype (idx w n)] (x : Taylor w n R) :
    ∑ a : idx w n, monomial a (x.coeff a) = x := by
  classical
  apply Taylor.ext; intro d hd
  rw [map_sum, Finset.sum_eq_single (⟨d, hd⟩ : idx w n)]
  · rw [coeff_monomial hd, if_pos rfl]
  · intro b _ hb
    rw [coeff_monomial hd, if_neg (fun h ↦ hb (idx.ext h.symm))]
  · simp

/-- Variable (zero if its weight exceeds `n`). -/
def X (i : σ) : Taylor w n R := cut w n (MvPowerSeries.X i)

@[simp]
theorem cut_X (i : σ) : cut w n (MvPowerSeries.X i) = (X i : Taylor w n R) := by
  exact Eq.refl _

theorem X_eq (i : σ) : (X i : Taylor w n R) = monomial (Finsupp.single i 1) 1 := by
  rw [← cut_X, MvPowerSeries.X_def, cut_monomial]

theorem X_pow_eq (i : σ) (m : ℕ) :
    (X i : Taylor w n R) ^ m = monomial (Finsupp.single i m) 1 := by
  rw [← cut_X, ← map_pow, MvPowerSeries.X_pow_eq, cut_monomial]

theorem coeff_X [DecidableEq σ] {d : σ →₀ ℕ} (hd : d.weight w ≤ n) (i : σ) :
    coeff d (X i : Taylor w n R) = if d = Finsupp.single i 1 then 1 else 0 := by
  rw [X_eq, coeff_monomial hd]

@[simp]
theorem constantCoeff_X (i : σ) : constantCoeff (X i : Taylor w n R) = 0 := by
  rw [← cut_X, constantCoeff_cut, MvPowerSeries.constantCoeff_X]

theorem monomial_eq (d : σ →₀ ℕ) (r : R) :
    (monomial d r : Taylor w n R) = C r * d.prod fun i m ↦ X i ^ m := by
  rw [← cut_monomial, MvPowerSeries.monomial_eq', map_mul, cut_C, map_finsuppProd]
  simp only [map_pow, cut_X]

end Monomial

end Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Taylor/Basic.lean -/
/-!
# Basic operations on weighted Taylor rings

This module collects the basic API (`Core`, `Index`, `Coeff`) and adds
units/locality, change of coefficients (`map`), and projection to smaller
packets (`restrict`). The rings allow zero weights, but positive weights are
required for nilpotence results. As in `Coeff`, part of this API follows
`Mathlib.RingTheory.MvPowerSeries.Basic` (by Johan Commelin and Kenny Lau,
Copyright (c) 2019 Johan Commelin, Apache 2.0); some lemma names and statements
are adapted.
-/

section
noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor

open Function

variable {σ : Type*} {w w' : σ → ℕ} {n n' : ℕ}
variable {R S T A : Type*} [CommRing R] [CommRing S] [CommRing T] [CommSemiring A]

section Units

theorem isUnit_iff_constantCoeff {x : Taylor w n R} :
    IsUnit x ↔ IsUnit x.constantCoeff := by
  refine ⟨fun h ↦ h.map constantCoeff, ?_⟩
  induction x using induction_on
  rw [constantCoeff_cut, ← MvPowerSeries.isUnit_iff_constantCoeff]
  exact fun h ↦ h.map _

instance : IsLocalHom (constantCoeff (w := w) (n := n) (R := R)) :=
  ⟨fun _ ↦ isUnit_iff_constantCoeff.mpr⟩

instance : IsLocalHom (cut (R := R) w n) where
  map_nonunit _ := by
    rw [isUnit_iff_constantCoeff, constantCoeff_cut]
    exact MvPowerSeries.isUnit_iff_constantCoeff.mpr

instance [IsLocalRing R] : IsLocalRing (Taylor w n R) := by
  refine .of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff (x := 1 - x), map_sub, map_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

theorem pow_eq_zero (hw : ∀ i, 0 < w i) {x : Taylor w n R}
    (hx : x.constantCoeff = 0) {k : ℕ} (hk : n < k) : x ^ k = 0 := by
  induction x using induction_on with
  | cut f =>
    rw [constantCoeff_cut] at hx
    rw [← map_pow, cut_eq_zero_iff]
    intro d hd
    apply MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by rwa [pow_one])
    rw [Nat.add_comm]
    exact ((degree_le_weight hw d).trans hd).trans_lt hk

end Units

section Lift

/-- Descend a ring homomorphism annihilating the tail ideal. -/
def lift (φ : MvPowerSeries σ R →+* S)
    (h : ∀ f, cut w n f = 0 → φ f = 0) :
    Taylor w n R →+* S where
  toFun x := φ x.toSeries
  map_one' := by
    rw [← map_one φ, ← sub_eq_zero, ← map_sub]
    exact h _ (by simp)
  map_mul' x y := by
    rw [← map_mul φ, ← sub_eq_zero, ← map_sub]
    exact h _ (by simp)
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp]
theorem lift_cut (φ : MvPowerSeries σ R →+* S) (h : ∀ f, cut w n f = 0 → φ f = 0)
    (f : MvPowerSeries σ R) : lift φ h (cut w n f) = φ f := by
  change φ (cut w n f).toSeries = _
  rw [← sub_eq_zero, ← map_sub]
  exact h _ (by simp)

end Lift

section Map

variable (φ : R →+* S)

/-- Apply a ring homomorphism coefficientwise. -/
def map : Taylor w n R →+* Taylor w n S :=
  lift ((cut w n).toRingHom.comp (MvPowerSeries.map φ)) (by
    intro f h
    change cut w n (MvPowerSeries.map φ f) = 0
    rw [cut_eq_zero_iff] at h ⊢
    intro d hd
    rw [MvPowerSeries.coeff_map, h d hd, map_zero])

@[simp]
theorem map_cut (f : MvPowerSeries σ R) :
    map φ (cut w n f) = cut w n (MvPowerSeries.map φ f) := by
  rw [map, lift_cut]; rfl

@[simp]
theorem coeff_map (d : σ →₀ ℕ) (x : Taylor w n R) :
    coeff d (map φ x) = φ (x.coeff d) := by
  induction x using induction_on
  rw [map_cut, coeff_cut_eq_ite, coeff_cut_eq_ite]
  split
  · rw [MvPowerSeries.coeff_map]
  · rw [map_zero]

@[simp]
theorem constantCoeff_map (x : Taylor w n R) :
    constantCoeff (map φ x) = φ x.constantCoeff := by
  simp only [← coeff_zero_eq_constantCoeff, coeff_map]

theorem toSeries_map (x : Taylor w n R) :
    toSeries (map φ x) = MvPowerSeries.map φ x.toSeries := by
  ext
  rw [coeff_toSeries, coeff_map, MvPowerSeries.coeff_map, coeff_toSeries]

@[simp]
theorem map_C (r : R) : map φ (C r : Taylor w n R) = C (φ r) := by
  rw [← cut_C, map_cut, MvPowerSeries.map_C, cut_C]

@[simp]
theorem map_X (i : σ) : map φ (X i : Taylor w n R) = X i := by
  rw [← cut_X, map_cut, MvPowerSeries.map_X, cut_X]

@[simp]
theorem map_monomial (d : σ →₀ ℕ) (r : R) :
    map φ (monomial d r : Taylor w n R) = monomial d (φ r) := by
  rw [← cut_monomial, map_cut, MvPowerSeries.map_monomial, cut_monomial]

@[simp]
theorem map_id : map (w := w) (n := n) (RingHom.id R) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply Taylor.ext
  simp

theorem map_map (ψ : S →+* T) (x : Taylor w n R) :
    map ψ (map φ x) = map (ψ.comp φ) x := by
  apply Taylor.ext
  simp

theorem map_comp (ψ : S →+* T) :
    map (w := w) (n := n) (ψ.comp φ) = (map ψ).comp (map φ) :=
  RingHom.ext fun _ ↦ (map_map ..).symm

variable {φ}

theorem map_injective (hφ : Injective φ) : Injective (map (w := w) (n := n) φ) := by
  intro x y h
  apply Taylor.ext; intro d hd
  apply hφ
  rw [← coeff_map, ← coeff_map, h]

instance [IsLocalHom φ] : IsLocalHom (map (w := w) (n := n) φ) where
  map_nonunit x := by
    rw [isUnit_iff_constantCoeff, constantCoeff_map, isUnit_iff_constantCoeff (x := x)]
    exact IsLocalHom.map_nonunit (f := φ) _

theorem mem_range_map {x : Taylor w n S} :
    x ∈ Set.range (map φ) ↔ ∀ d, x.coeff d ∈ Set.range φ := by
  constructor
  · rintro ⟨y, rfl⟩ d
    exact ⟨_, (coeff_map φ d y).symm⟩
  · intro h
    choose f hf using h
    let g : MvPowerSeries σ R := f
    refine ⟨cut w n g, ?_⟩
    apply Taylor.ext; intro d hd
    rw [coeff_map, coeff_cut hd g]
    exact hf d

theorem map_surjective (hφ : Surjective φ) : Surjective (map (w := w) (n := n) φ) :=
  fun _ ↦ mem_range_map.mpr fun _ ↦ hφ _

variable [Algebra A R] [Algebra A S]

/-- Coefficient change as an algebra homomorphism. -/
def mapAlgHom (φ : R →ₐ[A] S) : Taylor w n R →ₐ[A] Taylor w n S where
  toRingHom := map φ.toRingHom
  commutes' r := by
    rw [algebraMap_apply, algebraMap_apply]
    change map φ.toRingHom (C _) = _
    rw [map_C]
    exact congrArg C (φ.commutes r)

@[simp]
theorem mapAlgHom_apply (φ : R →ₐ[A] S) (x : Taylor w n R) :
    mapAlgHom φ x = map φ.toRingHom x := by exact Eq.refl _

end Map

section Restrict

variable (h : ∀ d : σ →₀ ℕ, d.weight w' ≤ n' → d.weight w ≤ n)

/-- Project to a smaller packet. -/
def restrict : Taylor w n R →ₐ[R] Taylor w' n' R where
  toRingHom := lift (cut w' n').toRingHom (by
    intro f hf
    change cut w' n' f = 0
    rw [cut_eq_zero_iff] at hf ⊢
    exact fun d hd ↦ hf d (h d hd))
  commutes' r := by
    change lift _ _ (algebraMap _ _ r) = _
    rw [← (cut w n).commutes, lift_cut]
    exact (cut w' n').commutes r

@[simp]
theorem restrict_cut (f : MvPowerSeries σ R) :
    restrict h (cut w n f) = cut w' n' f := by
  simp [restrict]

theorem restrict_surjective : Surjective (restrict (R := R) h) := by
  intro y
  induction y using induction_on
  exact ⟨_, restrict_cut h _⟩

@[simp]
theorem coeff_restrict {d : σ →₀ ℕ} (hd : d.weight w' ≤ n') (x : Taylor w n R) :
    coeff d (restrict h x) = x.coeff d := by
  induction x using induction_on
  rw [restrict_cut, coeff_cut hd, coeff_cut (h d hd)]

@[simp]
theorem constantCoeff_restrict (x : Taylor w n R) :
    constantCoeff (restrict h x) = x.constantCoeff := by
  induction x using induction_on
  rw [restrict_cut, constantCoeff_cut, constantCoeff_cut]

instance : IsLocalHom (restrict (R := R) h) where
  map_nonunit x := by
    rw [isUnit_iff_constantCoeff, constantCoeff_restrict]
    exact isUnit_iff_constantCoeff.mpr

@[simp]
theorem restrict_C (r : R) : restrict h (C r) = C r :=
  (restrict h).commutes r

@[simp]
theorem restrict_monomial (d : σ →₀ ℕ) (r : R) :
    restrict h (monomial d r) = monomial d r := by
  rw [← cut_monomial, restrict_cut, cut_monomial]

@[simp]
theorem restrict_X (i : σ) : restrict (R := R) h (X i) = X i := by
  rw [← cut_X, restrict_cut, cut_X]

theorem map_restrict (φ : R →+* S) (x : Taylor w n R) :
    map φ (restrict h x) = restrict h (map φ x) := by
  induction x using induction_on
  rw [restrict_cut, map_cut, map_cut, restrict_cut]

end Restrict

end Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Taylor/Balancing.lean -/
section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.Packet

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Inclusion after multiplying the left module by some unit. -/
def Below (M N : Submodule R A) : Prop :=
  ∃ u : A, IsUnit u ∧ ∀ x ∈ M, u * x ∈ N


namespace Below

variable {M M' N N' P : Submodule R A}

theorem of_le (h : M ≤ N) : Below M N := by
  refine ⟨1, isUnit_one, fun x hx ↦ ?_⟩
  rw [one_mul]
  exact h hx

theorem refl (M : Submodule R A) : Below M M :=
  of_le le_rfl

theorem trans (h₁ : Below M N) (h₂ : Below N P) : Below M P := by
  obtain ⟨u, hu, h₁⟩ := h₁
  obtain ⟨v, hv, h₂⟩ := h₂
  refine ⟨v * u, hv.mul hu, fun x hx ↦ ?_⟩
  rw [mul_assoc]
  exact h₂ _ (h₁ x hx)

theorem mul (hm : Below M M') (hn : Below N N') : Below (M * N) (M' * N') := by
  obtain ⟨u, hu, hm⟩ := hm
  obtain ⟨v, hv, hn⟩ := hn
  have h : M * N ≤ (M' * N').comap (LinearMap.mulLeft R (u * v)) := by
    rw [Submodule.mul_le]
    intro x hx y hy
    change u * v * (x * y) ∈ M' * N'
    rw [mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (hm x hx) (hn y hy)
  exact ⟨u * v, hu.mul hv, fun _ hx ↦ h hx⟩

theorem pow (h : Below M N) (n : ℕ) : Below (M ^ n) (N ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Below.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem eq_top (h : Below M N) (ht : M = ⊤) : N = ⊤ := by
  obtain ⟨_, ⟨u, rfl⟩, h⟩ := h
  subst M
  refine top_unique fun x _ ↦ ?_
  simpa using h (↑(u⁻¹) * x) trivial

theorem span_pair {ι κ : Type*} {f : ι → A} {g : κ → A} {u : A} (hu : IsUnit u)
    (h : ∀ i j, u * (f i * g j) ∈ M) :
    Below (Submodule.span R (Set.range f) * Submodule.span R (Set.range g)) M := by
  have h' : Submodule.span R (Set.range f) * Submodule.span R (Set.range g) ≤
      M.comap (LinearMap.mulLeft R u) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact h i j
  exact ⟨u, hu, fun _ hx ↦ h' hx⟩

end Below

variable {ι : Type*} (V : ι → Submodule R A)
variable (one : ∀ a, (1 : A) ∈ V a)
variable (pair : ∀ a c, ∃ b, Below (V a * V b) (V c ^ 2))

include one pair

private theorem dyadic (k : ℕ) {i j : ℕ} (h : i + j + 1 = 2 ^ k) (a d c : ι) :
    Below (V a ^ i * V d ^ j) (V c ^ (2 ^ k)) := by
  induction k generalizing i j a d c with
  | zero =>
    simp only [pow_zero] at h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [pow_zero, pow_zero, one_mul, pow_zero, pow_one]
    exact Below.of_le (Submodule.one_le.mpr (one c))
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    have step {s t : ℕ} (hs : 2 ^ k ≤ s) (hst : s + t + 1 = 2 * 2 ^ k) (a d : ι) :
        Below (V a ^ s * V d ^ t) (V c ^ (2 * 2 ^ k)) := by
      obtain ⟨b, hb⟩ := pair a c
      obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs
      have e : s' + t + 1 = 2 ^ k := by omega
      rw [pow_add, mul_assoc]
      refine ((Below.refl _).mul (ih e a d b)).trans ?_
      rw [← mul_pow, pow_mul]
      exact hb.pow _
    by_cases hi : 2 ^ k ≤ i
    · exact step hi h a d
    · rw [mul_comm]
      exact step (by omega) (by omega) d a

/-- Transport spanning across centers with degree overhead two. -/
theorem transport (a c : ι) (n : ℕ) : Below (V a ^ n) (V c ^ (n + 2)) := by
  obtain ⟨k, klo, khi⟩ : ∃ k : ℕ, 2 ^ k ≤ n + 1 ∧ n + 1 < 2 ^ (k + 1) :=
    ⟨_, Nat.log2_self_le (by omega), Nat.lt_log2_self⟩
  rw [pow_succ] at khi
  let H := 2 ^ k
  let r := n + 2 - H
  have h₁ : H - 1 + 0 + 1 = H := by omega
  have h₂ : H - r + (r - 1) + 1 = H := by omega
  have b₁ := dyadic V one pair k (i := H - 1) (j := 0) h₁ a a c
  rw [pow_zero, mul_one] at b₁
  have b₂ := dyadic V one pair k h₂ c a c
  have en : H - 1 + (r - 1) = n := by omega
  have en' : n + 2 = r + H := by omega
  rw [en', ← en, pow_add, pow_add]
  refine (b₁.mul (Below.refl _)).trans ?_
  have eV : V c ^ H = V c ^ r * V c ^ (H - r) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ H)]
  conv_lhs => rw [eV, mul_assoc]
  exact (Below.refl _).mul b₂

end Conjectures.Bsd.ShaAvCoarseV1.SAV.Packet
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Taylor/Interpolation.lean -/
/-!
# Homogeneous interpolation

Specialization of dyadic balancing to homogeneous polynomial evaluation,
and a CRT lemma for imposing several evaluation targets (marks).
These will work in Taylor rings over local good-place coefficient subrings:
the target is an arbitrary integral jet and the interpolating polynomial must
have integral coefficients.

For mixed interpolation there is one further evaluation target (test)
over a possibly different algebra, e.g. shorter jets. We first meet this
target on its own; we can then correct the marks without disturbing the test
at a degree cost given by separation from the **test** (one separator for
each mark, not multiplied together).
-/

section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.Packet

open MvPolynomial

variable {ι R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

variable (R) in
/-- Can interpolate any value in all degrees from `k` on. -/
def Spans (v : ι → A) (k : ℕ) : Prop :=
  ∀ d, k ≤ d → ∀ x, ∃ f : MvPolynomial ι R, f.IsHomogeneous d ∧ aeval v f = x

variable (R) in
/-- A separator evaluating to a unit at `v` and to zero at `w`. -/
def Sep (v : ι → A) (w : ι → B) (k : ℕ) : Prop :=
  ∃ f : MvPolynomial ι R, f.IsHomogeneous k ∧ IsUnit (aeval v f) ∧ aeval w f = 0

section Transport

variable (R)

/-- Degree-`d` evaluation is exactly the `d`-th power of the span. -/
theorem mem_span_power (v : ι → A) (d : ℕ) (x : A) :
    x ∈ Submodule.span R (Set.range v) ^ d ↔
      ∃ f : MvPolynomial ι R, f.IsHomogeneous d ∧ aeval v f = x := by
  let E : MvPolynomial ι R →ₐ[R] A := aeval v
  have ev : E.toLinearMap ∘ X = v := funext fun i ↦ aeval_X v i
  have h₁ : Submodule.span R (Set.range v) =
      (homogeneousSubmodule ι R 1).map E.toLinearMap := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp, ev]
  rw [h₁, ← Submodule.map_pow, homogeneousSubmodule_one_pow, Submodule.mem_map]
  rfl

variable {R}

/-- Pairwise transport implies interpolation transport with cost two. -/
theorem spans_of_transport {K : Type*} (v : K → ι → A)
    (one : ∀ a, (1 : A) ∈ Submodule.span R (Set.range (v a)))
    (pair : ∀ a c, ∃ b, Below
      (Submodule.span R (Set.range (v a)) * Submodule.span R (Set.range (v b)))
      (Submodule.span R (Set.range (v c)) ^ 2))
    (a : K) (k : ℕ) (ha : Submodule.span R (Set.range (v a)) ^ k = ⊤) (c : K) :
    Spans R (v c) (k + 2) := by
  have hc := (transport (fun t ↦ Submodule.span R (Set.range (v t))) one pair a c k).eq_top ha
  intro d hd x
  rw [← mem_span_power]
  apply (pow_le_pow_right' (Submodule.one_le.mpr (one c)) hd)
  rw [hc]
  trivial

end Transport

section CRT

variable {M : Type*} [Fintype M]
variable (v : M → ι → A) {k s : ℕ}
variable (hs : ∀ i, Spans R (v i) k)
variable (sep : Pairwise (fun i j ↦ Sep R (v i) (v j) s))
include sep

private theorem sep_prod (i : M) :
    ∃ f : MvPolynomial ι R,
      f.IsHomogeneous ((Fintype.card M - 1) * s) ∧
      IsUnit (aeval (v i) f) ∧
      ∀ j, i ≠ j → aeval (v j) f = 0 := by
  classical
  have h (j : M) : ∃ g : MvPolynomial ι R, i ≠ j →
      g.IsHomogeneous s ∧ IsUnit (aeval (v i) g) ∧ aeval (v j) g = 0 := by
    by_cases hij : i ≠ j
    · obtain ⟨g, hg⟩ := sep hij
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun h ↦ (hij h).elim⟩
  choose g hg using h
  let t := Finset.univ.erase i
  have ht (j : M) (hj : j ∈ t) := hg j (Ne.symm (Finset.mem_erase.mp hj).1)
  refine ⟨∏ j ∈ t, g j, ?_, ?_, ?_⟩
  · have hdeg := IsHomogeneous.prod t g (fun _ ↦ s) fun j hj ↦ (ht j hj).1
    simpa [t] using hdeg
  · rw [map_prod, IsUnit.prod_iff]
    exact fun j hj ↦ (ht j hj).2.1
  · intro j hij
    rw [map_prod]
    have hj : j ∈ t := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
    exact Finset.prod_eq_zero hj (ht j hj).2.2

include hs

private theorem interpolate_ideal
    (J : Ideal (MvPolynomial ι R)) (t : ℕ)
    (hJ : ∀ i, ∃ g ∈ J, g.IsHomogeneous t ∧ IsUnit (aeval (v i) g))
    {d : ℕ} (hd : k + (Fintype.card M - 1) * s + t ≤ d)
    (x : M → A) :
    ∃ f ∈ J, f.IsHomogeneous d ∧ ∀ i, aeval (v i) f = x i := by
  have h (i : M) : ∃ f ∈ J,
      f.IsHomogeneous d ∧ aeval (v i) f = x i ∧ ∀ j, i ≠ j → aeval (v j) f = 0 := by
    let m := (Fintype.card M - 1) * s
    obtain ⟨g, hg, dg, ug⟩ := hJ i
    obtain ⟨p, dp, up, vanish⟩ := sep_prod v sep i
    obtain ⟨a, ha⟩ := (up.mul ug).exists_left_inv
    obtain ⟨q, dq, hq⟩ := hs i (d - (m + t)) (by dsimp [m]; omega) (x i * a)
    refine ⟨q * (p * g), J.mul_mem_left _ (J.mul_mem_left _ hg), ?_, ?_, ?_⟩
    · have dh : (q * (p * g)).IsHomogeneous (d - (m + t) + (m + t)) := dq.mul (dp.mul dg)
      rwa [Nat.sub_add_cancel (by dsimp [m]; omega)] at dh
    · rw [map_mul, map_mul, hq, mul_assoc, ha, mul_one]
    · intro j hij
      rw [map_mul, map_mul, vanish j hij, zero_mul, mul_zero]
  choose f hf df eqv vanish using h
  refine ⟨∑ i, f i, J.sum_mem (fun i _ ↦ hf i), .sum _ _ _ (fun i _ ↦ df i), ?_⟩
  intro i
  rw [map_sum, Finset.sum_eq_single i]
  · exact eqv i
  · exact fun j _ hji ↦ vanish j i hji
  · simp

/-- Simultaneous interpolation at marks via pairwise separators. -/
theorem interpolate {d : ℕ} (hd : k + (Fintype.card M - 1) * s ≤ d)
    (x : M → A) :
    ∃ f : MvPolynomial ι R, f.IsHomogeneous d ∧ ∀ i, aeval (v i) f = x i := by
  have h := interpolate_ideal v hs sep ⊤ 0
    (fun _ ↦ ⟨1, trivial, isHomogeneous_one _ _, by rw [map_one]; exact isUnit_one⟩)
    (by simpa using hd) x
  obtain ⟨f, _, hf⟩ := h
  exact ⟨f, hf⟩

/-- Additionally realize a test value, paying one separator vanishing there. -/
theorem interpolate_test (w : ι → B) {t d : ℕ}
    (sepw : ∀ i, Sep R (v i) w t)
    (hd : k + (Fintype.card M - 1) * s + t ≤ d)
    (x : M → A) (y : B)
    (hy : ∃ g : MvPolynomial ι R, g.IsHomogeneous d ∧ aeval w g = y) :
    ∃ f : MvPolynomial ι R,
      f.IsHomogeneous d ∧ (∀ i, aeval (v i) f = x i) ∧ aeval w f = y := by
  obtain ⟨g, dg, hg⟩ := hy
  let J : Ideal (MvPolynomial ι R) := RingHom.ker (aeval w)
  have hJ (i : M) : ∃ p ∈ J, p.IsHomogeneous t ∧ IsUnit (aeval (v i) p) := by
    obtain ⟨p, dp, up, hp⟩ := sepw i
    exact ⟨p, RingHom.mem_ker.mpr hp, dp, up⟩
  obtain ⟨q, hq, dq, eqv⟩ := interpolate_ideal v hs sep J t hJ hd
    (fun i ↦ x i - aeval (v i) g)
  refine ⟨q + g, dq.add dg, ?_, ?_⟩
  · intro i
    rw [map_add, eqv, sub_add_cancel]
  · have hq' : aeval w q = 0 := RingHom.mem_ker.mp hq
    rw [map_add, hq', hg, zero_add]

end CRT

end Conjectures.Bsd.ShaAvCoarseV1.SAV.Packet
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Taylor/Weight.lean -/
section
noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor

section Simplex

variable (σ : Type*) (n : ℕ)

/-- Count monomials of a given exact total degree. -/
theorem card_degree_eq [Finite σ] :
    Nat.card {d : σ →₀ ℕ // d.degree = n} = (Nat.card σ).multichoose n := by
  classical
  letI := Fintype.ofFinite σ
  let s := (Finset.univ (α := σ)).finsuppAntidiag n
  let e : {d : σ →₀ ℕ // d.degree = n} ≃ s :=
    Equiv.subtypeEquivRight fun d ↦ by
      change d.degree = n ↔ d ∈ s
      simp [s, Finsupp.degree_eq_sum, Finset.mem_finsuppAntidiag]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [s, Finset.card_finsuppAntidiag_nat_eq_multichoose]

private def simplexEquiv :
    {d : σ →₀ ℕ // d.degree ≤ n} ≃
      Σ k : Fin (n + 1), {d : σ →₀ ℕ // d.degree = k.val} where
  toFun := fun ⟨d, hd⟩ ↦ ⟨⟨d.degree, Nat.lt_succ_of_le hd⟩, ⟨d, rfl⟩⟩
  invFun := fun ⟨k, ⟨d, hd⟩⟩ ↦ ⟨d, hd.trans_le (Nat.le_of_lt_succ k.isLt)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨d, hd⟩⟩
    change d.degree = k at hd
    subst k; rfl

theorem card_degree_le [Finite σ] :
    Nat.card {d : σ →₀ ℕ // d.degree ≤ n} =
      (n + Nat.card σ).choose (Nat.card σ) := by
  haveI (k : ℕ) : Finite {d : σ →₀ ℕ // d.degree = k} := Finsupp.finite_of_degree_eq k
  rw [Nat.card_congr (simplexEquiv σ n), Nat.card_sigma]
  simp only [card_degree_eq]
  rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_multichoose]

theorem card_idx_one [Finite σ] :
    Nat.card (idx (1 : σ → ℕ) n) = (n + Nat.card σ).choose (Nat.card σ) := by
  rw [Nat.card_congr (idx.equivSubtype _ n), ← card_degree_le, Finsupp.degree_eq_weight_one]
  rfl

end Simplex

variable {σ : Type*} (z : σ) {e m : ℕ}

variable (e) in
theorem weight_weights_of_zero {d : σ →₀ ℕ} (hz : d z = 0) :
    d.weight (weights z e) = e * d.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i ≠ z := fun h ↦ (Finsupp.mem_support_iff.mp hi) (h ▸ hz)
  dsimp only
  rw [weights_of_ne _ hne, smul_eq_mul, mul_comm]

variable (e) in
theorem weight_weights (d : σ →₀ ℕ) :
    d.weight (weights z e) = d z + e * (d.erase z).degree := by
  conv_lhs => rw [← Finsupp.single_add_erase z d]
  rw [map_add, Finsupp.weight_single, weights_self, smul_eq_mul, mul_one,
    weight_weights_of_zero z e Finsupp.erase_same]

private def splitExp (he : 0 < e) : (σ →₀ ℕ) ≃ Fin e × (σ →₀ ℕ) where
  toFun d := (⟨d z % e, Nat.mod_lt _ he⟩, d.update z (d z / e))
  invFun p := p.2.update z (p.1.val + e * p.2 z)
  left_inv d := by
    classical
    simp [Nat.mod_add_div]
  right_inv := by
    classical
    rintro ⟨r, d⟩
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
      Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt r.isLt]

private theorem weight_iff (he : 0 < e) (hm : 0 < m) (d : σ →₀ ℕ) :
    d.weight (weights z e) ≤ e * m - 1 ↔ (splitExp z he d).2.degree ≤ m - 1 := by
  have key : d.weight (weights z e) / e = (splitExp z he d).2.degree := by
    rw [weight_weights, Nat.add_mul_div_left _ _ he]
    change _ = (d.update z (d z / e)).degree
    rw [Finsupp.update_eq_single_add_erase, map_add, Finsupp.degree_single]
  have hp := Nat.mul_pos he hm
  rw [← key]
  have := Nat.div_lt_iff_lt_mul (x := d.weight (weights z e)) (y := m) he
  rw [mul_comm m] at this
  omega

private def packetEquiv (he : 0 < e) (hm : 0 < m) :
    idx (weights z e) (e * m - 1) ≃ Fin e × {d : σ →₀ ℕ // d.degree ≤ m - 1} := by
  refine (idx.equivSubtype _ _).trans ?_
  let q := {p : Fin e × (σ →₀ ℕ) // p.2.degree ≤ m - 1}
  refine Equiv.trans (β := q) ((splitExp z he).subtypeEquiv (weight_iff z he hm)) ?_
  exact
    { toFun := fun ⟨(r, d), hd⟩ ↦ (r, ⟨d, hd⟩)
      invFun := fun (r, ⟨d, hd⟩) ↦ ⟨(r, d), hd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Packet cardinality at cutoff `e*m - 1` for the standard weights. -/
theorem card_idx_weights [Finite σ] (he : 0 < e) (hm : 0 < m) :
    Nat.card (idx (weights z e) (e * m - 1)) =
      e * (m - 1 + Nat.card σ).choose (Nat.card σ) := by
  rw [Nat.card_congr (packetEquiv z he hm), Nat.card_prod, Nat.card_fin, card_degree_le]

/-- Variant using finite ordinal variables and last-index test. -/
theorem card_idx_last {g : ℕ} (hg : 0 < g) (he : 0 < e) (hm : 0 < m) :
    Nat.card (idx (fun i : Fin g ↦ if i.val + 1 = g then 1 else e) (e * m - 1)) =
      e * (m - 1 + g).choose g := by
  let i : Fin g := ⟨g - 1, by omega⟩
  have hw : (fun j : Fin g ↦ if j.val + 1 = g then 1 else e) = weights i e := by
    funext j
    have : j.val + 1 = g ↔ j = i := by
      rw [Fin.ext_iff]
      change _ ↔ j.val = g - 1
      omega
    simp only [weights_apply, this]
  rw [hw, card_idx_weights i he hm, Nat.card_fin]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor
end
end

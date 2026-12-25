import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M11PktCauchy

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

-- ==== SOURCE: OAI.NumberTheory.ShaAV.Taylor.Core ====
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

namespace SAV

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
  { carrier := {f | ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = 0}
    zero_mem' := fun d _ ↦ map_zero _, add_mem' := fun hf hg d h ↦ by rw [map_add, hf d h, hg d h, add_zero]
    smul_mem' := fun f _ hg d h ↦ by
      classical
      rw [smul_eq_mul, MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      have hab' : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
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

local instance : CommRing (Taylor w n R) := rawRing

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

end SAV

-- ==== SOURCE: OAI.NumberTheory.ShaAV.Taylor.Coeff ====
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
namespace SAV.Taylor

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
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeff p.1 x * coeff p.2 y := by
  induction x using induction_on
  induction y using induction_on
  rw [← map_mul, coeff_cut hd, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add] at hd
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

theorem coeff_toSeries (d : σ →₀ ℕ) (x : Taylor w n R) :
    MvPowerSeries.coeff d x.toSeries = x.coeff d := by
  exact Eq.refl _

theorem cut_toSeries (x : Taylor w n R) : cut w n x.toSeries = x := by
  refine Taylor.ext fun d hd ↦ ?_; rw [coeff_cut hd, coeff_toSeries]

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
  map_mul' x y := by
    classical
    rw [coeff_mul (by simp : (0 : σ →₀ ℕ).weight w ≤ n),
      Finset.sum_eq_single_of_mem ((0 : σ →₀ ℕ), (0 : σ →₀ ℕ)) (by simp [Finset.HasAntidiagonal.mem_antidiagonal])]
    intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact (hne (Prod.ext (add_eq_zero.mp hp).1 (add_eq_zero.mp hp).2)).elim
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' := coeff_zero_C

theorem coeff_zero_eq_constantCoeff (x : Taylor w n R) :
    x.coeff 0 = x.constantCoeff := by exact Eq.refl _

theorem constantCoeff_cut (f : MvPowerSeries σ R) :
    constantCoeff (cut w n f) = f.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff, coeff_cut (by simp),
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem constantCoeff_toSeries (x : Taylor w n R) :
    MvPowerSeries.constantCoeff x.toSeries = x.constantCoeff := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toSeries,
    coeff_zero_eq_constantCoeff]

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

theorem cut_monomial (d : σ →₀ ℕ) (r : R) :
    cut w n (MvPowerSeries.monomial d r) = monomial d r := by exact Eq.refl _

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
  refine Taylor.ext fun e he ↦ ?_
  rw [coeff_monomial he, map_zero, if_neg]
  intro h
  exact hd.not_ge (h ▸ he)

theorem sum_monomial_eq [Fintype (idx w n)] (x : Taylor w n R) :
    ∑ a : idx w n, monomial a (x.coeff a) = x := by
  classical
  refine Taylor.ext fun d hd ↦ ?_
  rw [map_sum, Finset.sum_eq_single (⟨d, hd⟩ : idx w n)]
  · rw [coeff_monomial hd, if_pos rfl]
  · intro b _ hb
    rw [coeff_monomial hd, if_neg (fun h ↦ hb (by cases b; subst h; rfl))]
  · simp

/-- Variable (zero if its weight exceeds `n`). -/
def X (i : σ) : Taylor w n R := cut w n (MvPowerSeries.X i)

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

theorem constantCoeff_X (i : σ) : constantCoeff (X i : Taylor w n R) = 0 := by
  rw [← cut_X, constantCoeff_cut, MvPowerSeries.constantCoeff_X]

theorem monomial_eq (d : σ →₀ ℕ) (r : R) :
    (monomial d r : Taylor w n R) = C r * d.prod fun i m ↦ X i ^ m := by
  rw [← cut_monomial, MvPowerSeries.monomial_eq', map_mul, cut_C, map_finsuppProd]
  simp only [map_pow, cut_X]

end Monomial

end SAV.Taylor
end

-- ==== SOURCE: OAI.NumberTheory.ShaAV.Taylor.Basic ====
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
namespace SAV.Taylor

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
    exact h _ (by rw [map_sub, cut_toSeries, map_one, sub_self])
  map_mul' x y := by
    rw [← map_mul φ, ← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, cut_toSeries, map_mul, cut_toSeries, cut_toSeries, sub_self])
  map_zero' := by simp
  map_add' _ _ := by simp

theorem lift_cut (φ : MvPowerSeries σ R →+* S) (h : ∀ f, cut w n f = 0 → φ f = 0)
    (f : MvPowerSeries σ R) : lift φ h (cut w n f) = φ f := by
  change φ (cut w n f).toSeries = _
  rw [← sub_eq_zero, ← map_sub]
  exact h _ (by rw [map_sub, cut_toSeries, sub_self])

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

theorem map_cut (f : MvPowerSeries σ R) :
    map φ (cut w n f) = cut w n (MvPowerSeries.map φ f) := by
  rw [map, lift_cut]; rfl

theorem coeff_map (d : σ →₀ ℕ) (x : Taylor w n R) :
    coeff d (map φ x) = φ (x.coeff d) := by
  induction x using induction_on
  rw [map_cut, coeff_cut_eq_ite, coeff_cut_eq_ite]
  split
  · rw [MvPowerSeries.coeff_map]
  · rw [map_zero]

theorem constantCoeff_map (x : Taylor w n R) :
    constantCoeff (map φ x) = φ x.constantCoeff := by
  simp only [← coeff_zero_eq_constantCoeff, coeff_map]

theorem toSeries_map (x : Taylor w n R) :
    toSeries (map φ x) = MvPowerSeries.map φ x.toSeries := by
  ext
  rw [coeff_toSeries, coeff_map, MvPowerSeries.coeff_map, coeff_toSeries]

theorem map_C (r : R) : map φ (C r : Taylor w n R) = C (φ r) := by
  rw [← cut_C, map_cut, MvPowerSeries.map_C, cut_C]

theorem map_X (i : σ) : map φ (X i : Taylor w n R) = X i := by
  rw [← cut_X, map_cut, MvPowerSeries.map_X, cut_X]

theorem map_monomial (d : σ →₀ ℕ) (r : R) :
    map φ (monomial d r : Taylor w n R) = monomial d (φ r) := by
  rw [← cut_monomial, map_cut, MvPowerSeries.map_monomial, cut_monomial]

theorem map_id : map (w := w) (n := n) (RingHom.id R) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  refine Taylor.ext fun d hd ↦ ?_
  rw [coeff_map]; rfl

theorem map_map (ψ : S →+* T) (x : Taylor w n R) :
    map ψ (map φ x) = map (ψ.comp φ) x := by
  refine Taylor.ext fun d hd ↦ ?_
  rw [coeff_map, coeff_map, coeff_map]; rfl

theorem map_comp (ψ : S →+* T) :
    map (w := w) (n := n) (ψ.comp φ) = (map ψ).comp (map φ) :=
  RingHom.ext fun _ ↦ (map_map ..).symm

variable {φ}

theorem map_injective (hφ : Injective φ) : Injective (map (w := w) (n := n) φ) := by
  intro x y h
  refine Taylor.ext fun d hd ↦ ?_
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
    refine ⟨cut w n f, ?_⟩
    refine Taylor.ext fun d hd ↦ ?_
    rw [coeff_map]
    exact (congrArg φ (coeff_cut hd f)).trans (hf d)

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

theorem restrict_cut (f : MvPowerSeries σ R) :
    restrict h (cut w n f) = cut w' n' f := by
  exact lift_cut (cut w' n').toRingHom (fun g hg => by change cut w' n' g = 0; rw [cut_eq_zero_iff]; exact fun d hd => (cut_eq_zero_iff w n g).mp hg d (h d hd)) f

theorem restrict_surjective : Surjective (restrict (R := R) h) := by
  intro y
  induction y using induction_on
  exact ⟨_, restrict_cut h _⟩

theorem coeff_restrict {d : σ →₀ ℕ} (hd : d.weight w' ≤ n') (x : Taylor w n R) :
    coeff d (restrict h x) = x.coeff d := by
  induction x using induction_on
  rw [restrict_cut, coeff_cut hd, coeff_cut (h d hd)]

theorem constantCoeff_restrict (x : Taylor w n R) :
    constantCoeff (restrict h x) = x.constantCoeff := by
  induction x using induction_on
  rw [restrict_cut, constantCoeff_cut, constantCoeff_cut]

instance : IsLocalHom (restrict (R := R) h) where
  map_nonunit x := by
    rw [isUnit_iff_constantCoeff, constantCoeff_restrict]
    exact isUnit_iff_constantCoeff.mpr

theorem restrict_C (r : R) : restrict h (C r) = C r :=
  (restrict h).commutes r

theorem restrict_monomial (d : σ →₀ ℕ) (r : R) :
    restrict h (monomial d r) = monomial d r := by
  rw [← cut_monomial, restrict_cut, cut_monomial]

theorem restrict_X (i : σ) : restrict (R := R) h (X i) = X i := by
  rw [← cut_X, restrict_cut, cut_X]

theorem map_restrict (φ : R →+* S) (x : Taylor w n R) :
    map φ (restrict h x) = restrict h (map φ x) := by
  induction x using induction_on
  rw [restrict_cut, map_cut, map_cut, restrict_cut]

end Restrict

end SAV.Taylor
end

-- ==== SOURCE: OAI.NumberTheory.ShaAV.Taylor.Balancing ====

section
namespace SAV.Packet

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

end SAV.Packet
end
end
end
end
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
end

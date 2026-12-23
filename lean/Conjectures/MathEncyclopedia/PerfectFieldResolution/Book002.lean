import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Order.IsLUB
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.Basic
section
/-!
# Bounded power series in one variable

The coefficient indexed by a natural number is a bounded linear function of
the series. Applying a contractive ring map to all coefficients is contractive
for the supremum norm.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- Bounded power series in one variable, with the supremum norm on coefficients. -/
abbrev BoundedSeries (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :=
  MvBoundedSeries Unit R

namespace BoundedSeries

/-! ## Series and coefficients -/

section

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- PowerSeries view (also definitional via `.toSeries`). -/
def toPowerSeries : BoundedSeries R →+* PowerSeries R := MvBoundedSeries.toSeriesHom

theorem toPowerSeries_injective :
    Function.Injective (toPowerSeries : BoundedSeries R →+* PowerSeries R) :=
  MvBoundedSeries.toSeries_injective

/-- Evaluate a coefficient as a continuous linear function of the series. -/
def coeff (n : ℕ) : BoundedSeries R →L[R] R :=
  MvBoundedSeries.coeff (Finsupp.single () n)

theorem coeff_def (n : ℕ) :
    (coeff n : BoundedSeries R →L[R] R) = MvBoundedSeries.coeff (Finsupp.single () n) := rfl

@[simp] theorem coeff_toPowerSeries (f : BoundedSeries R) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = coeff n f := rfl

/-- Univariate extensionality (the `ext` tactic uses multivariate). -/
theorem ext {f g : BoundedSeries R} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  toPowerSeries_injective (PowerSeries.ext h)

def ofPowerSeries (f : PowerSeries R)
    (hf : ∃ c, ∀ n, ‖PowerSeries.coeff n f‖ ≤ c) : BoundedSeries R :=
  ⟨f, by
    obtain ⟨c, hc⟩ := hf
    exact ⟨c, (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right.mp hc⟩⟩

@[simp] theorem toPowerSeries_ofPowerSeries (f : PowerSeries R) (hf) :
    toPowerSeries (ofPowerSeries f hf) = f := rfl

@[simp] theorem coeff_ofPowerSeries (f : PowerSeries R) (hf) (n : ℕ) :
    coeff n (ofPowerSeries f hf) = PowerSeries.coeff n f := rfl

/-- A bounded sequence defines a bounded power series. -/
def ofCoeff (f : ℕ → R) (hf : ∃ c, ∀ n, ‖f n‖ ≤ c) : BoundedSeries R :=
  ofPowerSeries (PowerSeries.mk f) (by simpa)

@[simp] theorem coeff_ofCoeff (f : ℕ → R) (hf) (n) :
    coeff n (ofCoeff f hf) = f n := PowerSeries.coeff_mk ..

@[simp] theorem toPowerSeries_ofCoeff (f : ℕ → R) (hf) :
    toPowerSeries (ofCoeff f hf) = PowerSeries.mk f := rfl

theorem norm_coeff_le (f : BoundedSeries R) (n : ℕ) :
    ‖coeff n f‖ ≤ ‖f‖ := MvBoundedSeries.norm_coeff_le f (Finsupp.single () n)

theorem norm_le_iff {f : BoundedSeries R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ n, ‖coeff n f‖ ≤ c := by
  rw [MvBoundedSeries.norm_le_iff, ← (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right]
  rfl

theorem coeff_mul (n : ℕ) (f g : BoundedSeries R) :
    coeff n (f * g) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g :=
  PowerSeries.coeff_mul n _ _

@[simp] theorem coeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (n : ℕ) (a : A) (f : BoundedSeries R) :
    coeff n (a • f) = a • coeff n f := rfl

def monomial (n : ℕ) : R →ₗ[R] BoundedSeries R :=
  MvBoundedSeries.monomial (Finsupp.single () n)

@[simp] theorem toPowerSeries_monomial (n : ℕ) (a : R) :
    toPowerSeries (monomial n a : BoundedSeries R) = PowerSeries.monomial n a := rfl

theorem coeff_monomial (m n : ℕ) (a : R) :
    coeff m (monomial n a : BoundedSeries R) = if m = n then a else 0 :=
  PowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (n : ℕ) (a : R) :
    ‖(monomial n a : BoundedSeries R)‖ = ‖a‖ := by simp [monomial]

def X : BoundedSeries R := MvBoundedSeries.X ()

@[simp] theorem toPowerSeries_X :
    toPowerSeries (X : BoundedSeries R) = PowerSeries.X := rfl

theorem coeff_X (n : ℕ) :
    coeff n (X : BoundedSeries R) = if n = 1 then 1 else 0 :=
  PowerSeries.coeff_X n

theorem norm_X_eq : ‖(X : BoundedSeries R)‖ = ‖(1 : R)‖ := MvBoundedSeries.norm_X_eq ()

@[simp] theorem norm_X [NormOneClass R] : ‖(X : BoundedSeries R)‖ = 1 := MvBoundedSeries.norm_X ()

end

/-! ## Coefficient maps -/

section

open Filter
open scoped Topology

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem norm_X_le [NormOneLeOne R] : ‖(X : BoundedSeries R)‖ ≤ 1 := MvBoundedSeries.norm_X_le ()

abbrev C :ContractiveHom R (BoundedSeries R) := MvBoundedSeries.C

abbrev constantCoeff :ContractiveHom (BoundedSeries R) R := MvBoundedSeries.constantCoeff

abbrev map (φ :ContractiveHom R S) :ContractiveHom (BoundedSeries R) (BoundedSeries S) := MvBoundedSeries.map φ

@[simp] theorem toPowerSeries_C (a : R) :
    toPowerSeries (C a : BoundedSeries R) = PowerSeries.C a := rfl

theorem coeff_C (n : ℕ) (a : R) :
    coeff n (C a : BoundedSeries R) = if n = 0 then a else 0 := PowerSeries.coeff_C ..

@[simp] theorem coeff_C_mul (n : ℕ) (a : R) (f : BoundedSeries R) :
    coeff n (C a * f) = a * coeff n f := MvBoundedSeries.coeff_C_mul ..

@[simp] theorem coeff_mul_C (n : ℕ) (a : R) (f : BoundedSeries R) :
    coeff n (f * C a) = coeff n f * a := MvBoundedSeries.coeff_mul_C ..

theorem coeff_zero_eq (f : BoundedSeries R) :
    coeff 0 f = constantCoeff f := by
  rw [coeff_def, Finsupp.single_zero, MvBoundedSeries.coeff_zero_eq]

@[simp] theorem constantCoeff_toPowerSeries (f : BoundedSeries R) :
    PowerSeries.constantCoeff (toPowerSeries f) = constantCoeff f := rfl

@[simp] theorem constantCoeff_X :
    constantCoeff (X : BoundedSeries R) = 0 := MvBoundedSeries.constantCoeff_X ()

theorem norm_C (a : R) : ‖(C a : BoundedSeries R)‖ = ‖a‖ := MvBoundedSeries.norm_C a

theorem map_C (φ :ContractiveHom R S) (a : R) : map φ (C a) = C (φ a) :=
  MvBoundedSeries.map_C _ _

theorem constantCoeff_C (a : R) : constantCoeff (C a) = a :=
  MvBoundedSeries.constantCoeff_C _

theorem constantCoeff_map (φ :ContractiveHom R S) (f) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

variable (φ :ContractiveHom R S)

@[simp] theorem toPowerSeries_map (f : BoundedSeries R) :
    toPowerSeries (map φ f) = PowerSeries.map φ.toRingHom (toPowerSeries f) := rfl

@[simp] theorem coeff_map (f : BoundedSeries R) (n : ℕ) :
    coeff n (map φ f) = φ (coeff n f) := rfl

@[simp] theorem map_monomial (n : ℕ) (a : R) :
    map φ (monomial n a) = monomial n (φ a) :=
  MvBoundedSeries.map_monomial ..

@[simp] theorem map_X : map φ X = X := MvBoundedSeries.map_X φ ()

/-- Bundle a ring map to formal series whose coefficients satisfy the required norm bounds. -/
def mkHom {D : Type*} [SeminormedRing D] (f : D →+* PowerSeries R)
    (hb : ∀ a n, ‖PowerSeries.coeff n (f a)‖ ≤ ‖a‖) :
ContractiveHom D (BoundedSeries R) :=
  MvBoundedSeries.mkHom f fun a =>
    (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right.mp (hb a)

@[simp] theorem toPowerSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* PowerSeries R) (hb) (a) :
    toPowerSeries (mkHom f hb a) = f a := rfl

end

end BoundedSeries

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.Basic


-- >>> OAI.Analysis.Nonarchimedean.MvTate.Basic
section
/-!
# The Tate algebra of a closed polydisc

The algebra `MvTate R r` consists of multivariate power series whose weighted
coefficient norms tend to zero. Its norm is the Gauss norm at the radii `r`.
Polynomials are dense. Completeness and multiplicativity of the norm each pass
from `R` to the Tate algebra.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- Series with term sizes tending to zero. -/
structure MvTate (R : Type*) [NormedCommRing R] [IsUltrametricDist R]
    {σ : Type*} (r : σ → Radius) where
  toSeries : MvPowerSeries σ R
  isRestricted : toSeries.IsRestricted (fun i => (r i : ℝ))

namespace MvTate

open Filter
open scoped Topology

variable {σ R : Type*} {r : σ → Radius} [NormedCommRing R] [IsUltrametricDist R]

theorem toSeries_injective : Function.Injective
    (toSeries : MvTate R r → MvPowerSeries σ R) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : Zero (MvTate R r) :=
  ⟨⟨0, MvPowerSeries.isRestricted_zero _⟩⟩

instance : Add (MvTate R r) := ⟨fun x y =>
  ⟨_, MvPowerSeries.isRestricted.add _ x.isRestricted y.isRestricted⟩⟩

instance : Neg (MvTate R r) := ⟨fun x =>
  ⟨_, MvPowerSeries.isRestricted.neg _ x.isRestricted⟩⟩

instance : Sub (MvTate R r) := ⟨fun x y =>
  ⟨_, (MvPowerSeries.IsRestricted.subring _).sub_mem x.isRestricted y.isRestricted⟩⟩

instance : One (MvTate R r) :=
  ⟨⟨1, MvPowerSeries.isRestricted_one _⟩⟩

instance : NatCast (MvTate R r) :=
  ⟨fun n => ⟨_, MvPowerSeries.isRestricted_C _ (n : R)⟩⟩

instance : IntCast (MvTate R r) :=
  ⟨fun n => ⟨_, MvPowerSeries.isRestricted_C _ (n : R)⟩⟩

instance : Mul (MvTate R r) := ⟨fun x y =>
  ⟨_, MvPowerSeries.isRestricted.mul _ x.isRestricted y.isRestricted⟩⟩

instance : Pow (MvTate R r) ℕ := ⟨fun x n =>
  ⟨_, (MvPowerSeries.IsRestricted.subring _).pow_mem x.isRestricted n⟩⟩

variable {A : Type*} [CommSemiring A] [Algebra A R]

instance (priority := low) : SMul A (MvTate R r) := ⟨fun a x => ⟨a • x.toSeries, by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  exact MvPowerSeries.isRestricted.mul _ (MvPowerSeries.isRestricted_C ..) x.isRestricted⟩⟩

instance : CommRing (MvTate R r) :=
  let cr := Function.Injective.commRing toSeries toSeries_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => map_natCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)
    (fun _ => map_intCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)
  { toZero := inferInstance, toOne := inferInstance, toAdd := inferInstance, toMul := inferInstance,
    toNeg := inferInstance, toSub := inferInstance, npow := fun n x => x ^ n,
    nsmul := cr.nsmul, zsmul := cr.zsmul, natCast := NatCast.natCast, intCast := IntCast.intCast,
    left_distrib := fun a b c => toSeries_injective (mul_add _ _ _),
    right_distrib := fun a b c => toSeries_injective (add_mul _ _ _),
    zero_mul := fun a => toSeries_injective (zero_mul _),
    mul_zero := fun a => toSeries_injective (mul_zero _),
    mul_assoc := fun a b c => toSeries_injective (mul_assoc _ _ _),
    one_mul := fun a => toSeries_injective (one_mul _),
    mul_one := fun a => toSeries_injective (mul_one _),
    mul_comm := fun a b => toSeries_injective (mul_comm _ _),
    neg_add_cancel := fun a => toSeries_injective (neg_add_cancel _),
    sub_eq_add_neg := fun a b => toSeries_injective (sub_eq_add_neg _ _),
    nsmul_zero := cr.nsmul_zero, nsmul_succ := cr.nsmul_succ,
    zsmul_zero' := cr.zsmul_zero', zsmul_succ' := cr.zsmul_succ', zsmul_neg' := cr.zsmul_neg',
    npow_zero := fun a => toSeries_injective (pow_zero _),
    npow_succ := fun n a => toSeries_injective (pow_succ _ n),
    natCast_zero := cr.natCast_zero, natCast_succ := cr.natCast_succ,
    intCast_ofNat := cr.intCast_ofNat, intCast_negSucc := cr.intCast_negSucc,
    zero_add := fun a => toSeries_injective (zero_add _), add_assoc := cr.add_assoc, add_zero := cr.add_zero, add_comm := cr.add_comm }

/-- Forget the norm condition on a series. -/
def toSeriesHom : MvTate R r →+* MvPowerSeries σ R where
  toFun := toSeries
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem toSeriesHom_apply (f : MvTate R r) : toSeriesHom f = f.toSeries := rfl

/-- The ring homomorphism taking a coefficient to the corresponding constant series. -/
def constantHom : R →+* MvTate R r where
  toFun a := ⟨_, MvPowerSeries.isRestricted_C _ a⟩
  map_one' := toSeries_injective (map_one (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_mul' _ _ := toSeries_injective (map_mul (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)
  map_zero' := toSeries_injective (map_zero (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_add' _ _ := toSeries_injective (map_add (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)

instance : Algebra A (MvTate R r) where
  algebraMap := constantHom.comp (algebraMap A R)
  commutes' _ _ := mul_comm _ _
  smul_def' a x := toSeries_injective (show
       a • x.toSeries = MvPowerSeries.C (algebraMap A R a) * x.toSeries by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply])

theorem algebraMap_apply (a : A) :
    algebraMap A (MvTate R r) a = constantHom (algebraMap A R a) := rfl

theorem constantHom_eq_algebraMap :
    (constantHom : R →+* MvTate R r) = algebraMap R (MvTate R r) := rfl

instance {D : Type*} [CommSemiring D] [Algebra D R] [SMul A D] [IsScalarTower A D R] :
    IsScalarTower A D (MvTate R r) :=
  ⟨fun a d x => toSeries_injective (smul_assoc a d x.toSeries)⟩

instance : Inhabited (MvTate R r) := ⟨0⟩

@[simp] theorem toSeries_zero : (0 : MvTate R r).toSeries = 0 := rfl
@[simp] theorem toSeries_one : (1 : MvTate R r).toSeries = 1 := rfl
@[simp] theorem toSeries_add (x y : MvTate R r) : (x + y).toSeries = x.toSeries + y.toSeries := rfl
@[simp] theorem toSeries_neg (x : MvTate R r) : (-x).toSeries = -x.toSeries := rfl
@[simp] theorem toSeries_sub (x y : MvTate R r) : (x - y).toSeries = x.toSeries - y.toSeries := rfl
@[simp] theorem toSeries_mul (x y : MvTate R r) : (x * y).toSeries = x.toSeries * y.toSeries := rfl
@[simp] theorem toSeries_pow (x : MvTate R r) (n : ℕ) : (x ^ n).toSeries = x.toSeries ^ n := rfl

@[simp] theorem toSeries_smul (a : A) (x : MvTate R r) :
    (a • x).toSeries = a • x.toSeries := rfl

@[simp] theorem toSeries_constantHom (a : R) :
    (constantHom a : MvTate R r).toSeries = MvPowerSeries.C a := rfl

@[simp] theorem toSeries_algebraMap (a : A) :
    (algebraMap A (MvTate R r) a).toSeries = MvPowerSeries.C (algebraMap A R a) := rfl

instance : Norm (MvTate R r) :=
  ⟨fun f => MvPowerSeries.gaussNorm norm (fun i => r i) f.toSeries⟩

theorem norm_eq_gaussNorm (f : MvTate R r) :
    ‖f‖ = MvPowerSeries.gaussNorm norm (fun i => r i) f.toSeries := rfl

theorem hasGaussNorm (f : MvTate R r) :
    MvPowerSeries.HasGaussNorm norm (fun i => r i) f.toSeries :=
  Tendsto.bddAbove_range_of_cofinite f.isRestricted

theorem isNonarchimedean_norm (f g : MvTate R r) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  MvPowerSeries.gaussNorm_add_le_max _ _ _ _ (fun i => (r i).2.le)
    norm_nonneg IsUltrametricDist.norm_add_le_max f.hasGaussNorm g.hasGaussNorm

theorem gaussNorm_nonneg (f : MvTate R r) : 0 ≤ ‖f‖ :=
  MvPowerSeries.gaussNorm_nonneg _ _ _ norm_nonneg

/-- The norm on series, bundled as a ring norm. -/
def ringNorm : RingNorm (MvTate R r) := {
  toFun := norm
  map_zero' := MvPowerSeries.gaussNorm_zero _ _ norm_zero
, add_le' f g := (isNonarchimedean_norm f g).trans (max_le (le_add_of_nonneg_right (gaussNorm_nonneg g))
    (le_add_of_nonneg_left (gaussNorm_nonneg f)))
  neg' _ := MvPowerSeries.gaussNorm_neg _ _ norm_neg _
  mul_le' f g := MvPowerSeries.gaussNorm_mul_le _ _ _ _ (fun i => (r i).2.le)
    norm_nonneg norm_mul_le IsUltrametricDist.isNonarchimedean_norm norm_zero
    f.hasGaussNorm g.hasGaussNorm
  eq_zero_of_map_eq_zero' f h := toSeries_injective
    ((MvPowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero norm_nonneg
      (fun _ => norm_eq_zero.mp) (fun i => (r i).2) f.hasGaussNorm).mp h)
}

instance : NormedCommRing (MvTate R r) :=
  { (inferInstance : CommRing (MvTate R r)) with
    norm := norm
    dist := fun x y => norm (x - y)
    dist_self := fun x => by change norm (x - x) = 0; rw [sub_self]; exact ringNorm.map_zero'
    dist_comm := fun x y => by change norm (x - y) = norm (y - x); rw [← neg_sub]; exact ringNorm.neg' _
    dist_triangle := fun x y z => by
      change norm (x - z) ≤ norm (x - y) + norm (y - z)
      rw [show x - z = (x - y) + (y - z) by abel]; exact ringNorm.add_le' _ _
    dist_eq := fun x y => by
      change norm (x - y) = norm (-x + y)
      rw [show -x + y = -(x - y) by abel]; exact (ringNorm.neg' _).symm
    eq_of_dist_eq_zero := fun {x y} h => sub_eq_zero.mp (ringNorm.eq_zero_of_map_eq_zero' (x - y) h)
    norm_mul_le := ringNorm.mul_le' }

instance : IsUltrametricDist (MvTate R r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_norm

/-- Radius factor in term norm. -/
def weight (r : σ → Radius) (d : σ →₀ ℕ) : ℝ :=
  d.prod (fun i n => (r i : ℝ)^n)

theorem weight_pos (r : σ → Radius) (d : σ →₀ ℕ) : 0 < weight r d :=
  Finset.prod_pos fun i _ => pow_pos (r i).2 _

@[simp] theorem weight_single (i : σ) (n : ℕ) :
    weight r (Finsupp.single i n) = (r i : ℝ)^n := by simp [weight]

@[simp] theorem weight_zero : weight r 0 = 1 := by simp [weight]

theorem weight_add (d e : σ →₀ ℕ) :
    weight r (d + e) = weight r d * weight r e := by
  classical
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])

@[simp] theorem weight_one (d : σ →₀ ℕ) :
    weight 1 d = 1 := by simp [weight]

theorem norm_coeff_toSeries_mul_weight_le (f : MvTate R r) (d : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff d f.toSeries‖ * weight r d ≤ ‖f‖ :=
  MvPowerSeries.le_gaussNorm _ _ _ f.hasGaussNorm d

/-- Evaluate a coefficient as a continuous linear function of the series. -/
def coeff (d : σ →₀ ℕ) : MvTate R r →L[R] R :=
  LinearMap.mkContinuous
    { toFun := fun f => MvPowerSeries.coeff d f.toSeries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (weight r d)⁻¹ fun f =>
      (le_inv_mul_iff₀ (weight_pos _ _)).mpr ((mul_comm ..).trans_le (norm_coeff_toSeries_mul_weight_le f d))

theorem coeff_def (f : MvTate R r) (d : σ →₀ ℕ) :
    coeff d f = MvPowerSeries.coeff d f.toSeries := rfl

theorem ext {f g : MvTate R r} (h : ∀ d, coeff d f = coeff d g) : f = g :=
  toSeries_injective (MvPowerSeries.ext h)

theorem tendsto_norm_coeff_mul_weight (f : MvTate R r) :
    Tendsto (fun d => ‖coeff d f‖ * weight r d) cofinite (𝓝 0) :=
  f.isRestricted

theorem norm_coeff_le (f : MvTate R r) (d : σ →₀ ℕ) :
    ‖coeff d f‖ * weight r d ≤ ‖f‖ :=
  f.norm_coeff_toSeries_mul_weight_le d

theorem norm_eq (f : MvTate R r) :
    ‖f‖ = ⨆ d, ‖coeff d f‖ * weight r d := rfl

theorem norm_le_iff {f : MvTate R r} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖coeff d f‖ * weight r d ≤ c :=
  ciSup_le_iff f.hasGaussNorm

theorem exists_norm_coeff_mul_weight_eq (f : MvTate R r) : ∃ d, ‖coeff d f‖ * weight r d = ‖f‖ := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  obtain ⟨c, hc, h⟩ := exists_between (norm_pos_iff.mpr hf)
  let F d := ‖coeff d f‖ * weight r d
  have hfin : {d | c ≤ F d}.Finite := by
    simpa [Filter.eventually_cofinite, F] using
      f.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds hc)
  obtain ⟨d₀, hd₀⟩ := not_forall.mp (mt norm_le_iff.mpr h.not_ge)
  obtain ⟨d, hd, hm⟩ := Set.exists_max_image _ F hfin ⟨d₀, le_of_not_ge hd₀⟩
  exact ⟨d, le_antisymm (norm_coeff_le f d) (norm_le_iff.mpr fun j =>
    (le_total c (F j)).elim (hm j) fun h => h.trans hd)⟩

theorem norm_lt_iff {f : MvTate R r} {c : ℝ} :
    ‖f‖ < c ↔ ∀ d, ‖coeff d f‖ * weight r d < c := by
  constructor
  · exact fun h d => lt_of_le_of_lt (norm_coeff_le f d) h
  · obtain ⟨d, hd⟩ := f.exists_norm_coeff_mul_weight_eq
    exact fun h => hd ▸ h d

@[simp] theorem coeff_smul (a : A) (f : MvTate R r) (d : σ →₀ ℕ) :
    coeff d (a • f) = a • coeff d f := rfl

instance {D : Type*} [SeminormedCommRing D] [Algebra D R] [IsBoundedSMul D R] :
    IsBoundedSMul D (MvTate R r) :=
  IsBoundedSMul.of_norm_smul_le fun a f => norm_le_iff.mpr fun d =>
    calc
      _ = ‖a • coeff d f‖ * weight r d := rfl
      _ ≤ (‖a‖ * ‖coeff d f‖) * weight r d :=
        mul_le_mul_of_nonneg_right (norm_smul_le ..) (weight_pos _ _).le
      _ ≤ ‖a‖ * ‖f‖ := (mul_assoc ..).trans_le
        (mul_le_mul_of_nonneg_left (norm_coeff_le ..) (norm_nonneg _))

instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (MvTate R r) :=
  .mk (fun _ _ => norm_smul_le ..)

instance [Nontrivial R] : Nontrivial (MvTate R r) :=
  toSeriesHom.domain_nontrivial

theorem constantHom_injective : Function.Injective (constantHom : R →+* MvTate R r) :=
  fun _ _ h => MvPowerSeries.C_injective (σ := σ) (congrArg toSeries h)

instance (p : ℕ) [CharP R p] : CharP (MvTate R r) p := by
  constructor
  intro n
  rw [← map_natCast (constantHom : R →+* MvTate R r) n,
    map_eq_zero_iff _ constantHom_injective, CharP.cast_eq_zero_iff R p]

/-- Series with given coefficients. -/
def ofCoeff (a : (σ →₀ ℕ) → R)
    (ha : Tendsto (fun d => ‖a d‖ * weight r d) cofinite (𝓝 0)) :
    MvTate R r :=
  ⟨a, ha⟩

@[simp] theorem coeff_ofCoeff (a : (σ →₀ ℕ) → R) (ha) (d : σ →₀ ℕ) :
    coeff d (ofCoeff (r := r) a ha) = a d := rfl

theorem coeff_mul [DecidableEq σ] (d : σ →₀ ℕ) (f g : MvTate R r) :
    coeff d (f * g) = ∑ p ∈ Finset.antidiagonal d, coeff p.1 f * coeff p.2 g :=
  MvPowerSeries.coeff_mul ..

theorem coeff_constantHom [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (constantHom a : MvTate R r) = if d = 0 then a else 0 :=
  MvPowerSeries.coeff_C ..

/-- Monomial as a linear map. -/
def monomial (d : σ →₀ ℕ) : R →ₗ[R] MvTate R r where
  toFun a := ⟨_, MvPowerSeries.isRestricted_monomial _ d a⟩
  map_add' a b := toSeries_injective (map_add (MvPowerSeries.monomial d) a b)
  map_smul' a b := toSeries_injective (map_smul (MvPowerSeries.monomial d) a b)

@[simp] theorem toSeries_monomial (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvTate R r).toSeries = MvPowerSeries.monomial d a := rfl

theorem coeff_monomial [DecidableEq σ] (d e : σ →₀ ℕ) (a : R) :
    coeff d (monomial e a : MvTate R r) = if d = e then a else 0 :=
  MvPowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (d : σ →₀ ℕ) (a : R) :
    ‖(monomial d a : MvTate R r)‖ = ‖a‖ * weight r d := by
  classical
  let f : MvTate R r := monomial d a
  apply le_antisymm
  · rw [norm_le_iff]
    intro e
    rw [coeff_monomial]
    split
    · subst e; exact le_rfl
    · simpa using (mul_nonneg (norm_nonneg a) (weight_pos r d).le)
  · simpa [f, coeff_monomial] using norm_coeff_le f d

theorem monomial_zero (a : R) : (monomial 0 a : MvTate R r) = constantHom a := rfl

theorem norm_constantHom (a : R) : ‖(constantHom a : MvTate R r)‖ = ‖a‖ := by
  rw [← monomial_zero, norm_monomial, weight_zero, mul_one]

theorem norm_one_eq : ‖(1 : MvTate R r)‖ = ‖(1 : R)‖ :=
  norm_constantHom (r := r) 1

instance [NormOneClass R] : NormOneClass (MvTate R r) :=
  ⟨norm_one_eq.trans norm_one⟩

def X (i : σ) : MvTate R r :=
  monomial (Finsupp.single i 1) 1

@[simp] theorem toSeries_X (i : σ) :
    (X i : MvTate R r).toSeries = MvPowerSeries.X i := rfl

theorem coeff_X [DecidableEq σ] (d : σ →₀ ℕ) (i : σ) :
    coeff d (X i : MvTate R r) = if d = Finsupp.single i 1 then 1 else 0 :=
  coeff_monomial d _ _

theorem norm_X_eq (i : σ) :
    ‖(X i : MvTate R r)‖ = ‖(1 : R)‖ * (r i : ℝ) := by simp [X]

@[simp] theorem norm_X [NormOneClass R] (i : σ) :
    ‖(X i : MvTate R r)‖ = (r i : ℝ) := by simp [norm_X_eq]

instance [CompleteSpace R] : CompleteSpace (MvTate R r) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have h (d) : ∃ a, Tendsto (fun n => coeff d (u n)) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete
      ((coeff d : MvTate R r →L[R] R).uniformContinuous.comp_cauchySeq hu)
  choose a ha using h
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ d, ‖coeff d (u n) - a d‖ * weight r d ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn d => le_of_tendsto
      ((tendsto_const_nhds.sub (ha d)).norm.mul tendsto_const_nhds) ?_⟩
    exact (eventually_ge_atTop N).mono fun m hm =>
      (norm_coeff_le (u n - u m) d).trans (by rw [← dist_eq_norm_sub]; exact (hN n hn m hm).le)
  have ah : Tendsto (fun d => ‖a d‖ * weight r d) cofinite (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := near _ (half_pos hε)
    filter_upwards [(u N).tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds (half_pos hε))] with d hd
    change ‖coeff d (u N)‖ * weight r d < ε / 2 at hd
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (weight_pos r d).le)]
    calc
      _ ≤ (‖coeff d (u N)‖ + ‖coeff d (u N) - a d‖) * weight r d :=
        mul_le_mul_of_nonneg_right
          (by simpa using norm_sub_le (coeff d (u N)) (coeff d (u N) - a d))
          (weight_pos r d).le
      _ < ε / 2 + ε / 2 := by rw [add_mul]; exact add_lt_add_of_lt_of_le hd (hN N le_rfl d)
      _ = ε := add_halves _
  refine ⟨ofCoeff a ah, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := near _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (norm_le_iff.mpr (hN n hn)) (half_lt_self hε)

theorem hasSum (f : MvTate R r) :
    HasSum (fun d => monomial d (coeff d f)) f := by
  classical
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hfin : {d | ¬ ‖coeff d f‖ * weight r d < ε}.Finite :=
    f.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop hfin.toFinset] with s hs
  rw [dist_comm, dist_eq_norm_sub, norm_lt_iff]
  intro d
  by_cases hd : d ∈ s
  · simpa [map_sub, map_sum, coeff_monomial, hd] using hε
  · have : ‖coeff d f‖ * weight r d < ε :=
      by_contra fun h => hd (hs (hfin.mem_toFinset.mpr h))
    simpa [map_sub, map_sum, coeff_monomial, hd] using this

section Multiplicative

variable [NormMulClass R]

/-- Products of (lexicographically) maximum leading terms cannot cancel in a product. -/
theorem product_lead (f g : MvTate R r) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ d, ‖coeff d (f * g)‖ * weight r d = ‖f‖ * ‖g‖ ∧
      (d = 0 → ∀ i ≠ 0, ‖coeff i f‖ * weight r i < ‖f‖) := by
  let : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  let w (a : MvTate R r) d := ‖coeff d a‖ * weight r d
  have h (a : MvTate R r) (ha : a ≠ 0) :
      ∃ i, w a i = ‖a‖ ∧ ∀ u, w a u = ‖a‖ → toLex u ≤ toLex i := by
    have hfin : {d | ‖a‖ ≤ w a d}.Finite := by
      simpa [eventually_cofinite, w] using
        a.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds (norm_pos_iff.mpr ha))
    exact Set.exists_max_image {d | w a d = ‖a‖} toLex
      (hfin.subset fun _ h => le_of_eq (Eq.symm h)) a.exists_norm_coeff_mul_weight_eq
  obtain ⟨i, hi, hi'⟩ := h f hf
  obtain ⟨j, hj, hj'⟩ := h g hg
  have pair (u v) (h : u + v = i + j) :
      ‖coeff u f * coeff v g‖ * weight r (i + j) = w f u * w g v := by
    rw [← h, weight_add, norm_mul, mul_mul_mul_comm]
  refine ⟨i + j, ?_, ?_⟩
  · rw [coeff_mul, IsNonarchimedean.apply_sum_eq_of_lt _
      IsUltrametricDist.isNonarchimedean_norm (by simp)
      (k := (i, j)) (Finset.mem_antidiagonal.mpr rfl)]
    · exact (pair i j rfl).trans (congrArg₂ _ hi hj)
    · rintro ⟨u, v⟩ huv hne
      have h : u + v = i + j := Finset.mem_antidiagonal.mp huv
      apply (mul_lt_mul_iff_left₀ (weight_pos r (i + j))).mp
      change ‖coeff u f * coeff v g‖ * _ < ‖coeff i f * coeff j g‖ * _
      rw [pair u v h, pair i j rfl, hi, hj]
      have huv' := mul_le_mul_of_nonneg_left (g.norm_coeff_le v)
        (show 0 ≤ w f u from mul_nonneg (norm_nonneg _) (weight_pos r u).le)
      rcases (show w f u ≤ ‖f‖ from f.norm_coeff_le u).lt_or_eq with hu|hu
      · exact lt_of_le_of_lt huv' (mul_lt_mul_of_pos_right hu (norm_pos_iff.mpr hg))
      rw [hu]
      apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr hf)
      apply lt_of_le_of_ne (g.norm_coeff_le v)
      intro hv
      have h' : toLex u + toLex v = toLex i + toLex j := congrArg toLex h
      rcases (hi' _ hu).lt_or_eq with hu' | hu'
      · exact (add_lt_add_of_lt_of_le hu' (hj' _ hv)).ne h'
      have hui := toLex.injective hu'
      subst u
      exact hne (Prod.ext rfl (add_left_cancel h))
  · intro he u hu
    obtain ⟨rfl, _⟩ := add_eq_zero_iff_of_nonneg (show 0 ≤ i from fun _ => Nat.zero_le _)
      (show 0 ≤ j from fun _ => Nat.zero_le _) |>.mp he
    exact lt_of_le_of_ne (f.norm_coeff_le u) fun h =>
      hu (toLex.injective (le_antisymm (hi' _ h)
        (Finsupp.toLex_monotone (fun _ => Nat.zero_le _))))

instance : NormMulClass (MvTate R r) where
  norm_mul f g := by
    apply le_antisymm (norm_mul_le ..)
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    obtain ⟨d, hd, _⟩ := product_lead f g hf hg
    rw [← hd]
    exact norm_coeff_le ..

variable [Nontrivial R]

theorem coeff_lt_of_isUnit {f : MvTate R r} (hf : IsUnit f)
    {i : σ →₀ ℕ} (hi : i ≠ 0) :
    ‖coeff i f‖ * weight r i < ‖f‖ := by
  classical
  rcases hf with ⟨u, rfl⟩
  obtain ⟨d, hd, hm⟩ := product_lead (u : MvTate R r) ↑u⁻¹ u.ne_zero u⁻¹.ne_zero
  rw [← norm_mul, Units.mul_inv] at hd
  have : d = 0 := by
    by_contra h
    have hz : coeff d (1 : MvTate R r) = 0 := by
      rw [← map_one (constantHom : R →+* MvTate R r), coeff_constantHom, ite_eq_right h]
    rw [hz, norm_zero, zero_mul] at hd
    exact (norm_ne_zero_iff.mpr one_ne_zero) hd.symm
  exact hm this i hi

end Multiplicative

/-- Canonical embedding. We do not add an instance, avoiding
algebra diamonds when coefficients themselves are algebras. -/
def ofMvPolynomial (r : σ → Radius) :
    MvPolynomial σ R →ₐ[R] MvTate R r where
  toFun p := ⟨p, by
    apply tendsto_nhds_of_eventually_eq
    simp only [eventually_cofinite]
    refine p.support.finite_toSet.subset ?_
    intro d hd
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro he
    apply hd
    simp [he]⟩
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' f g := toSeries_injective (MvPolynomial.coe_mul f g)
  map_one' := toSeries_injective MvPolynomial.coe_one
  commutes' a := toSeries_injective (MvPolynomial.coe_C a)

@[simp] theorem toSeries_ofMvPolynomial (p : MvPolynomial σ R) :
    (ofMvPolynomial r p).toSeries = p := rfl

@[simp] theorem coeff_ofMvPolynomial (p : MvPolynomial σ R) (d) :
    coeff d (ofMvPolynomial r p) = p.coeff d := rfl

theorem ofMvPolynomial_C_eq_constantHom (a : R) :
    ofMvPolynomial r (MvPolynomial.C a) = constantHom a :=
  toSeries_injective (MvPolynomial.coe_C a)

@[simp] theorem ofMvPolynomial_X (i : σ) :
    ofMvPolynomial (R := R) r (MvPolynomial.X i) = X i :=
  toSeries_injective (MvPolynomial.coe_X i)

@[simp] theorem ofMvPolynomial_monomial (d : σ →₀ ℕ) (a : R) :
    ofMvPolynomial r (MvPolynomial.monomial d a) = monomial d a :=
  toSeries_injective (MvPolynomial.coe_monomial d a)

theorem ofMvPolynomial_injective :
    Function.Injective (ofMvPolynomial (R := R) r) :=
  fun _ _ h => MvPolynomial.coe_injective σ R (congrArg toSeries h)

theorem denseRange_ofMvPolynomial : DenseRange (ofMvPolynomial (R := R) r) := by
  intro f
  refine mem_closure_of_tendsto f.hasSum (Eventually.of_forall fun s => ?_)
  exact ⟨∑ d ∈ s, MvPolynomial.monomial d (coeff d f), by simp⟩

theorem norm_ofMvPolynomial_le_iff {p : MvPolynomial σ R} {c : ℝ} :
    ‖ofMvPolynomial r p‖ ≤ c ↔ ∀ d, ‖p.coeff d‖ * weight r d ≤ c := norm_le_iff

end MvTate

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.MvTate.Basic


-- >>> OAI.Analysis.Nonarchimedean.MvTate.Map
section
/-!
# Changing coefficients and radii of the Tate algebra

Applying a contractive homomorphism to coefficients and restricting to a smaller
polydisc both define contractive homomorphisms. For finitely many radii below
one the monomial weights tend to zero.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvTate

open Filter
open scoped Topology

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

variable {r s : σ → Radius}

instance [NormOneLeOne R] : NormOneLeOne (MvTate R r) := ⟨norm_one_eq.trans_le norm_one_le⟩

theorem norm_X_le [NormOneLeOne R] (i : σ) :
    ‖(X i : MvTate R r)‖ ≤ r i :=
  (norm_X_eq _).trans_le <| mul_le_of_le_one_left (r i).2.le norm_one_le

/-- Constant embedding. -/
def C :ContractiveHom R (MvTate R r) :=
  ⟨constantHom, fun a => (norm_constantHom a).le⟩

theorem constantHom_eq_C : (constantHom : R →+* MvTate R r) = C.toRingHom := rfl

theorem algebraMap_eq_C {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    algebraMap A (MvTate R r) a = C (algebraMap A R a) := rfl

theorem C_mul (a : R) (f : MvTate R r) : C a * f = a • f :=
  (Algebra.smul_def a f).symm

@[simp] theorem norm_C (a : R) : ‖(C a : MvTate R r)‖ = ‖a‖ := norm_constantHom a

theorem isometry_C : Isometry (C :ContractiveHom R (MvTate R r)) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

theorem C_injective : Function.Injective (C :ContractiveHom R (MvTate R r)) := constantHom_injective

@[simp] theorem toSeries_C (a : R) :
    (C a : MvTate R r).toSeries = MvPowerSeries.C a := rfl

theorem coeff_C [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (C a : MvTate R r) = if d = 0 then a else 0 := coeff_constantHom d a

theorem ofMvPolynomial_C (a : R) :
    ofMvPolynomial r (MvPolynomial.C a) = C a := ofMvPolynomial_C_eq_constantHom a

@[simp] theorem coeff_C_mul (d : σ →₀ ℕ) (a : R) (f : MvTate R r) :
    coeff d (C a * f) = a * coeff d f := by rw [C_mul, coeff_smul, smul_eq_mul]

@[simp] theorem coeff_mul_C (d : σ →₀ ℕ) (a : R) (f : MvTate R r) :
    coeff d (f * C a) = coeff d f * a := by rw [mul_comm, coeff_C_mul, mul_comm]

theorem monomial_eq (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvTate R r) = C a * ∏ i ∈ d.support, X i ^ d i := by
  simpa only [ofMvPolynomial_monomial, map_mul, ofMvPolynomial_C, Finsupp.prod, map_prod,
    map_pow, ofMvPolynomial_X] using
      congrArg (ofMvPolynomial r) (MvPolynomial.monomial_eq (σ := σ) (s := d) (a := a))

/-- Projection to the constant term. -/
def constantCoeff :ContractiveHom (MvTate R r) R :=
  ⟨MvPowerSeries.constantCoeff.comp toSeriesHom, fun f =>
    show ‖coeff 0 f‖ ≤ _ by simpa using norm_coeff_le f 0⟩

theorem coeff_zero_eq (f : MvTate R r) :
    coeff 0 f = constantCoeff f := rfl

@[simp] theorem constantCoeff_toSeries (f : MvTate R r) :
    MvPowerSeries.constantCoeff f.toSeries = constantCoeff f := rfl

@[simp] theorem constantCoeff_ofMvPolynomial (p : MvPolynomial σ R) :
    constantCoeff (ofMvPolynomial r p) = MvPolynomial.constantCoeff p := rfl

@[simp] theorem constantCoeff_C (a : R) :
    constantCoeff (C a : MvTate R r) = a := by
  classical
  rw [← coeff_zero_eq, coeff_C, ite_eq_left rfl]

@[simp] theorem constantCoeff_comp_C :
    constantCoeff.comp (C :ContractiveHom R (MvTate R r)) =
      .id R := ContractiveHom.ext (constantCoeff_C (r := r))

@[simp] theorem constantCoeff_X (i : σ) :
    constantCoeff (X i : MvTate R r) = 0 := by
  classical
  rw [← coeff_zero_eq, coeff_X, ite_eq_right (Ne.symm (by simp))]

@[simp] theorem constantCoeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvTate R r) :
    constantCoeff (a • f) = a • constantCoeff f := rfl

@[simp] theorem constantCoeff_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    constantCoeff (algebraMap A (MvTate R r) a) = algebraMap A R a :=
  constantCoeff_C _

theorem weight_mono (d : σ →₀ ℕ) : Monotone (fun r => weight r d) :=
  fun r _ h => Finset.prod_le_prod₀
    (fun i _ => pow_nonneg (r i).2.le _)
    fun i _ => pow_le_pow_left₀ (r i).2.le (h i) _

/-- Build a contracting homomorphism into the Tate algebra, from series data. -/
def mkHom {D : Type*} [SeminormedRing D] (f : D →+* MvPowerSeries σ R)
    (hb : ∀ a d, ‖MvPowerSeries.coeff d (f a)‖ * weight r d ≤ ‖a‖)
    (ht : ∀ a, Tendsto (fun d => ‖MvPowerSeries.coeff d (f a)‖ * weight r d)
      cofinite (𝓝 0)) :ContractiveHom D (MvTate R r) where
  toFun a := ⟨f a, ht a⟩
  map_zero' := toSeries_injective (map_zero f)
  map_one' := toSeries_injective (map_one f)
  map_add' a b := toSeries_injective (map_add f a b)
  map_mul' a b := toSeries_injective (map_mul f a b)
  norm_le' a := norm_le_iff.mpr (hb a)

@[simp] theorem toSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* MvPowerSeries σ R) (hb ht) (a) :
    (mkHom (r := r) f hb ht a).toSeries = f a := rfl

/-- Restriction to a smaller closed disc. -/
def restrict (h : s ≤ r) :ContractiveHom (MvTate R r) (MvTate R s) :=
  mkHom toSeriesHom
    (fun f d => (mul_le_mul_of_nonneg_left (weight_mono d h) (norm_nonneg _)).trans
      (norm_coeff_le f d))
    fun f => squeeze_zero (fun d => mul_nonneg (norm_nonneg _) (weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_left (weight_mono d h) (norm_nonneg _)) f.tendsto_norm_coeff_mul_weight

section

variable (h : s ≤ r)

@[simp] theorem toSeries_restrict (f : MvTate R r) :
    (restrict h f).toSeries = f.toSeries := rfl

@[simp] theorem coeff_restrict (f : MvTate R r) (d) :
    coeff d (restrict h f) = coeff d f := rfl

@[simp] theorem constantCoeff_restrict (f : MvTate R r) :
    constantCoeff (restrict h f) = constantCoeff f := rfl

theorem restrict_injective :
    Function.Injective (restrict (R := R) h) :=
  fun _ _ e => toSeries_injective (congrArg (toSeries (r := s)) e)

@[simp] theorem restrict_C (a : R) :
    restrict h (C a) = C a := rfl

@[simp] theorem restrict_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    restrict (R := R) h (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem restrict_monomial (d) (a : R) :
    restrict h (monomial d a) = monomial d a := rfl

@[simp] theorem restrict_X (i : σ) :
    restrict (R := R) h (X i) = X i := rfl

@[simp] theorem restrict_ofMvPolynomial (p : MvPolynomial σ R) :
    restrict h (ofMvPolynomial r p) = ofMvPolynomial s p := rfl

@[simp] theorem restrict_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvTate R r) :
    restrict h (a • f) = a • restrict h f := rfl

@[simp] theorem restrict_refl :
    restrict (R := R) (le_refl r) = .id _ := rfl

@[simp] theorem restrict_comp {t} (h' : t ≤ s) :
    (restrict h').comp (restrict (R := R) h) = restrict (h'.trans h) := rfl

end

variable (φ :ContractiveHom R S)

/-- Map coefficients. -/
def map :ContractiveHom (MvTate R r) (MvTate S r) :=
  mkHom ((MvPowerSeries.map φ.toRingHom).comp toSeriesHom)
    (fun f d => (mul_le_mul_of_nonneg_right (φ.norm_le (coeff d f))
      (weight_pos _ _).le).trans (norm_coeff_le f d))
    fun f => squeeze_zero (fun d => mul_nonneg (norm_nonneg _) (weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_right (φ.norm_le (coeff d f)) (weight_pos _ _).le)
      f.tendsto_norm_coeff_mul_weight

@[simp] theorem toSeries_map (f : MvTate R r) :
    (map φ f).toSeries = MvPowerSeries.map φ.toRingHom f.toSeries := rfl

@[simp] theorem coeff_map (f : MvTate R r) (d) :
    coeff d (map φ f) = φ (coeff d f) := rfl

@[simp] theorem constantCoeff_map (f : MvTate R r) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

@[simp] theorem map_C (a : R) :
    map (r := r) φ (C a) = C (φ a) :=
  toSeries_injective (MvPowerSeries.map_C ..)

@[simp] theorem map_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    map (r := r) φ (algebraMap _ _ a) = C (φ (algebraMap _ _ a)) := map_C φ _

@[simp] theorem map_monomial (d) (a : R) :
    map (r := r) φ (monomial d a) = monomial d (φ a) :=
  toSeries_injective (MvPowerSeries.map_monomial ..)

@[simp] theorem map_X (i : σ) :
    map (r := r) φ (X i) = X i :=
  toSeries_injective (MvPowerSeries.map_X ..)

@[simp] theorem map_ofMvPolynomial (p : MvPolynomial σ R) :
    map φ (ofMvPolynomial r p) =
      ofMvPolynomial r (MvPolynomial.map φ.toRingHom p) := by apply MvTate.ext; intro d; simp [MvPolynomial.coeff_map]

@[simp] theorem map_smulₛₗ (a : R) (f : MvTate R r) :
    map φ (a • f) = φ a • map φ f := by rw [← C_mul, map_mul, map_C, C_mul]

theorem map_restrict (h : s ≤ r) (f : MvTate R r) :
    map φ (restrict h f) = restrict h (map φ f) := rfl

@[simp] theorem map_id : map (r := r) (ContractiveHom.id R) = .id _ := rfl

theorem map_comp (ψ :ContractiveHom S T) :
    map (r := r) (ψ.comp φ) = (map ψ).comp (map φ) := rfl

variable {φ}

theorem map_injective (h : Function.Injective φ) :
    Function.Injective (map (r := r) φ) := by
  intro f g he
  apply MvTate.ext; intro d
  apply h
  rw [← coeff_map, ← coeff_map, he]

theorem isometry_map (h : Isometry φ) :
    Isometry (map (r := r) φ) := by
  rw [AddMonoidHomClass.isometry_iff_norm] at h ⊢
  intro f
  simp only [norm_eq, coeff_map, h]

theorem denseRange_map (h : DenseRange φ) :
    DenseRange (map (r := r) φ) := by
  intro f
  refine denseRange_ofMvPolynomial.induction_on f isClosed_closure ?_
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [ofMvPolynomial_C]
    refine h.induction_on a (isClosed_closure.preimage C.continuous) fun b => ?_
    exact subset_closure ⟨C b, map_C ..⟩
  | add p q hp hq =>
    rw [map_add]
    exact (map φ).toRingHom.range.topologicalClosure.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, ofMvPolynomial_X]
    exact (map φ).toRingHom.range.topologicalClosure.mul_mem hp
      (subset_closure ⟨X i, map_X ..⟩)

/-- Map an isometric isomorphism. -/
def mapEquiv (φ :IsometricRingEquiv R S) :IsometricRingEquiv (MvTate R r) (MvTate S r) :=
  .ofHomInv (map φ.hom) (map φ.symm.hom)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp] theorem mapEquiv_apply (φ :IsometricRingEquiv R S) (f : MvTate R r) :
    mapEquiv φ f = map φ.hom f := rfl

@[simp] theorem mapEquiv_symm (φ :IsometricRingEquiv R S) :
    (mapEquiv (r := r) φ).symm = mapEquiv φ.symm := rfl

/-! ## Decay of monomial weights -/

theorem weight_const (r : Radius) (d : σ →₀ ℕ) :
    weight (fun _ => r) d = (r : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

variable [Finite σ]

/-- Choose a common upper bound below one. -/
theorem exists_radius_lt_one {x : σ → ℝ} (h : ∀ i, x i < 1) :
    ∃ t : Radius, t < 1 ∧ ∀ i, x i ≤ t := by
  let s := insert (0:ℝ) (Set.range x)
  obtain ⟨a, ha, hm⟩ := Set.exists_max_image s id ((Set.finite_range _).insert 0)
    ⟨0, Set.mem_insert _ _⟩
  have : a < 1 := by
    rcases ha with rfl | ⟨i, rfl⟩
    · exact one_pos
    · exact h i
  obtain ⟨b, hb, hb'⟩ := exists_between this
  exact ⟨⟨b, lt_of_le_of_lt (hm _ (Set.mem_insert _ _)) hb⟩,
    hb', fun i => (hm _ (Or.inr ⟨i, rfl⟩)).trans hb.le⟩

private theorem tendsto_degree :
    Tendsto (Finsupp.degree : (σ →₀ ℕ) → ℕ) cofinite atTop :=
  tendsto_atTop.2 fun n =>
    (Finsupp.finite_of_degree_le n).subset (fun d h => show d.degree ≤ n from le_of_not_ge h)

theorem tendsto_weight (hr : ∀ i, r i < 1) :
    Tendsto (weight r) cofinite (𝓝 0) := by
  obtain ⟨t, ht, h⟩ := exists_radius_lt_one (x := fun i => r i) hr
  refine squeeze_zero (fun d => (weight_pos _ d).le)
    (fun d => weight_mono d (show r ≤ (fun _ => t) from h)) ?_
  simp only [weight_const]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one t.2.le ht).comp tendsto_degree

end OAI.Analysis.Nonarchimedean.MvTate
end
-- <<< OAI.Analysis.Nonarchimedean.MvTate.Map


-- >>> OAI.Analysis.Nonarchimedean.MvBoundedSeries.Restriction
section
/-!
# Bounded series on smaller polydiscs

The unit Tate algebra embeds isometrically into the algebra of bounded series.
For finitely many variables a bounded series restricts to each strictly smaller
polydisc. The Gauss norms on these polydiscs recover the supremum norm in the
limit as the radii tend to one.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]

open Filter
open scoped Topology

/-- Embedding of unit Tate algebra. -/
def ofTate :ContractiveHom (MvTate R (1 : σ → Radius)) (MvBoundedSeries σ R) :=
  mkHom MvTate.toSeriesHom fun f d => by
    change ‖MvTate.coeff d f‖ ≤ _
    simpa only [MvTate.weight_one, mul_one] using f.norm_coeff_le d

@[simp] theorem coeff_ofTate (f : MvTate R (1 : σ → Radius)) (d) :
    coeff d (ofTate f) = MvTate.coeff d f := rfl

@[simp] theorem toSeries_ofTate (f : MvTate R (1 : σ → Radius)) :
    (ofTate f).toSeries = f.toSeries := rfl

@[simp] theorem constantCoeff_ofTate (f : MvTate R (1 : σ → Radius)) :
    constantCoeff (ofTate f) = MvTate.constantCoeff f := rfl

@[simp] theorem ofTate_C (a : R) : ofTate (σ := σ) (MvTate.C a) = C a := rfl

@[simp] theorem ofTate_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    ofTate (σ := σ) (R := R) (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem ofTate_monomial (d) (a : R) :
    ofTate (σ := σ) (MvTate.monomial d a) = monomial d a := rfl

@[simp] theorem ofTate_X (i : σ) : ofTate (R := R) (MvTate.X i) = X i := rfl

@[simp] theorem norm_ofTate (f : MvTate R (1 : σ → Radius)) : ‖ofTate f‖ = ‖f‖ := by
  simp [norm_eq, MvTate.norm_eq]

theorem isometry_ofTate : Isometry (ofTate (σ := σ) (R := R)) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_ofTate

theorem map_ofTate (φ :ContractiveHom R S) (f : MvTate R (1 : σ → Radius)) :
    map φ (ofTate f) = ofTate (MvTate.map φ f) := rfl

variable [Finite σ] {r s : σ → Radius}

variable (hr : ∀ i, r i < 1)

/-- Restriction to a smaller closed disc. -/
def restrict :ContractiveHom (MvBoundedSeries σ R) (MvTate R r) :=
  MvTate.mkHom toSeriesHom
    (fun f d => by
      have : MvTate.weight r d ≤ 1 :=
        (MvTate.weight_mono d (show r ≤ 1 from fun i => (hr i).le)).trans_eq
          (MvTate.weight_one d)
      exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (norm_coeff_le f d))
    fun f => squeeze_zero
      (fun d => mul_nonneg (norm_nonneg _) (MvTate.weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_right (norm_coeff_le f d) (MvTate.weight_pos _ d).le)
      (by simpa using (MvTate.tendsto_weight hr).const_mul ‖f‖)

@[simp] theorem coeff_restrict (f : MvBoundedSeries σ R) (d) :
    MvTate.coeff d (restrict hr f) = coeff d f := rfl

@[simp] theorem toSeries_restrict (f : MvBoundedSeries σ R) :
    (restrict hr f).toSeries = f.toSeries := rfl

@[simp] theorem constantCoeff_restrict (f : MvBoundedSeries σ R) :
    MvTate.constantCoeff (restrict hr f) = constantCoeff f := rfl

theorem restrict_injective :
    Function.Injective (restrict (R := R) hr) :=
  fun _ _ h => toSeries_injective (congrArg MvTate.toSeries h)

@[simp] theorem restrict_C (a : R) : restrict hr (C a) = MvTate.C a := rfl

@[simp] theorem restrict_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    restrict (R := R) hr (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem restrict_monomial (d) (a : R) :
    restrict hr (monomial d a) = MvTate.monomial d a := rfl

@[simp] theorem restrict_X (i : σ) : restrict (R := R) hr (X i) = MvTate.X i := rfl

@[simp] theorem restrict_ofTate (f : MvTate R 1) :
    restrict hr (ofTate f) = MvTate.restrict (fun i => (hr i).le) f := rfl

theorem restrict_map (φ :ContractiveHom R S) (f : MvBoundedSeries σ R) :
    restrict hr (map φ f) = MvTate.map φ (restrict hr f) := rfl

@[simp] theorem restrict_restrict (hs : s ≤ r) (f : MvBoundedSeries σ R) :
    MvTate.restrict hs (restrict hr f) = restrict (fun i => (hs i).trans_lt (hr i)) f := rfl

theorem tendsto_norm_restrict {ι : Type*} {l : Filter ι}
    (t : ι → Radius) (ht : ∀ i, t i < 1) (h : Tendsto (fun i => (t i : ℝ)) l (𝓝 1))
    (f : MvBoundedSeries σ R) :
    Tendsto (fun i => ‖restrict (r := fun _ => t i) (fun _ => ht i) f‖) l (𝓝 ‖f‖) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨d, hd⟩ : ∃ d, b < ‖coeff d f‖ := by
      by_contra! h
      exact hb.not_ge (norm_le_iff.mpr h)
    have m : Tendsto (fun i => ‖coeff d f‖ * MvTate.weight (fun _ => t i) d) l
        (𝓝 ‖coeff d f‖) := by
      simpa [MvTate.weight_const] using (h.pow d.degree).const_mul ‖coeff d f‖
    filter_upwards [m.eventually (lt_mem_nhds hd)] with i hi using
      lt_of_lt_of_le hi (MvTate.norm_coeff_le (restrict (r := fun _ => t i) (fun _ => ht i) f) d)
  · exact fun _ hb => Eventually.of_forall fun i => ((restrict _).norm_le f).trans_lt hb

theorem norm_le_restrict_iff {f : MvBoundedSeries σ R} {b : ℝ} :
    ‖f‖ ≤ b ↔ ∀ (t : Radius) (ht : t < 1),
      ‖restrict (r := fun _ => t) (fun _ => ht) f‖ ≤ b := by
  refine ⟨fun h t ht => ((restrict _).norm_le f).trans h, fun h => ?_⟩
  obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 from one_pos)
  exact le_of_tendsto
    (tendsto_norm_restrict (fun i => ⟨u i, (hu i).1⟩) (fun i => (hu i).2) hu' f)
    (Eventually.of_forall fun _ => h _ _)

instance [NormMulClass R] : NormMulClass (MvBoundedSeries σ R) where
  norm_mul f g := by
    obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 from one_pos)
    have h := tendsto_norm_restrict (R := R) (σ := σ)
      (fun i => ⟨u i, (hu i).1⟩) (fun i => (hu i).2) hu'
    apply tendsto_nhds_unique (h (f * g))
    simp only [map_mul, norm_mul]
    exact (h f).mul (h g)

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.MvBoundedSeries.Restriction


-- >>> OAI.Analysis.Nonarchimedean.MvTate.Evaluation
section
/-!
# Evaluation on a closed polydisc

A contractive coefficient map to a complete target and a tuple in the closed
polydisc determine a unique contractive homomorphism. The proof extends
polynomial evaluation by continuity.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvTate

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S]
  [NormedCommRing T]

variable {r : σ → Radius}

theorem coeff_mul_monomial (d e : σ →₀ ℕ) (f : MvTate R r) (a : R) :
    coeff d (f * monomial e a) = if e ≤ d then coeff (d - e) f * a else 0 := by
  rw [coeff_def, toSeries_mul, toSeries_monomial, MvPowerSeries.coeff_mul_monomial, coeff_def]

theorem norm_mul_monomial_one (e : σ →₀ ℕ) (f : MvTate R r) :
    ‖f * monomial e 1‖ = ‖f‖ * weight r e := by
  classical
  apply le_antisymm
  · rw [norm_le_iff]
    intro d
    rw [coeff_mul_monomial]
    split
    next h =>
      obtain ⟨d, rfl⟩ := exists_add_of_le h
      rw [add_comm, add_tsub_cancel_right, mul_one, weight_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_coeff_le ..) (weight_pos ..).le
    next =>
      rw [norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (weight_pos ..).le
  · obtain ⟨d, hd⟩ := f.exists_norm_coeff_mul_weight_eq
    have h := norm_coeff_le (f * monomial e 1) (d + e)
    rw [coeff_mul_monomial, ite_eq_left le_add_self, add_tsub_cancel_right,
      mul_one, weight_add, ← mul_assoc, hd] at h
    exact h

@[simp] theorem norm_mul_X (i : σ) (f : MvTate R r) :
    ‖f * X i‖ = ‖f‖ * (r i : ℝ) := by simp [X, norm_mul_monomial_one]

theorem norm_monomial_add (d : σ →₀ ℕ) (a : R) (f : MvTate R r) (h : coeff d f = 0) :
    ‖monomial d a + f‖ = max ‖(monomial d a : MvTate R r)‖ ‖f‖ := by
  classical
  apply le_antisymm (isNonarchimedean_norm _ _)
  have hm : ‖(monomial d a : MvTate R r)‖ ≤ ‖monomial d a + f‖ := by
    rw [norm_monomial]
    have h' := norm_coeff_le (monomial d a + f) d
    rw [map_add, h, add_zero, coeff_monomial, ite_eq_left rfl] at h'
    exact h'
  refine max_le hm ?_
  have h' := isNonarchimedean_norm (-monomial d a) (monomial d a + f)
  rw [neg_add_cancel_left, norm_neg, max_eq_right hm] at h'
  exact h'

/-- Polynomial induction keeping exact Gauss norm control. -/
theorem induction_polynomial (r : σ → Radius)
    {motive : MvPolynomial σ R → Prop} (p : MvPolynomial σ R)
    (C : ∀ a, motive (MvPolynomial.C a))
    (add : ∀ p q,
      ‖ofMvPolynomial r (p + q)‖ = max ‖ofMvPolynomial r p‖ ‖ofMvPolynomial r q‖ →
      motive p → motive q → motive (p + q))
    (mul_X : ∀ p i, motive p → motive (p * MvPolynomial.X i)) :
    motive p := by
  induction p using MvPolynomial.induction_on'' with
  | C a => exact C a
  | monomial_add d a p hd _ hp hm =>
    refine add _ _ ?_ hm hp
    rw [map_add, ofMvPolynomial_monomial]
    apply norm_monomial_add
    rw [coeff_ofMvPolynomial]
    exact not_not.mp (mt MvPolynomial.mem_support_iff.mpr hd)
  | mul_X p i hp => exact mul_X p i hp

/-- Closed induction, with no loss on Gauss norm at the addition step. -/
theorem induction_on {motive : MvTate R r → Prop} (f : MvTate R r)
    (closed : IsClosed {f | motive f})
    (C : ∀ a, motive (C a))
    (add : ∀ f g, ‖f + g‖ = max ‖f‖ ‖g‖ → motive f → motive g → motive (f + g))
    (mul_X : ∀ f i, motive f → motive (f * X i)) : motive f := by
  refine denseRange_ofMvPolynomial.induction_on f closed fun p => ?_
  induction p using induction_polynomial (R := R) r with
  | C a => rw [ofMvPolynomial_C]; exact C a
  | add p q h hp hq => rw [map_add] at h ⊢; exact add _ _ h hp hq
  | mul_X p i hp => rw [map_mul, ofMvPolynomial_X]; exact mul_X _ _ hp

/-- Equality criterion. -/
theorem hom_ext {D : Type*} [NormedRing D] {f g :ContractiveHom (MvTate R r) D}
    (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  apply ContractiveHom.ext
  intro t
  induction t using induction_on with
  | closed => exact isClosed_eq f.continuous g.continuous
  | C a => exact hC a
  | add _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul_X _ _ hx => rw [map_mul, map_mul, hx, hX]

variable [IsUltrametricDist S] (φ :ContractiveHom R S) (x : σ → S) (hx : ∀ i, ‖x i‖ ≤ (r i : ℝ))

include hx in
theorem norm_eval₂Hom_le (p : MvPolynomial σ R) :
    ‖MvPolynomial.eval₂Hom φ.toRingHom x p‖ ≤ ‖ofMvPolynomial r p‖ := by
  induction p using induction_polynomial (R := R) r with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, ofMvPolynomial_C, norm_C]
    exact φ.norm_le a
  | add p q h hp hq =>
    rw [map_add, h]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max hp hq)
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, ofMvPolynomial_X, norm_mul_X]
    exact (norm_mul_le ..).trans (mul_le_mul hp (hx i) (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace S]

include hx in
theorem exists_eval₂ :
    ∃ f :ContractiveHom (MvTate R r) S,
      ∀ p, f (ofMvPolynomial r p) = MvPolynomial.eval₂Hom φ.toRingHom x p := by
  let : SeminormedRing (MvPolynomial σ R) :=
    .induced _ _ (ofMvPolynomial r)
  let i :ContractiveHom (MvPolynomial σ R) (MvTate R r) :=
    ⟨(ofMvPolynomial r).toRingHom, fun _ => le_rfl⟩
  let f :ContractiveHom (MvPolynomial σ R) S :=
    ⟨MvPolynomial.eval₂Hom φ.toRingHom x, norm_eval₂Hom_le φ x hx⟩
  have hi : Isometry i := fun _ _ => rfl
  exact ⟨_, f.extendOfDense_apply i hi denseRange_ofMvPolynomial⟩

/-- Evaluate on a closed disc. -/
def eval₂ :ContractiveHom (MvTate R r) S :=
  (exists_eval₂ φ x hx).choose

@[simp] theorem eval₂_ofMvPolynomial (p : MvPolynomial σ R) :
    eval₂ φ x hx (ofMvPolynomial r p) = MvPolynomial.eval₂Hom φ.toRingHom x p :=
  (exists_eval₂ φ x hx).choose_spec p

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a := by
  rw [← ofMvPolynomial_C, eval₂_ofMvPolynomial, MvPolynomial.eval₂Hom_C]
  rfl

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C φ x hx _

@[simp] theorem eval₂_X (i : σ) : eval₂ φ x hx (X i) = x i := by
  rw [← ofMvPolynomial_X, eval₂_ofMvPolynomial, MvPolynomial.eval₂Hom_X']

theorem eval₂_monomial (d) (a : R) :
    eval₂ φ x hx (monomial d a) = φ a * ∏ i ∈ d.support, x i ^ d i := by
  simp [monomial_eq]

theorem hasSum_eval₂ (f : MvTate R r) :
    HasSum (fun d => φ (coeff d f) * ∏ i ∈ d.support, x i ^ d i) (eval₂ φ x hx f) := by
  simpa only [Function.comp_def, eval₂_monomial] using f.hasSum.map (eval₂ φ x hx) (map_continuous _)

theorem comp_eval₂ [IsUltrametricDist T] [CompleteSpace T] (ψ :ContractiveHom S T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (fun i => ψ (x i)) (fun i => (ψ.norm_le _).trans (hx i)) := by
  apply hom_ext <;> simp

theorem eval₂_comp_restrict {s} (hrs : r ≤ s) :
    (eval₂ φ x hx).comp (restrict hrs) =
      eval₂ φ x (fun i => (hx i).trans (hrs i)) := by
  apply hom_ext <;> simp

theorem eval₂_comp_map [IsUltrametricDist T] (ψ :ContractiveHom T R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_zero (h) :
    eval₂ (r := r) φ (fun _ => 0) h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_C_X [CompleteSpace R] (h) :
    eval₂ (C :ContractiveHom R (MvTate R r)) X h = ContractiveHom.id (MvTate R r) := by
  apply hom_ext <;> simp

end OAI.Analysis.Nonarchimedean.MvTate
end
-- <<< OAI.Analysis.Nonarchimedean.MvTate.Evaluation


-- >>> OAI.Analysis.Nonarchimedean.MvBoundedSeries.Evaluation
section
/-!
# Evaluation of bounded series on the open unit polydisc

A finite tuple of elements with norm strictly below one gives an evaluation
map by restriction to a smaller closed polydisc. Decomposition into a constant
and multiples of the variables gives uniqueness among contractive maps.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem coeff_mul_X (d) (f : MvBoundedSeries σ R) (i : σ) :
    coeff d (f * X i) =
      if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) f else 0 := by
  rw [coeff_def, toSeries_mul, X, toSeries_monomial, MvPowerSeries.coeff_mul_monomial]
  simp [coeff_def]

theorem decompose [Fintype σ] (f : MvBoundedSeries σ R) :
    ∃ g : σ → MvBoundedSeries σ R, (∀ i, ‖g i‖ ≤ ‖f‖) ∧
      f = C (constantCoeff f) + ∑ i, g i * X i := by
  classical
  have h (d : σ →₀ ℕ) :
      ∃ j : Option σ, d ≠ 0 → ∃ i, j = some i ∧ Finsupp.single i 1 ≤ d := by
    by_cases hd : d = 0
    · exact ⟨none, fun h => (h hd).elim⟩
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      exact ⟨some i, fun _ => ⟨i, rfl,
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩⟩
  choose j hj using h
  let a i d := if j (d + Finsupp.single i 1) = some i then coeff (d + Finsupp.single i 1) f else 0
  have ha i d : ‖a i d‖ ≤ ‖f‖ := by
    unfold a; split
    · exact norm_coeff_le ..
    · simp
  refine ⟨fun i => ofCoeff _ ⟨_, ha i⟩, fun i => norm_le_iff.mpr (ha i), ?_⟩
  apply MvBoundedSeries.ext; intro d
  rw [map_add, coeff_C, map_sum]
  split
  · subst d; simp [coeff_zero_eq]
  next hd =>
    obtain ⟨i, hi, hle⟩ := hj d hd
    rw [zero_add, Finset.sum_eq_single i, coeff_mul_X, ite_eq_left hle, coeff_ofCoeff]
    · simp [a, tsub_add_cancel_of_le hle, hi]
    · intro k _ hk
      rw [coeff_mul_X]
      split
      next hk' =>
        rw [coeff_ofCoeff]
        simp [a, tsub_add_cancel_of_le hk', hi, Ne.symm hk]
      rfl
    · simp

variable [Finite σ]

open IsUltrametricDist

private theorem norm_step (f g :ContractiveHom (MvBoundedSeries σ R) S)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hC : ∀ a, ‖f (C a) - g (C a)‖ ≤ c * ‖a‖)
    (hX : ∀ i, ‖f (X i) - g (X i)‖ ≤ c)
    (t : Radius) (ht : ∀ i, ‖f (X i)‖ ≤ t)
    (h : ∀ s, ‖f s - g s‖ ≤ b * ‖s‖)
    (s : MvBoundedSeries σ R) :
    ‖f s - g s‖ ≤ max c (b * t) * ‖s‖ := by
  let := Fintype.ofFinite σ
  obtain ⟨a, ha, hs⟩ := s.decompose
  conv_lhs => rw [hs]
  rw [map_add, map_add, map_sum, map_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (hC _).trans (mul_le_mul (le_max_left ..) (constantCoeff.norm_le _)
      (norm_nonneg _) (le_max_of_le_left hc))
  · apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (le_max_of_le_left hc) (norm_nonneg _))
    intro i _
    rw [map_mul, map_mul, ← sub_add_sub_cancel (f (a i) * _) (g (a i) * f (X i)) _,
      ← sub_mul, ← mul_sub]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))

    · calc
        _ ≤ (b * ‖s‖) * t := mul_le_mul
          ((h _).trans (mul_le_mul_of_nonneg_left (ha _) hb)) (ht _)
          (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
        _ ≤ _ := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul ((hX i).trans (le_max_left ..)) ((g.norm_le _).trans (ha _))
        (norm_nonneg _) (le_max_of_le_left hc)

/-- Two maps are close provided they are close on constants and variables
and the first sends variables to elements of norm strictly less than one. -/
theorem norm_sub_le_of_lt (f g :ContractiveHom (MvBoundedSeries σ R) S)
    (hf : ∀ i, ‖f (X i)‖ < 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ a, ‖f (C a) - g (C a)‖ ≤ c * ‖a‖)
    (hX : ∀ i, ‖f (X i) - g (X i)‖ ≤ c)
    (s : MvBoundedSeries σ R) :
    ‖f s - g s‖ ≤ c * ‖s‖ := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hf
  have h (n : ℕ) (a) : ‖f a - g a‖ ≤ max c ((t : ℝ)^n) * ‖a‖ := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, sub_eq_add_neg]
      exact ((norm_add_le_max ..).trans (max_le (f.norm_le _) ((norm_neg _).trans_le (g.norm_le _)))).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_right ..))
    | succ n ih =>
      apply (norm_step f g hc (le_max_of_le_left hc) hC hX t ht' ih a).trans
      rw [pow_succ, max_mul_of_nonneg _ _ t.2.le, ← max_assoc,
        max_eq_left (mul_le_of_le_one_right hc ht.le)]
  have m := ((tendsto_const_nhds (x := c)).max
    (tendsto_pow_atTop_nhds_zero_of_lt_one t.2.le ht)).mul_const ‖s‖
  rw [max_eq_left hc] at m
  exact ge_of_tendsto m (Filter.Eventually.of_forall fun n => h n s)

theorem hom_ext {f g :ContractiveHom (MvBoundedSeries σ R) S}
    (hf : ∀ i, ‖f (X i)‖ < 1)
    (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  apply ContractiveHom.ext
  intro s
  have h := norm_sub_le_of_lt f g hf le_rfl (by simp [hC]) (by simp [hX]) s
  simpa [sub_eq_zero] using h

variable [CompleteSpace S] (φ :ContractiveHom R S) (x : σ → S) (hx : ∀ i, ‖x i‖ < 1)

include hx in
theorem exists_eval₂ :
    ∃ f :ContractiveHom (MvBoundedSeries σ R) S, (∀ a, f (C a) = φ a) ∧ (∀ i, f (X i) = x i) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hx
  refine ⟨(MvTate.eval₂ (r := fun _ => t) φ x ht').comp (restrict (fun _ => ht)), ?_⟩
  simp

/-- Map coefficients by `φ` and evaluate the resulting series at `x`. -/
def eval₂ :ContractiveHom (MvBoundedSeries σ R) S := (exists_eval₂ φ x hx).choose

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  (exists_eval₂ φ x hx).choose_spec.1 a

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C ..

@[simp] theorem eval₂_X (i : σ) : eval₂ φ x hx (X i) = x i :=
  (exists_eval₂ φ x hx).choose_spec.2 i

theorem eval₂_comp_restrict {r : σ → Radius} (hr : ∀ i, r i < 1)
    (h : ∀ i, ‖x i‖ ≤ (r i : ℝ)) :
    (MvTate.eval₂ φ x h).comp (restrict hr) = eval₂ φ x (fun i => (h i).trans_lt (hr i)) := by
  apply hom_ext
  · intro i; simp; exact (h i).trans_lt (hr i)
  · simp
  · simp

theorem eval₂_comp_ofTate :
    (eval₂ φ x hx).comp ofTate = MvTate.eval₂ φ x (fun i => (hx i).le) := by
  apply MvTate.hom_ext <;> simp

@[simp] theorem eval₂_ofTate (f : MvTate R 1) :
    eval₂ φ x hx (ofTate f) = MvTate.eval₂ φ x (fun i => (hx i).le) f :=
  DFunLike.congr_fun (eval₂_comp_ofTate φ x hx) f

theorem eval₂_monomial (d) (a : R) :
    eval₂ φ x hx (monomial d a) = φ a * ∏ i ∈ d.support, x i ^ d i := by
  rw [← ofTate_monomial, eval₂_ofTate, MvTate.eval₂_monomial]

theorem hasSum_eval₂ (f : MvBoundedSeries σ R) :
    HasSum (fun d => φ (coeff d f) * ∏ i ∈ d.support, x i ^ d i) (eval₂ φ x hx f) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hx
  rw [← eval₂_comp_restrict φ x (r := fun _ => t) (fun _ => ht) ht', ContractiveHom.comp_apply]
  simpa only [coeff_restrict] using
    MvTate.hasSum_eval₂ (r := fun _ => t) φ x ht' (restrict (fun _ => ht) f)

theorem comp_eval₂ [CompleteSpace T] (ψ :ContractiveHom S T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (fun i => ψ (x i)) (fun i => (ψ.norm_le _).trans_lt (hx i)) := by
  apply hom_ext
  · intro i; simp; exact (ψ.norm_le _).trans_lt (hx i)
  · simp
  · simp

theorem eval₂_comp_map (ψ :ContractiveHom T R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp [hx]

@[simp] theorem eval₂_zero (h) :
    eval₂ (σ := σ) φ (fun _ => 0) h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.MvBoundedSeries.Evaluation


-- >>> OAI.Analysis.Nonarchimedean.NormedSpace.Orthogonality
section
/-!
# Nearly orthogonal families in nonarchimedean normed modules

For a finite linear combination, the ultrametric triangle inequality and
`IsBoundedSMul` bound its norm above by the maximum of `‖a i‖ * ‖v i‖`.
A nearly orthogonal family satisfies the reverse inequality up to a factor
`C ≥ 1`. In a normed space such a family of nonzero vectors is linearly
independent. For an orthonormal family the norm equals the largest coefficient norm.
-/

section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open IsUltrametricDist Module
open scoped NNReal

/-- A family for which weighted sup norm and actual norm agree within a factor `C ≥ 1`. -/
structure NearOrthogonal (R : Type*) [SeminormedRing R]
    {E : Type*} [SeminormedAddCommGroup E] [Module R E] {ι : Type*}
    (C : ℝ) (v : ι → E) : Prop where
  one_le : 1 ≤ C
  bound (s : Finset ι) (a : ι → R) (i : ι) (hi : i ∈ s) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j ∈ s, a j • v j‖

namespace NearOrthogonal

section Basic

variable {R E F ι κ : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {C D : ℝ} {v : ι → E}

lemma pos (hv : NearOrthogonal R C v) : 0 < C :=
  lt_of_lt_of_le zero_lt_one hv.one_le

lemma nonneg (hv : NearOrthogonal R C v) : 0 ≤ C := hv.pos.le

lemma mono (hv : NearOrthogonal R C v) (h : C ≤ D) : NearOrthogonal R D v :=
  ⟨hv.one_le.trans h, fun _ _ _ hi => (hv.bound _ _ _ hi).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

/-- Reindexing or restriction to a subfamily. -/
lemma comp (hv : NearOrthogonal R C v) (f : κ → ι) (hf : Function.Injective f) :
    NearOrthogonal R C (fun i => v (f i)) := by
  classical
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  have := hv.bound (s.image f) (Function.extend f a 0) (f i) (Finset.mem_image_of_mem f hi)
  rw [Finset.sum_image hf.injOn] at this
  simpa only [hf.extend_apply] using this

lemma reindex {b : Basis ι R E} (hb : NearOrthogonal R C b) (e : ι ≃ κ) :
    NearOrthogonal R C (b.reindex e) := by
  rw [show ⇑(b.reindex e) = _ from funext (b.reindex_apply e)]
  exact hb.comp _ e.symm.injective

lemma isEmpty [IsEmpty ι] (h : 1 ≤ C) : NearOrthogonal R C v :=
  ⟨h, fun _ _ i => isEmptyElim i⟩

lemma bound_finsupp (hv : NearOrthogonal R C v) (a : ι →₀ R) (i : ι) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖Finsupp.linearCombination R v a‖ := by
  by_cases hi : a i = 0
  · rw [hi, norm_zero, zero_mul]
    exact mul_nonneg hv.nonneg (norm_nonneg _)
  rw [Finsupp.linearCombination_apply]
  exact hv.bound _ _ _ (Finsupp.mem_support_iff.mpr hi)

lemma of_finsupp (hC : 1 ≤ C) (h : ∀ (a : ι →₀ R) (i : ι),
    ‖a i‖ * ‖v i‖ ≤ C * ‖Finsupp.linearCombination R v a‖) : NearOrthogonal R C v := by
  refine ⟨hC, fun s a i hi => ?_⟩
  let b := Finsupp.indicator s (fun j _ => a j)
  have hs : b ∈ Finsupp.supported R R (s : Set ι) :=
    (Finsupp.mem_supported _ _).mpr (Finsupp.support_indicator_subset _ _)
  have hba (j : ι) (hj : j ∈ s) : b j = a j := Finsupp.indicator_of_mem hj _
  have hb : Finsupp.linearCombination R v b = ∑ j ∈ s, a j • v j := by
    rw [Finsupp.linearCombination_apply_of_mem_supported R hs]
    exact Finset.sum_congr rfl (fun j hj => by rw [hba j hj])
  simpa only [hb, hba i hi] using h b i

lemma bound_univ [Fintype ι] (hv : NearOrthogonal R C v) (a : ι → R) (i : ι) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j, a j • v j‖ :=
  hv.bound _ _ _ (Finset.mem_univ _)

lemma of_univ [Fintype ι] (hC : 1 ≤ C) (h : ∀ (a : ι → R) (i : ι),
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j, a j • v j‖) : NearOrthogonal R C v := by
  refine of_finsupp hC fun a i => ?_
  rw [Finsupp.linearCombination_apply_of_mem_supported R (s := Finset.univ)]
  · exact h _ _
  · simp

/-- Basis coefficients are bounded on the weighted scale. -/
lemma bound_repr {b : Basis ι R E} (hb : NearOrthogonal R C b) (x : E) (i : ι) :
    ‖b.repr x i‖ * ‖b i‖ ≤ C * ‖x‖ := by
  simpa only [b.linearCombination_repr] using hb.bound_finsupp (b.repr x) i

lemma of_repr {b : Basis ι R E} (hC : 1 ≤ C) (h : ∀ (x : E) (i : ι),
    ‖b.repr x i‖ * ‖b i‖ ≤ C * ‖x‖) : NearOrthogonal R C b := by
  refine of_finsupp hC fun a i => ?_
  simpa only [b.repr_linearCombination] using h (Finsupp.linearCombination R b a) i

lemma map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (hv : NearOrthogonal R C v) (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    NearOrthogonal R C (fun i => f (v i)) := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  simp only [← map_smul, ← map_sum, hf]
  exact hv.bound s a i hi

lemma of_map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (h : NearOrthogonal R C (fun i => f (v i))) :
    NearOrthogonal R C v := by
  refine ⟨h.one_le, fun s a i hi => ?_⟩
  simpa only [← map_smul, ← map_sum, hf] using h.bound s a i hi

lemma subsingleton [NormSMulClass R E] [Subsingleton ι] :
    NearOrthogonal R 1 v := by
  refine ⟨le_rfl, fun s a i hi => ?_⟩
  have hs : s = {i} := Finset.ext fun j => by
    obtain rfl := Subsingleton.elim i j
    simp [hi]
  rw [hs, Finset.sum_singleton, norm_smul, one_mul]

end Basic

lemma linearIndependent {R E ι : Type*} [NormedRing R] [SeminormedAddCommGroup E]
    [Module R E] {C : ℝ} {v : ι → E}
    (hv : NearOrthogonal R C v) (h : ∀ i, 0 < ‖v i‖) : LinearIndependent R v := by
  rw [linearIndependent_iff]
  intro a ha
  ext i
  rw [Finsupp.zero_apply]
  by_contra hi
  have hi' : 0 < ‖a i‖ * ‖v i‖ := mul_pos (norm_pos_iff.mpr hi) (h i)
  apply hi'.not_ge
  simpa only [ha, norm_zero, mul_zero] using hv.bound_finsupp a i

section Estimates

variable {R E F ι : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {C : ℝ} {v : ι → E}

/-- Mapping a nearly orthogonal tuple to a tuple with controlled norms. -/
lemma norm_sum_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {w : ι → F} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖)
    (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • w i‖ ≤ d * C * ‖∑ i ∈ s, a i • v i‖ := by
  refine norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg hd hv.nonneg) (norm_nonneg _)) fun i hi => ?_
  calc
    _ ≤ ‖a i‖ * ‖w i‖ := norm_smul_le _ _
    _ ≤ ‖a i‖ * (d * ‖v i‖) := mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv.bound _ _ _ hi) hd

lemma norm_linearCombination_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {w : ι → F} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖)
    (a : ι →₀ R) :
    ‖Finsupp.linearCombination R w a‖ ≤ d * C * ‖Finsupp.linearCombination R v a‖ := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact hv.norm_sum_le hd hw _ _

/-- To bound a linear map it suffices to bound it on a nearly orthogonal basis. -/
lemma norm_map_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    {b : Basis ι R E} {d : ℝ} (hb : NearOrthogonal R C b)
    (f : G) (hd : 0 ≤ d) (hf : ∀ i, ‖f (b i)‖ ≤ d * ‖b i‖) (x : E) :
    ‖f x‖ ≤ d * C * ‖x‖ := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul]
  exact hb.norm_sum_le hd hf _ _

variable [IsUltrametricDist E] [IsBoundedSMul R E]

lemma norm_sum_eq_of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖)
    (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • w i‖ = ‖∑ i ∈ s, a i • v i‖ := by
  by_contra hne
  have hpos : 0 < max ‖∑ i ∈ s, a i • w i‖ ‖∑ i ∈ s, a i • v i‖ :=
    (lt_or_gt_of_ne hne).elim
      (fun h => ((norm_nonneg _).trans_lt h).trans_le (le_max_right _ _))
      (fun h => ((norm_nonneg _).trans_lt h).trans_le (le_max_left _ _))
  have h := hv.norm_sum_le (w := fun i => w i - v i) hd hw s a
  simp only [smul_sub, Finset.sum_sub_distrib] at h
  rw [sub_eq_add_neg] at h
  rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hne), norm_neg] at h
  exact (mul_lt_of_lt_one_left hpos hsmall).not_ge (h.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hd hv.nonneg)))

lemma norm_eq_of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖)
    (i : ι) : ‖w i‖ = ‖v i‖ := by
  simpa only [Finset.sum_singleton, one_smul] using hv.norm_sum_eq_of_near hd hsmall hw {i}
    (fun _ => 1)

/-- A small perturbation preserves near orthogonality. -/
lemma of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖) :
    NearOrthogonal R C w := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  rw [hv.norm_eq_of_near hd hsmall hw, hv.norm_sum_eq_of_near hd hsmall hw]
  exact hv.bound _ _ _ hi

lemma norm_sum_le_iff (hv : NearOrthogonal R 1 v) (s : Finset ι) (a : ι → R)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖∑ i ∈ s, a i • v i‖ ≤ r ↔ ∀ i ∈ s, ‖a i‖ * ‖v i‖ ≤ r := by
  constructor
  · intro h i hi
    exact (hv.bound _ _ _ hi).trans ((one_mul _).le.trans h)
  · intro h
    exact norm_sum_le_of_forall_le_of_nonneg hr fun i hi =>
      (norm_smul_le _ _).trans (h i hi)

lemma norm_sum_eq (hv : NearOrthogonal R 1 v) (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • v i‖ =
    ↑(s.sup fun i => ‖a i‖₊ * ‖v i‖₊) := by
  apply le_antisymm
  · rw [hv.norm_sum_le_iff _ _ (NNReal.coe_nonneg _)]
    intro i hi
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => ‖a i‖₊ * ‖v i‖₊) hi)
  · change _ ≤ ‖∑ i ∈ s, a i • v i‖₊
    rw [Finset.sup_le_iff]
    intro i hi
    exact NNReal.coe_le_coe.mp ((hv.bound _ _ _ hi).trans (one_mul _).le)

lemma norm_le_iff {b : Basis ι R E} (hb : NearOrthogonal R 1 b) (x : E)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, ‖b.repr x i‖ * ‖b i‖ ≤ r := by
  constructor
  · intro h i
    exact (hb.bound_repr _ _).trans ((one_mul _).le.trans h)
  · intro h
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
        hb.norm_sum_le_iff _ _ hr]
    exact fun i _ => h i

end Estimates

lemma smul {R E ι : Type*} [SeminormedRing R] [SeminormedAddCommGroup E]
    [Module R E] [IsBoundedSMul R E] [NormMulClass R]
    {C : ℝ} {v : ι → E} (hv : NearOrthogonal R C v) (w : ι → R) :
    NearOrthogonal R C (fun i => w i • v i) := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← norm_mul]
  simp only [← smul_assoc, smul_eq_mul]
  exact hv.bound s (fun j => a j * w j) i hi

end NearOrthogonal

/-- Unit-norm orthogonal family. -/
structure OrthonormalFamily (R : Type*) [SeminormedRing R]
    {E : Type*} [SeminormedAddCommGroup E] [Module R E] {ι : Type*}
    (v : ι → E) : Prop extends NearOrthogonal R 1 v where
  norm_eq_one (i : ι) : ‖v i‖ = 1

namespace OrthonormalFamily

section Basic

variable {R E F ι κ : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {v : ι → E}

lemma comp (hv : OrthonormalFamily R v) (f : κ → ι) (hf : Function.Injective f) :
    OrthonormalFamily R (fun i => v (f i)) :=
  ⟨hv.toNearOrthogonal.comp f hf, fun _ => hv.norm_eq_one _⟩

lemma reindex {b : Basis ι R E} (hb : OrthonormalFamily R b) (e : ι ≃ κ) :
    OrthonormalFamily R (b.reindex e) := by
  rw [show ⇑(b.reindex e) = _ from funext (b.reindex_apply e)]
  exact hb.comp _ e.symm.injective

lemma map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (hv : OrthonormalFamily R v) (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    OrthonormalFamily R (fun i => f (v i)) :=
  ⟨hv.toNearOrthogonal.map f hf, fun _ => (hf _).trans (hv.norm_eq_one _)⟩

lemma coeff_le (hv : OrthonormalFamily R v) (s : Finset ι)
    (a : ι → R) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • v j‖ := by
  simpa only [hv.norm_eq_one, mul_one, one_mul] using hv.bound s a i hi

lemma of_coeff_le (hv : ∀ i, ‖v i‖ ≤ 1)
    (h : ∀ (s : Finset ι) (a : ι → R) (i : ι), i ∈ s → ‖a i‖ ≤ ‖∑ j ∈ s, a j • v j‖)
    (h1 : 1 ≤ ‖(1 : R)‖) : OrthonormalFamily R v := by
  have hu (i : ι) : ‖v i‖ = 1 := by
    refine le_antisymm (hv i) (h1.trans ?_)
    simpa only [Finset.sum_singleton, one_smul] using h {i} (fun _ => 1) i (by simp)
  refine ⟨⟨le_rfl, fun s a i hi => ?_⟩, hu⟩
  rw [hu, mul_one, one_mul]
  exact h s a i hi

lemma coeff_le_univ [Fintype ι] (hv : OrthonormalFamily R v)
    (a : ι → R) (i : ι) :
    ‖a i‖ ≤ ‖∑ j, a j • v j‖ :=
  hv.coeff_le _ _ _ (Finset.mem_univ _)

lemma repr_le {b : Basis ι R E} (hb : OrthonormalFamily R b) (x : E) (i : ι) :
    ‖b.repr x i‖ ≤ ‖x‖ := by
  simpa only [hb.norm_eq_one, mul_one, one_mul] using hb.bound_repr x i

variable [IsUltrametricDist E] [IsBoundedSMul R E]

lemma norm_sum_le_iff (hv : OrthonormalFamily R v) (s : Finset ι) (a : ι → R)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖∑ i ∈ s, a i • v i‖ ≤ r ↔ ∀ i ∈ s, ‖a i‖ ≤ r := by
  simpa only [hv.norm_eq_one, mul_one] using hv.toNearOrthogonal.norm_sum_le_iff s a hr

lemma norm_sum_eq (hv : OrthonormalFamily R v) (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • v i‖ = ↑(s.sup fun i => ‖a i‖₊) := by
  have h (i : ι) : ‖v i‖₊ = 1 := NNReal.eq (hv.norm_eq_one i)
  simpa only [h, mul_one] using hv.toNearOrthogonal.norm_sum_eq s a

lemma norm_le_iff {b : Basis ι R E} (hb : OrthonormalFamily R b) (x : E)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, ‖b.repr x i‖ ≤ r := by
  simpa only [hb.norm_eq_one, mul_one] using hb.toNearOrthogonal.norm_le_iff x hr

lemma of_near {w : ι → E} (hv : OrthonormalFamily R v)
    (hw : ∀ i, ‖w i - v i‖ < 1) :
    OrthonormalFamily R w := by
  have he (i : ι) : ‖w i‖ = 1 := by
    have hi : ‖w i - v i‖ < ‖v i‖ := (hw i).trans_eq (hv.norm_eq_one i).symm
    rw [← sub_add_cancel (w i) (v i), norm_add_eq_max_of_norm_ne_norm hi.ne,
        max_eq_right hi.le, hv.norm_eq_one]
  refine ⟨⟨le_rfl, fun s a i hi => ?_⟩, he⟩
  rw [he, mul_one, one_mul]
  by_cases hp : 0 < ‖∑ j ∈ s, a j • v j‖
  · have he' : ‖∑ j ∈ s, a j • w j - ∑ j ∈ s, a j • v j‖ <
        ‖∑ j ∈ s, a j • v j‖ := by
      simp only [← Finset.sum_sub_distrib, ← smul_sub]
      obtain ⟨j, hj, hj'⟩ := exists_norm_finsetSum_le_of_nonempty (t := s) ⟨_, hi⟩
        (fun j => a j • (w j - v j))
      exact (((hj'.trans (norm_smul_le _ _)).trans
        (mul_le_mul_of_nonneg_right (hv.coeff_le _ _ _ hj) (norm_nonneg _))).trans_lt
          (mul_lt_of_lt_one_right hp (hw j)))
    have hh := norm_add_eq_max_of_norm_ne_norm he'.ne
    rw [sub_add_cancel, max_eq_right he'.le] at hh
    rw [hh]
    exact hv.coeff_le _ _ _ hi
  · exact ((hv.coeff_le _ _ _ hi).trans (not_lt.mp hp)).trans (norm_nonneg _)

end Basic

lemma linearIndependent {R E ι : Type*} [NormedRing R] [SeminormedAddCommGroup E]
    [Module R E] {v : ι → E} (hv : OrthonormalFamily R v) : LinearIndependent R v :=
  hv.toNearOrthogonal.linearIndependent fun i => by rw [hv.norm_eq_one i]; exact zero_lt_one

lemma norm_map_le {R E F ι : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E]
    [SeminormedAddCommGroup F] [Module R F] [IsUltrametricDist F] [IsBoundedSMul R F]
    {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    {b : Basis ι R E} {d : ℝ} (hb : OrthonormalFamily R b)
    (f : G) (hd : 0 ≤ d) (hf : ∀ i, ‖f (b i)‖ ≤ d) (x : E) :
    ‖f x‖ ≤ d * ‖x‖ := by
  simpa only [mul_one] using hb.toNearOrthogonal.norm_map_le f hd
    (fun i => by rw [hb.norm_eq_one, mul_one]; exact hf i) x

end OrthonormalFamily

end OAI.Analysis.Nonarchimedean.NormedSpace
end
-- <<< OAI.Analysis.Nonarchimedean.NormedSpace.Orthogonality


-- >>> OAI.Analysis.Nonarchimedean.PotentArc
section
/-!
# Potent arcs over extensions

An arc of field homomorphisms is potent if it is contractive, converges on the closed
disk and has relative displacement of supremum one. The target field can be larger
than the source. To transfer finite estimates back to the source, we require that
polynomial norms on every finite tuple possess simultaneous approximation there.
-/

section

open Filter PowerSeries
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

/-- For every finite tuple in `Ω`, its polynomial norms can be approximated
simultaneously on arbitrary finite lists of polynomials by tuples in `E`. -/
def SpecializesPolynomialNorms (E Ω : Type*) [NormedField E] [NormedField Ω] [Algebra E Ω] : Prop :=
  ∀ (σ : Type) [Finite σ] (z : σ → Ω),
    (fun P : MvPolynomial σ E => ‖MvPolynomial.aeval z P‖) ∈
      closure (Set.range fun y : σ → E => fun P => ‖MvPolynomial.aeval y P‖)

/-- The arc `a` is based at the inclusion of `E` in `Ω`. It converges on
the closed disk of radius `r`, and its relative displacement has supremum one. -/
structure IsPotentArc {E Ω : Type*} [NormedField E] [NormedField Ω] [Algebra E Ω]
    (r : ℝ) (a : E →+* PowerSeries Ω) : Prop where
  radius_pos : 0 < r
  constantCoeff_eq : ∀ f, constantCoeff (a f) = algebraMap E Ω f
  weight_le : ∀ f n, ‖coeff n (a f)‖ * r ^ n ≤ ‖f‖
  weight_tendsto : ∀ f, Tendsto (fun n => ‖coeff n (a f)‖ * r ^ n) atTop (𝓝 0)
  exists_displacement_gt : ∀ c : ℝ, c < 1 → ∃ f n, n ≠ 0 ∧ c * ‖f‖ < ‖coeff n (a f)‖ * r ^ n

universe u

/-- There is a potent arc with values in an extension whose polynomial norms specialize. -/
def HasPotentExtension (E : Type u) [NormedField E] : Prop :=
  ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : NormedAlgebra E Ω),
    SpecializesPolynomialNorms E Ω ∧ ∃ (r : ℝ) (a : E →+* PowerSeries Ω), IsPotentArc r a

theorem specializesPolynomialNorms_self (E : Type*) [NormedField E] :
    SpecializesPolynomialNorms E E :=
  fun _ _ z => subset_closure ⟨z, rfl⟩

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.PotentArc


-- >>> OAI.Analysis.Nonarchimedean.SphericalCompleteness
section
/-!
# Spherically complete ultrametric spaces

An ultrametric space is *spherically complete* if every nest of closed balls has
nonempty intersection. We define this condition with sequences (enough over rank one),
and show it implies ordinary completeness.
-/

section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

/-- Predicate expressing spherical completeness of an ultrametric space. Equivalently,
every nonempty nested family of nonempty closed balls has nonempty intersection. We state
the countable version with strictly decreasing radii; see `exists_dist_le`. -/
class SphericallyComplete (E : Type*) [PseudoMetricSpace E] : Prop where
  exists_seq (c : ℕ → E) (r : ℕ → ℝ) (hr : StrictAnti r)
    (h : ∀ i j : ℕ, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∃ x, ∀ i, dist x (c i) ≤ r i

namespace SphericallyComplete

variable {E : Type*} [PseudoMetricSpace E] [SphericallyComplete E]

instance (priority := 50) : CompleteSpace E := by
  obtain ⟨r, hr, hr₀, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr₀
  intro c hc
  obtain ⟨x, hx⟩ := exists_seq c r hr (fun i j hij ↦ (hc i i j le_rfl hij).le)
  refine ⟨x, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  exact (hr'.eventually (gt_mem_nhds hε)).mono fun i hi ↦ by
    rw [dist_comm]
    exact (hx i).trans_lt hi

/-- Any compatible nonempty family of closed balls has nonempty intersection. -/
theorem exists_dist_le [IsUltrametricDist E]
    {ι : Type*} [Nonempty ι] (c : ι → E) (r : ι → ℝ)
    (h : ∀ i j, dist (c i) (c j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) ≤ r i := by
  have hb : BddBelow (Set.range r) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa using h i i
  by_cases hmin : sInf (Set.range r) ∈ Set.range r
  · obtain ⟨i, hi⟩ := hmin
    exact ⟨c i, fun j ↦ (h i j).trans
      (max_le (hi.le.trans (csInf_le hb ⟨j, rfl⟩)) le_rfl)⟩
  obtain ⟨b, hanti, -, ht, hmem⟩ :=
    (isGLB_csInf (Set.range_nonempty r) hb).exists_seq_strictAnti_tendsto_of_notMem
      hmin (Set.range_nonempty r)
  choose u hu using hmem
  have H (i j : ℕ) (hij : i ≤ j) : dist (c <| u i) (c <| u j) ≤ b i := by
    simpa only [hu, max_eq_left (hanti.antitone hij)] using h (u i) (u j)
  obtain ⟨x, hx⟩ := exists_seq (c ∘ u) b hanti H
  refine ⟨x, fun i ↦ ?_⟩
  have hlt := lt_of_le_of_ne (csInf_le hb ⟨i, rfl⟩) (fun e ↦ hmin ⟨i, e.symm⟩)
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
  have hj' : b j ≤ r i := le_of_lt hj
  refine (dist_triangle_max x (c (u j)) _).trans ?_
  exact max_le ((hx j).trans hj') ((h _ _).trans (max_le ((hu j).le.trans hj') le_rfl))

/-- A nonempty spherically complete subset admits best approximations. -/
theorem exists_best_approximation {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    [IsUltrametricDist E] [Nonempty E]
    {f : E → X} (hf : Isometry f) (x : X) :
    ∃ e, ∀ a, dist x (f e) ≤ dist x (f a) := by
  have hc (a b : E) : dist a b ≤ max (dist x (f a)) (dist x (f b)) := by
    rw [← hf.dist_eq, dist_comm x (f a)]
    exact dist_triangle_max _ _ _
  obtain ⟨e, he⟩ := exists_dist_le id (fun a ↦ dist x (f a)) hc
  refine ⟨e, fun a ↦ (dist_triangle_max x (f a) _).trans (max_le le_rfl ?_)⟩
  rw [hf.dist_eq, dist_comm a e]
  exact he a

end SphericallyComplete

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.SphericalCompleteness


-- >>> OAI.Analysis.Nonarchimedean.NormedSpace.Basis
section
/-!
# Nearly orthogonal bases

Every finite dimensional ultrametric (semi)normed vector space over a complete
nonarchimedean field admits arbitrarily nearly orthogonal bases.
If the field is spherically complete we can achieve exact orthogonality.

We give a triangular construction. Starting from a tuple, we make shear moves
to orthogonalize it; hence this also works e.g. for a basis adapted to a flag.
No nonvanishing assumption is necessary, so in particular this works uniformly
for seminormed as well as normed spaces.
-/

section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open IsUltrametricDist Module

open Filter in
/-- Approximate spherical completeness, with radii multiplied by `D > 1`. -/
lemma exists_approx_center {X ι : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    [Nonempty ι] {D : ℝ} (hD : 1 < D) (c : ι → X) (r : ι → ℝ)
    (h : ∀ i j, dist (c i) (c j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) ≤ D * r i := by
  have hD0 := (zero_lt_one.trans hD).le
  have hr (i : ι) : 0 ≤ r i := by simpa using h i i
  have hb : BddBelow (Set.range r) := ⟨0, Set.forall_mem_range.mpr hr⟩
  by_cases hpos : 0 < sInf (Set.range r)
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty r)
      (lt_mul_of_one_lt_left hpos hD)
    exact ⟨c i, fun j => (h i j).trans (max_le
      (hi.le.trans (mul_le_mul_of_nonneg_left (csInf_le hb (Set.mem_range_self j)) hD0))
      (le_mul_of_one_le_left (hr _) hD.le))⟩
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sInf (Set.range_nonempty r) hb
  choose t ht using hu'
  have hc : CauchySeq (c ∘ t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_order.mp hu).2 _ ((not_lt.mp hpos).trans_lt hε))
    refine ⟨n, fun i hi j hj => (h _ _).trans_lt ?_⟩
    rw [ht, ht]
    exact max_lt (hn i hi) (hn j hj)
  have : Nonempty X := ⟨c (t 0)⟩
  refine ⟨atTop.limUnder (c ∘ t), fun i => ?_⟩
  have hlim := le_of_tendsto_of_tendsto'
    (hc.tendsto_limUnder.dist (tendsto_const_nhds (x := c i)))
    (hu.max (tendsto_const_nhds (x := r i))) (fun n => by
      dsimp only [Function.comp_apply]
      rw [← ht]
      exact h _ _)
  rw [max_eq_right (csInf_le hb (Set.mem_range_self i))] at hlim
  exact hlim.trans (le_mul_of_one_le_left (hr _) hD.le)

section Step

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

private lemma center_scaled {ι : Type*} [Nonempty ι]
    (c : ι → K) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    {C D w : ℝ} (hw : 0 ≤ w) (hC : 0 < C) (hD : C ≤ D)
    (hCD : C < D ∨ SphericallyComplete K)
    (h : ∀ i j, dist (c i) (c j) * w ≤ C * max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) * w ≤ D * r i := by
  rcases hw.eq_or_lt with hw|hw
  · subst w
    exact ⟨0, fun i => by rw [mul_zero]; exact mul_nonneg (hC.le.trans hD) (hr i)⟩
  let s (i : ι) := C * r i / w
  have hs (i j) : dist (c i) (c j) ≤ max (s i) (s j) := by
    rcases le_total (r i) (r j) with hij|hij
    · apply le_max_of_le_right
      exact (le_div_iff₀ hw).mpr (by simpa only [max_eq_right hij] using h i j)
    · apply le_max_of_le_left
      exact (le_div_iff₀ hw).mpr (by simpa only [max_eq_left hij] using h i j)
  rcases hCD with hlt|hsc
  · obtain ⟨x, hx⟩ := exists_approx_center ((one_lt_div hC).mpr hlt) c s hs
    refine ⟨x, fun i => (le_div_iff₀ hw).mp ((hx i).trans ?_)⟩
    dsimp [s]
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hC.ne']
  · obtain ⟨x, hx⟩ := SphericallyComplete.exists_dist_le c s hs
    exact ⟨x, fun i => ((le_div_iff₀ hw).mp (hx i)).trans
      (mul_le_mul_of_nonneg_right hD (hr i))⟩

/-- After subtracting a vector in the span, one can append `x` with any
larger distortion bound. Over a spherically complete field the old bound suffices. -/
lemma NearOrthogonal.exists_snoc {n : ℕ} {v : Fin n → E}
    {C D : ℝ} (hv : NearOrthogonal K C v)
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K)
    (x : E) :
    ∃ y : E, y ∈ Submodule.span K (Set.range v) ∧
      NearOrthogonal K D (Fin.snoc (α := fun _ => E) v (x - y)) := by
  let f : (Fin n → K) →ₗ[K] E :=
    ∑ i : Fin n, (LinearMap.proj i).smulRight (v i)
  have hf (a) : f a = ∑ i, a i • v i := by simp [f, LinearMap.sum_apply]
  have hb (a : Fin n → K) (i : Fin n) : ‖a i‖ * ‖v i‖ ≤ C * ‖f a‖ := by
    rw [hf]
    exact hv.bound_univ a i
  let r (a : Fin n → K) := dist x (f a)
  have hcoord (i : Fin n) :
      ∃ t : K, ∀ a : Fin n → K, dist t (a i) * ‖v i‖ ≤ D * r a := by
    refine center_scaled (fun a => a i) r (fun _ => dist_nonneg)
      (norm_nonneg (v i)) hv.pos hD hCD (fun a b => ?_)
    rw [dist_eq_norm]
    exact (hb (a - b) i).trans (mul_le_mul_of_nonneg_left (by
      rw [map_sub, ← dist_eq_norm]
      exact (IsUltrametricDist.dist_triangle_max _ x _).trans (by rw [dist_comm (f a)])) hv.nonneg)
  choose t ht using hcoord
  let z := x - f t
  have hbound1 (a : Fin n → K) (i : Fin n) :
      ‖a i‖ * ‖v i‖ ≤ D * ‖f a + z‖ := by
    specialize ht i (t - a)
    dsimp only [r, Pi.sub_apply] at ht
    rw [dist_eq_norm, sub_sub_cancel, map_sub, dist_eq_norm,
        sub_sub_eq_add_sub] at ht
    rwa [add_comm, sub_add_eq_add_sub]
  have hbound (a : Fin n → K) (b : K) (i : Fin n) :
      ‖a i‖ * ‖v i‖ ≤ D * ‖f a + b • z‖ := by
    by_cases h0 : b = 0
    · subst b
      rw [zero_smul, add_zero]
      exact (hb _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (inv_ne_zero h0))).mp
    have h := hbound1 (b⁻¹ • a) i
    rw [map_smul, Pi.smul_apply, norm_smul] at h
    rwa [mul_left_comm _ D, ← norm_smul b⁻¹ (f a + _), smul_add, inv_smul_smul₀ h0, ← mul_assoc]
  have hD1 := hv.one_le.trans hD
  have hlast (a : Fin n → K) (b : K) :
      ‖b‖ * ‖z‖ ≤ D * ‖f a + b • z‖ := by
    have ha : ‖f a‖ ≤ D * ‖f a + b • z‖ := by
      conv_lhs => rw [hf]
      exact norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (hv.nonneg.trans hD) (norm_nonneg _))
        fun i _ => by rw [norm_smul]; exact hbound _ _ _
    have h := norm_add_le_max (-f a) (f a + b • z)
    rw [neg_add_cancel_left, norm_neg, norm_smul] at h
    exact h.trans (max_le ha (le_mul_of_one_le_left (norm_nonneg _) hD1))
  refine ⟨f t, ?_, NearOrthogonal.of_univ hD1 ?_⟩
  · rw [hf]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  intro a i
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← hf (fun j => a j.castSucc)]
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact hlast _ _
  | cast i => rw [Fin.snoc_castSucc]; exact hbound (fun j => a j.castSucc) _ _

end Step

section Shear
variable (K : Type*) [Ring K]
variable {E : Type*} [AddCommGroup E] [Module K E] {n : ℕ}

/-- Shear condition. For each slot, the difference is in the span of earlier slots
of the original tuple, expressed using submodules. -/
def IsShear (x y : Fin n → E) : Prop :=
  ∀ (p : Submodule K E) (i : Fin n), (∀ j < i, x j ∈ p) → y i - x i ∈ p

variable {K}
variable {x y : Fin n → E}

lemma IsShear.refl (x : Fin n → E) : IsShear K x x := by
  intro p i _
  rw [sub_self]
  exact p.zero_mem

lemma IsShear.mem (h : IsShear K x y)
    (p : Submodule K E) (i : Fin n) (hx : ∀ j ≤ i, x j ∈ p) : y i ∈ p := by
  have := p.add_mem (h p i (fun j hj => hx j hj.le)) (hx i le_rfl)
  rwa [sub_add_cancel] at this

lemma IsShear.symm (h : IsShear K x y) : IsShear K y x := by
  intro p i hy
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [← neg_sub]
    refine p.neg_mem (h p i fun j hj => ?_)
    have := p.add_mem (ih j hj (fun k hk => hy k (hk.trans hj))) (hy j hj)
    rwa [sub_add_cancel] at this

lemma IsShear.span_le (h : IsShear K x y) :
    Submodule.span K (Set.range y) ≤ Submodule.span K (Set.range x) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h.mem _ i (fun j _ => Submodule.subset_span (Set.mem_range_self j))

lemma IsShear.span_eq (h : IsShear K x y) :
    Submodule.span K (Set.range y) = Submodule.span K (Set.range x) :=
  le_antisymm h.span_le h.symm.span_le

private lemma shear_snoc {x : Fin (n+1) → E}
    (h : IsShear K (fun i => x i.castSucc) y) (z : E)
    (hz : z ∈ Submodule.span K (Set.range y)) :
    IsShear K x (Fin.snoc (α := fun _ => E) y (x (Fin.last n) - z)) := by
  intro p i hx
  induction i using Fin.lastCases with
  | last =>
      rw [h.span_eq] at hz
      rw [Fin.snoc_last, sub_right_comm, sub_self, zero_sub]
      refine p.neg_mem ((?_ : Submodule.span K _ ≤ p) hz)
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hx _ (Fin.castSucc_lt_last j)
  | cast i =>
      rw [Fin.snoc_castSucc]
      exact h p i fun j hj => hx _ hj

end Shear

section GramSchmidt

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] {n : ℕ}

/-- Shear a tuple into a nearly orthogonal tuple, preserving an initial nearly orthogonal
segment. For spherical `K`, `D=C` is allowed. -/
theorem exists_shear_nearOrthogonal {m : ℕ} (hm : m ≤ n)
    (x : Fin n → E) {C D : ℝ}
    (hx : NearOrthogonal K C (fun i => x (Fin.castLE hm i)))
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K) :
    ∃ y : Fin n → E, NearOrthogonal K D y ∧ IsShear K x y ∧
      ∀ i : Fin m, y (Fin.castLE hm i) = x (Fin.castLE hm i) := by
  induction n, hm using Nat.le_induction generalizing D with
  | base => exact ⟨x, hx.mono hD, .refl x, fun _ => rfl⟩
  | succ n hn ih =>
      obtain ⟨d, hcd, hdD, hcd', hdD'⟩ : ∃ d, C ≤ d ∧ d ≤ D ∧
          (C < d ∨ SphericallyComplete K) ∧ (d < D ∨ SphericallyComplete K) := by
        rcases hCD with hlt|hsc
        · obtain ⟨d, hd1, hd2⟩ := exists_between hlt
          exact ⟨d, hd1.le, hd2.le, .inl hd1, .inl hd2⟩
        · exact ⟨C, le_rfl, hD, .inr hsc, .inr hsc⟩
      obtain ⟨y, hy, hxy, hfix⟩ := ih (fun i => x i.castSucc) hx hcd hcd'
      obtain ⟨z, hz, hz'⟩ := hy.exists_snoc hdD hdD' (x (Fin.last n))
      refine ⟨_, hz', shear_snoc hxy z hz, fun i => ?_⟩
      exact (Fin.snoc_castSucc (α := fun _ => E) _ y (Fin.castLE hn i)).trans (hfix i)

/-- Version for algebraic bases. -/
theorem exists_basis_shear_nearOrthogonal {m : ℕ} (hm : m ≤ n)
    (b : Basis (Fin n) K E) {C D : ℝ}
    (hb : NearOrthogonal K C (fun i => b (Fin.castLE hm i)))
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K) :
    ∃ b' : Basis (Fin n) K E, NearOrthogonal K D b' ∧ IsShear K b b' ∧
      ∀ i : Fin m, b' (Fin.castLE hm i) = b (Fin.castLE hm i) := by
  obtain ⟨v, hv, hsh, hfix⟩ := exists_shear_nearOrthogonal hm b hb hD hCD
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by rw [hsh.span_eq, b.span_eq]
  have hcard : Fintype.card (Fin n) = finrank K E := (finrank_eq_card_basis b).symm
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hspan hcard, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact ⟨hv, hsh, hfix⟩

variable (K E)

/-- Existence of arbitrarily nearly orthogonal bases. -/
theorem exists_nearOrthogonal_basis [FiniteDimensional K E] {C : ℝ} (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b := by
  obtain ⟨b, hb, -⟩ := exists_basis_shear_nearOrthogonal
    (Nat.zero_le _) (finBasis K E) (.isEmpty le_rfl) hC.le (.inl hC)
  exact ⟨b, hb⟩

end GramSchmidt

section Spherical

variable (K E : Type*) [NormedField K] [IsUltrametricDist K] [SphericallyComplete K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

/-- Existence of orthogonal bases over a spherically complete field. -/
theorem exists_orthogonal_basis [FiniteDimensional K E] :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K 1 b := by
  obtain ⟨b, hb, -⟩ := exists_basis_shear_nearOrthogonal
    (Nat.zero_le _) (finBasis K E) (.isEmpty le_rfl) (le_refl 1) (.inr ‹_›)
  exact ⟨b, hb⟩

end Spherical

section Normalize

variable {K E ι : Type*} [NormedField K]
  [NormedAddCommGroup E] [NormedSpace K E]

lemma NearOrthogonal.unitsSMul {C : ℝ} {b : Basis ι K E}
    (hb : NearOrthogonal K C b) (u : ι → Kˣ) :
    NearOrthogonal K C (b.unitsSMul u) := by
  rw [show ⇑(b.unitsSMul u) = _ from funext (fun i => Basis.unitsSMul_apply i)]
  exact hb.smul (fun i => (u i : K))

variable [AllRadii K]

/-- Normalize a basis, not changing any entries already of norm one. -/
lemma exists_unitsSMul_basis_norm_eq_one (b : Basis ι K E) :
    ∃ u : ι → Kˣ, (∀ i, ‖(b.unitsSMul u) i‖ = 1) ∧ (∀ i, ‖b i‖ = 1 → u i = 1) := by
  have hu (i : ι) : ∃ x : Kˣ, ‖x • b i‖ = 1 ∧ (‖b i‖ = 1 → x = 1) := by
    by_cases hi : ‖b i‖ = 1
    · exact ⟨1, by rw [one_smul, hi], fun _ => rfl⟩
    have hi0 := norm_pos_iff.mpr (b.ne_zero i)
    obtain ⟨y, hy⟩ := AllRadii.exists_norm_eq (R := K) _ (inv_pos.mpr hi0)
    have hy0 := norm_pos_iff.mp ((inv_pos.mpr hi0).trans_eq hy.symm)
    refine ⟨Units.mk0 y hy0, ?_, fun h => (hi h).elim⟩
    change ‖y • b i‖ = _
    rw [norm_smul, hy, inv_mul_cancel₀ hi0.ne']
  choose u hu hfix using hu
  exact ⟨u, fun i => by rw [Basis.unitsSMul_apply]; exact hu i, hfix⟩

variable (K E) [IsUltrametricDist K] [IsUltrametricDist E] [FiniteDimensional K E]

theorem exists_nearOrthogonal_basis_norm_eq_one [CompleteSpace K] {C : ℝ} (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b ∧ ∀ i, ‖b i‖ = 1 := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E hC
  obtain ⟨u, hu, -⟩ := exists_unitsSMul_basis_norm_eq_one b
  exact ⟨_, hb.unitsSMul u, hu⟩

/-- Existence of orthonormal bases over spherically complete fields realizing all radii. -/
theorem exists_orthonormal_basis [SphericallyComplete K] :
    ∃ b : Basis (Fin (finrank K E)) K E, OrthonormalFamily K b := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  obtain ⟨u, hu, -⟩ := exists_unitsSMul_basis_norm_eq_one b
  exact ⟨_, hb.unitsSMul u, hu⟩

end Normalize

section Perturb

variable {K E ι : Type*} [NormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [Finite ι]
  {b : Basis ι K E} {C : ℝ}

/-- A tuple close enough to a nearly orthogonal basis is again a basis. -/
lemma NearOrthogonal.exists_basis_of_near {v : ι → E} {d : ℝ} (hb : NearOrthogonal K C b)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hv : ∀ i, ‖v i - b i‖ ≤ d * ‖b i‖) :
    ∃ b' : Basis ι K E, NearOrthogonal K C b' ∧ ⇑b' = v := by
  have hv' := hb.of_near hd hsmall hv
  have hpos (i : ι) : 0 < ‖v i‖ := by
    rw [hb.norm_eq_of_near hd hsmall hv]
    exact norm_pos_iff.mpr (b.ne_zero i)
  have hl := hv'.linearIndependent hpos
  let := Fintype.ofFinite ι
  have := b.finiteDimensional_of_finite
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hl
  have hsp : Submodule.span K (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hcard.symm.trans (finrank_eq_card_basis b).symm)
  refine ⟨Basis.mk hl hsp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hv', rfl⟩

lemma NearOrthogonal.exists_basis_mem (hb : NearOrthogonal K C b)
    {s : Set E} (hs : Dense s) :
    ∃ b' : Basis ι K E, NearOrthogonal K C b' ∧ (∀ i, b' i ∈ s) ∧
      ∀ i, ‖b' i‖ = ‖b i‖ := by
  obtain ⟨d, hd, hd'⟩ := exists_between (one_div_pos.mpr hb.pos)
  have hsmall := (lt_div_iff₀ hb.pos).mp hd'
  choose v hv hv' using fun i =>
    hs.exists_dist_lt (b i) (mul_pos hd (norm_pos_iff.mpr (b.ne_zero i)))
  have hv'' (i : ι) : ‖v i - b i‖ ≤ d * ‖b i‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hv' i).le
  obtain ⟨b', hb', rfl⟩ := hb.exists_basis_of_near hd.le hsmall hv''
  exact ⟨b', hb', hv, hb.norm_eq_of_near hd.le hsmall hv''⟩

variable (K) [IsUltrametricDist K] [FiniteDimensional K E]

theorem exists_nearOrthogonal_basis_of_dense [CompleteSpace K]
    {s : Set E} (hs : Dense s) (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E hC
  obtain ⟨b', hb', h, -⟩ := hb.exists_basis_mem hs
  exact ⟨b', hb', h⟩

theorem exists_orthogonal_basis_of_dense [SphericallyComplete K]
    {s : Set E} (hs : Dense s) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K 1 b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  obtain ⟨b', hb', h, -⟩ := hb.exists_basis_mem hs
  exact ⟨b', hb', h⟩

theorem exists_orthonormal_basis_of_dense [SphericallyComplete K] [AllRadii K]
    {s : Set E} (hs : Dense s) :
    ∃ b : Basis (Fin (finrank K E)) K E, OrthonormalFamily K b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis K E
  obtain ⟨b', hb', h, hnorm⟩ := hb.exists_basis_mem hs
  exact ⟨b', ⟨hb', fun i => (hnorm i).trans (hb.norm_eq_one i)⟩, h⟩

end Perturb

end OAI.Analysis.Nonarchimedean.NormedSpace
end
-- <<< OAI.Analysis.Nonarchimedean.NormedSpace.Basis


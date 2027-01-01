import Digits182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
structure LocalModel (p : ℕ) (E : Type) [Field E] where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  [char : CharP R p]
  [finite : Finite (ResidueField R)]
  [complete : IsAdicComplete (maximalIdeal R) R]
  L : Type
  [field : Field L]
  [algebra : Algebra R L]
  [frac : IsFractionRing R L]
  emb : L →+* E
  alg : let _ := emb.toAlgebra
        Algebra.IsAlgebraic L E

namespace LocalModel
attribute [local instance] ring domain dvr char finite complete field algebra frac
variable (M N : LocalModel p E)

abbrev k := ResidueField M.R
def u := (IsDiscreteValuationRing.exists_irreducible M.R).choose
omit [Fact p.Prime] in
theorem prime_u : Irreducible M.u := (IsDiscreteValuationRing.exists_irreducible M.R).choose_spec

def series : PowerSeries M.k ≃+* M.R :=
  coordinate (maximalIdeal M.R) (coefficientField p M.R) M.u M.prime_u.not_isUnit
    M.prime_u.ne_zero M.prime_u.maximalIdeal_eq.symm (coefficient_surjective p)

theorem series_X : M.series PowerSeries.X = M.u :=
  develop_X _ _ _ M.prime_u.not_isUnit

theorem series_C (a : M.k) : M.series (PowerSeries.C a) = coefficientField p M.R a :=
  develop_C _ _ _ M.prime_u.not_isUnit a

def laurent : LaurentSeries M.k ≃+* M.L :=
  IsFractionRing.ringEquivOfRingEquiv M.series

theorem laurent_inc (x : PowerSeries M.k) :
    M.laurent (inc M.k x) = algebraMap M.R M.L (M.series x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap M.series x
#print axioms laurent_inc
#print axioms series_X

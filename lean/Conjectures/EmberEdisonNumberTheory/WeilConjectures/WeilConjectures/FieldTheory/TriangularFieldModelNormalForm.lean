/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.TriangularFieldModelEquations
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.TriangularFieldModelLocalizedNormalForm
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# Coordinates from successive monic division

## Implementation details

Algebraic independence of `x` embeds `k[X]` into `F = k(x)`, and since `h ≠ 0` this extends
to `D = k[X][1/h]`. Composing the localized coordinates of
`triangularFieldModel_localized_normal_form` with this embedding gives injective coordinates
over `F`. No independence or algebraicity of `b` is needed.

## References

* Stacks Project, Algebra, proof of Tag 07BV (successive monic division) and Tag 08JZ
  (localization presentation).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

namespace FieldTheory

/-- The triangular quotient has injective `k`-linear coordinates over `k(x)`, indexed by
bounded exponent tuples, compatible with evaluation: evaluation at `y` of any `q` equals
`∑ₐ coord q a • ∏ᵢ bᵢ ^ aᵢ`. -/
theorem triangularFieldModel_normal_form
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (d : ℕ) (x : Fin d → K) (hx : AlgebraicIndependent k x)
    (m : ℕ) (b : Fin m → K) (h : MvPolynomial (Fin d) k)
    (p : (i : Fin m) → Polynomial (MvPolynomial (Fin (d + 1 + i.val)) k))
    (y : Fin (d + 1 + m) → K) (e : Fin m → ℕ)
    (hh : h ≠ 0) (hp : ∀ i, (p i).Monic) (he : ∀ i, (p i).natDegree = e i)
    (hyx : ∀ j : Fin d, y ⟨j.val, by omega⟩ = x j)
    (hyt : y ⟨d, by omega⟩ = (MvPolynomial.aeval x h)⁻¹)
    (hyb : ∀ i : Fin m, y ⟨d + 1 + i.val, by omega⟩ = b i)
    (hzero : ∀ q ∈ triangularFieldModelEquations k d m h p,
      MvPolynomial.aeval y q = 0)
    : ∃ coord :
      (MvPolynomial (Fin (d + 1 + m)) k ⧸
        Ideal.ofList (triangularFieldModelEquations k d m h p)) →ₗ[k]
        (((i : Fin m) → Fin (e i)) → IntermediateField.adjoin k (Set.range x)),
      Function.Injective coord ∧
      ∀ q : MvPolynomial (Fin (d + 1 + m)) k,
        MvPolynomial.aeval y q =
          ∑ a : ((i : Fin m) → Fin (e i)),
            coord (Ideal.Quotient.mk _ q) a • (∏ i, b i ^ (a i).val) := by
  classical
  let R := MvPolynomial (Fin d) k
  let D := Localization.Away h
  let F := IntermediateField.adjoin k (Set.range x)
  let g : R →ₐ[k] F := hx.aevalEquivField.toAlgHom.comp
    (IsScalarTower.toAlgHom k R (FractionRing R))
  have hg : Function.Injective g :=
    hx.aevalEquivField.injective.comp (IsFractionRing.injective R (FractionRing R))
  have hgh : g h ≠ 0 := by
    intro hz
    apply hh
    exact hg (by simpa using hz)
  let f : D →ₐ[k] F := IsLocalization.Away.liftAlgHom h (isUnit_iff_ne_zero.mpr hgh)
  have hf : Function.Injective f := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers h) f.toRingHom).2
    intro r s
    constructor
    · intro hrs
      exact congrArg f hrs
    · intro hrs
      have hgs : g r = g s := by simpa [f] using hrs
      exact congrArg (algebraMap R D) (hg hgs)
  let phi : D →ₐ[k] K := (IntermediateField.val F).comp f
  have hphi : ∀ r : R, phi (algebraMap R D r) = MvPolynomial.aeval x r := by
    intro r
    simp [phi, f, g, R, F, IsScalarTower.toAlgHom]
  obtain ⟨nf, hev⟩ := triangularFieldModel_localized_normal_form k K d x m b h p y e
    hp he hyx hyt hyb hzero phi hphi
  let coord := (LinearMap.pi fun a => f.toLinearMap.comp
    (LinearMap.proj a)).comp nf.toLinearMap
  refine ⟨coord, ?_, ?_⟩
  · intro z w hzw
    apply nf.injective
    funext a
    exact hf (congrFun hzw a)
  · intro q
    rw [hev]
    apply Finset.sum_congr rfl
    intro a ha
    rfl


end FieldTheory

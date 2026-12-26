/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.FiniteFractionRootSubstitution

/-!
# A coefficient-root cover for a purely inseparable polynomial field extension

A finite purely inseparable extension of `Frac(R[X])` embeds in the fraction field of a
polynomial ring over the integral closure of `R` in a finite coefficient extension.

## Implementation details

With `F = Frac(R[X])` and common exponent `n`, iterated Frobenius descends to `φ : L → F`. Applying
the finite-fraction root-substitution theorem to `φ(b_i)` for an `F`-basis `b` of `L` gives `E`,
`h : F → Frac(A[T])` with `A = integralClosure R E`, and `z_i` with `z_i^(p^n) = h(φ(b_i))`. The map
`f(y) = Σ_i h((b.repr y)_i) z_i` satisfies `f(y)^(p^n) = h(φ(y))`, and injectivity of Frobenius
in the target field makes it a ring map extending `h`.

## References

* [Stacks, Tag 032O] (second assertion)
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u
set_option autoImplicit false

private theorem extend_from_basis_roots
    (F L M : Type u) [Field F] [Field L] [Field M] [Algebra F L]
    (p n m : ℕ) [Fact p.Prime] [CharP M p]
    (b : Module.Basis (Fin m) F L) (φ : L →+* F)
    (hφ : ∀ c : F, φ (algebraMap F L c) = c ^ (p ^ n))
    (h : F →+* M) (z : Fin m → M) (hz : ∀ i, z i ^ (p ^ n) = h (φ (b i))) :
    ∃ f : L →+* M, ∀ c : F, f (algebraMap F L c) = h c := by
  classical
  let f₀ (y : L) : M := ∑ i, h (b.repr y i) * z i
  have hp (y : L) : f₀ y ^ (p ^ n) = h (φ y) := by
    dsimp only [f₀]
    rw [sum_pow_char_pow]
    simp only [mul_pow, hz, ← map_pow, ← map_mul, ← map_sum]
    congr 1
    conv_rhs => rw [← b.sum_repr y]
    simp only [map_sum, Algebra.smul_def, map_mul, hφ]
  have hinj : Function.Injective (fun x : M ↦ x ^ (p ^ n)) :=
    (iterateFrobenius M p n).injective
  let f : L →+* M :=
    { toFun := f₀
      map_zero' := hinj (by simp only [hp, map_zero, zero_pow (pow_ne_zero n
        (Fact.out : p.Prime).ne_zero)])
      map_one' := hinj (by simp [hp])
      map_add' := fun x y ↦ hinj (by
        dsimp only
        rw [hp, add_pow_char_pow, hp, hp, map_add, map_add])
      map_mul' := fun x y ↦ hinj (by
        dsimp only
        rw [hp, mul_pow, hp, hp, map_mul, map_mul]) }
  refine ⟨f, fun c ↦ hinj ?_⟩
  change f₀ (algebraMap F L c) ^ (p ^ n) = (h c) ^ (p ^ n)
  rw [hp, hφ, map_pow]

/-- A finite purely inseparable extension of `Frac(R[X])` embeds in the fraction
field of a polynomial ring over the integral closure of R in a finite coefficient
extension. The map sends X to a positive power of the new variable. No Japanese,
Noetherian, or normality hypothesis on R is required. -/
theorem exists_purelyInseparable_polynomial_cover
    (R : Type u) [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP (FractionRing (Polynomial R)) p]
    (L : Type u) [Field L] [Algebra (FractionRing (Polynomial R)) L]
    [Algebra (Polynomial R) L] [IsScalarTower (Polynomial R) (FractionRing (Polynomial R)) L]
    [FiniteDimensional (FractionRing (Polynomial R)) L]
    [IsPurelyInseparable (FractionRing (Polynomial R)) L] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra (FractionRing R) E) (_ : Algebra R E)
      (_ : IsScalarTower R (FractionRing R) E) (_ : FiniteDimensional (FractionRing R) E),
    ∃ q : ℕ, 0 < q ∧
      ∃ f : L →+* FractionRing (Polynomial (integralClosure R E)),
        ∀ a : Polynomial R,
          f (algebraMap (Polynomial R) L a) =
            algebraMap (Polynomial (integralClosure R E))
              (FractionRing (Polynomial (integralClosure R E)))
              (Polynomial.eval₂RingHom
                (Polynomial.C.comp (algebraMap R (integralClosure R E)))
                (Polynomial.X ^ q) a) := by
  classical
  let F := FractionRing (Polynomial R)
  let n := IsPurelyInseparable.exponent F L
  let φ : L →+* F := IsPurelyInseparable.iterateFrobenius F L p (le_refl n)
  let b := Module.finBasis F L
  obtain ⟨E, hE, aKE, aRE, ht, hfin, h, hpoly, hroots⟩ :=
    exists_finite_fraction_root_substitution R p n (Module.finrank F L)
      (fun i ↦ φ (b i))
  let := hE
  let := aKE
  let := aRE
  let := ht
  let := hfin
  let M := FractionRing (Polynomial (integralClosure R E))
  have : CharP M p := charP_of_injective_ringHom h.injective p
  choose z hz using hroots
  obtain ⟨f, hf⟩ := extend_from_basis_roots F L M p n (Module.finrank F L) b φ
    (IsPurelyInseparable.iterateFrobenius_algebraMap L p (le_refl n)) h z hz
  refine ⟨E, hE, aKE, aRE, ht, hfin, p ^ n, pow_pos (Fact.out : p.Prime).pos _,
    f, ?_⟩
  intro a
  rw [IsScalarTower.algebraMap_apply (Polynomial R) F L, hf]
  exact hpoly a

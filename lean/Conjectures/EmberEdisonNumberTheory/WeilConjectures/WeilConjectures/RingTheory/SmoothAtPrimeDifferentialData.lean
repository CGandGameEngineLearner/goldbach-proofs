/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.SingularIdeal
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.SmoothLocalizationConormalSplit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.SmoothSplitComplementShrink
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.PrescribedBasisFurtherLocalization

/-!
# Differential basis after a common further shrink

For a smooth presentation with a prescribed conormal basis near a prime, a further
principal localization makes the Kähler differentials free of complementary rank while
preserving the conormal basis.

## Implementation details

The split conormal sequence supplies a finite projective complement; a basis of it is spread
near the prime and the conormal basis is base changed to a common smaller principal open. The
shrink is necessary: stably free complements of free summands need not be free.

## References

* [Stacks, Tag 07C6]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

namespace Algebra

/-- After the prescribed conormal basis is obtained, a further shrink makes the
Kähler differentials free of complementary rank, preserving that conormal basis. -/
theorem exists_smoothAtPrime_differential_data
    (R : Type u) [CommRing R] (n m : ℕ)
    (f : Fin m → MvPolynomial (Fin n) R)
    (a : MvPolynomial (Fin n) R)
    (V : Finset (Fin m)) (c : ℕ)
    (q : PrimeSpectrum (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f)))
    (ha : Ideal.Quotient.mk (Ideal.span (Set.range f)) a ∉
      q.asIdeal)
    (_hcard : V.card = c) (hbound : c ≤ min n m)
    (hsm : Algebra.Smooth R (Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range f)) a))) :
    (∃ (e : Fin c ≃ V),
      ∃ b : Module.Basis (Fin c)
          (Localization.Away
            (Ideal.Quotient.mk (Ideal.span (Set.range f)) a))
          (LocalizedModule.Away
            (Ideal.Quotient.mk (Ideal.span (Set.range f)) a)
            (Ideal.span (Set.range f)).Cotangent),
        ∀ j : Fin c,
          b j = LocalizedModule.mkLinearMap
            (Submonoid.powers
              (Ideal.Quotient.mk (Ideal.span (Set.range f)) a))
            (Ideal.span (Set.range f)).Cotangent
            ((Ideal.span (Set.range f)).toCotangent
              ⟨f (e j).1,
                Ideal.subset_span ⟨(e j).1, rfl⟩⟩)) →
    ∃ a' : MvPolynomial (Fin n) R,
      Ideal.Quotient.mk (Ideal.span (Set.range f)) a' ∉ q.asIdeal ∧
      Algebra.Smooth R (Localization.Away
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) a')) ∧
      (∃ (e : Fin c ≃ V),
      ∃ b : Module.Basis (Fin c)
          (Localization.Away
            (Ideal.Quotient.mk (Ideal.span (Set.range f)) a'))
          (LocalizedModule.Away
            (Ideal.Quotient.mk (Ideal.span (Set.range f)) a')
            (Ideal.span (Set.range f)).Cotangent),
        ∀ j : Fin c,
          b j = LocalizedModule.mkLinearMap
            (Submonoid.powers
              (Ideal.Quotient.mk (Ideal.span (Set.range f)) a'))
            (Ideal.span (Set.range f)).Cotangent
            ((Ideal.span (Set.range f)).toCotangent
              ⟨f (e j).1,
                Ideal.subset_span ⟨(e j).1, rfl⟩⟩)) ∧
      Nonempty (Module.Basis (Fin (n - c))
      (Localization.Away
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) a'))
      (KaehlerDifferential R
        (Localization.Away
          (Ideal.Quotient.mk (Ideal.span (Set.range f)) a')))) := by
  classical
  intro hb
  obtain ⟨e, b, hb⟩ := hb
  let I := Ideal.span (Set.range f)
  let A := MvPolynomial (Fin n) R ⧸ I
  let ā : A := Ideal.Quotient.mk I a
  have : Smooth R (Localization.Away ā) := hsm
  obtain ⟨d, π, hd, hπ, hl, hinj, hsurj, hker, hs, hsplit⟩ :=
    smooth_localization_conormal_split R n I ā
  obtain ⟨t, ht, hsm', hdiff⟩ :=
    exists_smooth_split_complement_shrink R A ā q.asIdeal ha n c
      (le_trans hbound (min_le_left n m))
      (LocalizedModule.Away ā I.Cotangent) b hsm hsplit
  obtain ⟨t', ht'⟩ := Ideal.Quotient.mk_surjective t
  have hmul : Ideal.Quotient.mk I (a * t') = ā * t := by
    rw [map_mul, ht']
  obtain ⟨b', hb'⟩ := Module.Basis.exists_prescribed_basis_away_mul ā t
    (fun j : Fin c ↦ I.toCotangent
      ⟨f (e j).1, Ideal.subset_span ⟨(e j).1, rfl⟩⟩) b hb
  dsimp only [I] at hmul
  refine ⟨a * t', ?_, ?_, ?_, ?_⟩
  · rw [hmul]
    exact q.asIdeal.primeCompl.mul_mem ha ht
  · rw [hmul]
    exact hsm'
  · refine ⟨e, ?_⟩
    rw [hmul]
    exact (show ∃ b', ∀ j : Fin c,
      b' j = LocalizedModule.mkLinearMap (Submonoid.powers (ā * t)) I.Cotangent
        (I.toCotangent ⟨f (e j).1, Ideal.subset_span ⟨(e j).1, rfl⟩⟩) from ⟨b', hb'⟩)
  · rw [hmul]
    exact hdiff

end Algebra

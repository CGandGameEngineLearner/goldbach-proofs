/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # A simultaneous finite free splitting extension

A finite family of monic polynomials over a commutative ring splits simultaneously over a
single faithful finite free algebra.

## Implementation details

The polynomials are split one at a time by `Polynomial.Monic.exists_splits_map`, earlier
factorizations being mapped into each new extension, and the finite free bases are composed by
transitivity. Nontriviality and freeness imply faithfulness; for the zero ring the identity
extension suffices.

## References

* Stacks Project, Tag 03HW (Morphisms) and the Algebra chapter on adjoining roots.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open Polynomial

/-- Successively split a finite family over nonzero finite free extensions. -/
private theorem exists_nontrivial_splitting (n : ℕ) (R : Type u) [CommRing R]
    [Nontrivial R] (P : Fin n → R[X]) (hP : ∀ i, (P i).Monic) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (_ : Module.Finite R S) (_ : Module.Free R S) (_ : Nontrivial S),
      ∀ i, ((P i).map (algebraMap R S)).Splits := by
  induction n generalizing R with
  | zero =>
    exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨T, _, _, _, _, _, hT⟩ := (hP 0).exists_splits_map
    obtain ⟨S, _, _, _, _, _, hS⟩ := ih T
      (fun i ↦ (P i.succ).map (algebraMap R T)) (fun i ↦ (hP i.succ).map _)
    algebraize [(algebraMap T S).comp (algebraMap R T)]
    refine ⟨S, inferInstance, inferInstance, Module.Finite.trans T S,
      Module.Free.trans (R := R) (S := T), inferInstance, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [IsScalarTower.algebraMap_eq R T S, ← Polynomial.map_map]
      exact hT.map _
    · rw [IsScalarTower.algebraMap_eq R T S, ← Polynomial.map_map]
      exact hS j

/-- A finite family of monic polynomials over `R` splits over one faithful finite free
`R`-algebra. -/
theorem exists_faithful_finite_free_splitting (R : Type u) [CommRing R]
    (n : ℕ) (P : Fin n → R[X]) (hP : ∀ i, (P i).Monic) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (_ : Module.Finite R S) (_ : Module.Free R S) (_ : FaithfulSMul R S),
      ∀ i, ((P i).map (algebraMap R S)).Splits := by
  classical
  cases subsingleton_or_nontrivial R
  · refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    intro i
    have hz : (P i).map (algebraMap R R) = 0 := Subsingleton.elim _ _
    rw [hz]
    exact Polynomial.Splits.zero
  · obtain ⟨S, _, _, _, _, _, hs⟩ := exists_nontrivial_splitting n R P hP
    exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hs⟩

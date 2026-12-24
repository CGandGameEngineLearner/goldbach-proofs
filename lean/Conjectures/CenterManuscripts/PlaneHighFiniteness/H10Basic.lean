import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H00PlaneModel
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H09Fibre
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H07Centre
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H08Constant

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/PlaneModel/Basic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField Module MvPolynomial Polynomial.Bivariate

universe u

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem adjoin_pair_eq_top_iff {x y : K} : k⟮x, y⟯ = ⊤ ↔ k⟮x⟯⟮y⟯ = ⊤ := by
  rw [← adjoin_simple_adjoin_simple, restrictScalars_eq_top_iff]

theorem exists_isPlaneModel_of_irreducible {k : Type u} [Field k] {G : MvPolynomial (Fin 2) k}
    (irreducible : Irreducible G) (ne : G.degreeOf 1 ≠ 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (x y : K), IsPlaneModel G x y := by

  have := (Ideal.span_singleton_prime irreducible.ne_zero).2 irreducible.prime
  obtain ⟨K, _, _, w, top, ker⟩ := (Ideal.span {G}).exists_ker_aeval_eq
  obtain ⟨⟨x, y⟩, rfl : ![x, y] = w⟩ := (finTwoArrowEquiv K).symm.surjective w
  have relations (H) : aeval ![x, y] H = 0 ↔ G ∣ H := by
    rw [← Ideal.mem_span_singleton, ← ker, RingHom.mem_ker]
  have free : Transcendental k x := (AlgebraicIndependent.of_degreeOf_ne_zero
    (fun H ↦ (relations H).1) finSuccEquivLast.symm ne).transcendental 0
  exact ⟨K, _, _, x, y, ⟨irreducible, free, (relations G).2 dvd_rfl⟩,
    by rwa [Matrix.range_cons_cons_empty] at top⟩

theorem exists_isIrreducibleEquation [IsFunctionField k K] {x : K} (hx : Transcendental k x)
    (y : K) : ∃ G, IsIrreducibleEquation (k := k) G x y := by

  have dependent : ¬ AlgebraicIndependent k ![x, y] := fun free ↦ by
    simpa [IsFunctionField.trdeg_eq] using free.lift_cardinalMk_le_trdeg
  obtain ⟨G, G_mem, G_prime⟩ :=
    (RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot
      (mt algebraicIndependent_iff_ker_eq_bot.2 dependent)
  exact ⟨G, G_prime.irreducible, hx, G_mem⟩

variable {G : MvPolynomial (Fin 2) k} {x y : K}

namespace IsIrreducibleEquation

variable (h : IsIrreducibleEquation G x y)
include h

theorem aeval_eq_zero_iff_dvd (H : MvPolynomial (Fin 2) k) : aeval ![x, y] H = 0 ↔ G ∣ H :=
  AlgebraicIndependent.aeval_eq_zero_iff_dvd (e := finSuccEquivLast.symm)
    (algebraicIndependent_unique_type_iff.2 h.transcendental) h.irreducible h.aeval_eq_zero H

theorem specializesOver_of_aeval_eq_zero {A : Type*} [CommRing A] [Algebra k A] {p : Fin 2 → A}
    (root : aeval p G = 0) :
    SpecializesOver k ![x, y] p :=
  fun H hH ↦ zero_dvd_iff.1 (root ▸ map_dvd _ ((h.aeval_eq_zero_iff_dvd H).1 hH))

theorem exists_mem_fibre [IsFunctionField k K] {p : Fin 2 → k} (root : eval p G = 0) :
    ∃ P, ∀ i, P ∈ fibre k (![x, y] i) (p i) :=
  (Place.chevalley_exists_mem_fibre _ _ (h.specializesOver_of_aeval_eq_zero root)).imp
    fun P hP i ↦ by simpa using hP (X i)

theorem degreeOf_ne_zero : G.degreeOf 1 ≠ 0 := by
  obtain ⟨irreducible, hx, root⟩ := h
  obtain ⟨H, rfl⟩ := (equivMvPolynomial k).surjective G
  rw [aeval_equivMvPolynomial, aevalAeval_eq_eval₂] at root
  rw [degreeOf_one_equivMvPolynomial]
  exact (H.natDegree_pos_of_eval₂_root (ne_zero_of_map irreducible.ne_zero) _ root
    (transcendental_iff.1 hx)).ne'

theorem totalDegree_pos : 0 < G.totalDegree :=
  h.degreeOf_ne_zero.pos.trans_le (degreeOf_le_totalDegree ..)

theorem natDegree_minpoly : (minpoly k⟮x⟯ y).natDegree = G.degreeOf 1 := by
  have others : Set.range (![x, y] ∘ finSuccEquivLast.symm ∘ some) = {x} := Set.range_unique
  rw [← others]
  exact AlgebraicIndependent.natDegree_minpoly_eq_degreeOf (e := finSuccEquivLast.symm)
    (algebraicIndependent_unique_type_iff.2 h.transcendental) h.irreducible h.aeval_eq_zero

theorem isIntegral : IsIntegral k⟮x⟯ y :=
  minpoly.ne_zero_iff.1 fun zero ↦ h.degreeOf_ne_zero (by simp [← h.natDegree_minpoly, zero])

theorem degreeOf_mul_finrank : G.degreeOf 1 * finrank k⟮x, y⟯ K = finrank k⟮x⟯ K := by
  rw [← h.natDegree_minpoly, ← adjoin.finrank h.isIntegral, ← adjoin_simple_adjoin_simple]
  have : Free k⟮x⟯ k⟮x⟯⟮y⟯ := .of_divisionRing ..
  exact finrank_mul_finrank k⟮x⟯ k⟮x⟯⟮y⟯ K

theorem C_mul {c : k} (hc : c ≠ 0) : IsIrreducibleEquation (C c * G) x y :=
  { h with
    irreducible := (irreducible_isUnit_mul (hc.isUnit.map C)).2 h.irreducible
    aeval_eq_zero := by simp [h.aeval_eq_zero] }

theorem swap (hy : Transcendental k y) : IsIrreducibleEquation (rename (Equiv.swap 0 1) G) y x where
  irreducible := h.irreducible.map (renameEquiv k (Equiv.swap 0 1))
  transcendental := hy
  aeval_eq_zero := by rw [aeval_rename, Matrix.cons_cons_comp_swap_zero_one, h.aeval_eq_zero]

end IsIrreducibleEquation

namespace IsPlaneModel

variable (h : IsPlaneModel G x y)
include h

theorem exists_algHom {L : Type*} [Field L] [Algebra k L] {r s : L}
    (generic : IsIrreducibleEquation G r s) : ∃ ι : K →ₐ[k] L, ι x = r ∧ ι y = s := by

  obtain ⟨ι, hι⟩ :=
    (h.specializesOver_of_aeval_eq_zero generic.aeval_eq_zero).exists_algHom_comp_eq
      (generic.specializesOver_of_aeval_eq_zero h.aeval_eq_zero)
      (by rw [Matrix.range_cons_cons_empty, h.adjoin_eq_top])
  exact ⟨ι, congrFun hι 0, congrFun hι 1⟩

theorem map {L : Type*} [Field L] [Algebra k L] (e : K ≃ₐ[k] L) : IsPlaneModel G (e x) (e y) where
  irreducible := h.irreducible
  transcendental := (isAlgebraic_algHom_iff e.toAlgHom e.injective).not.2 h.transcendental
  aeval_eq_zero := by
    have value := congrArg e.toAlgHom h.aeval_eq_zero
    rwa [comp_aeval_apply, map_zero, ← FinVec.etaExpand_eq fun _ ↦ _] at value
  adjoin_eq_top := by
    simpa [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] using
      congrArg (IntermediateField.map e.toAlgHom) h.adjoin_eq_top

theorem isIntegrallyClosedIn_of_irreducible_map [CharZero k]
    (irreducible : Irreducible (G.map (algebraMap k (algebraicClosure k K)))) :
      IsIntegrallyClosedIn k K := by

  let E := algebraicClosure k K
  have equation : IsIrreducibleEquation (G.map (algebraMap k E)) x y :=
    ⟨irreducible, h.transcendental.extendScalars E, (aeval_map_algebraMap ..).trans h.aeval_eq_zero⟩
  have conjugate (g : K →ₐ[k] AlgebraicClosure K) : SpecializesOver E ![x, y] (g ∘ ![x, y]) :=
    equation.specializesOver_of_aeval_eq_zero
      ((aeval_map_algebraMap ..).trans (SpecializesOver.algHom_comp _ g G h.aeval_eq_zero))
  have top : adjoin k (Set.range ![x, y]) = ⊤ := by
    rw [Matrix.range_cons_cons_empty, h.adjoin_eq_top]
  exact .of_forall_specializesOver_conjugate E (.id ..) top conjugate

theorem finrank_eq_degreeOf : finrank k⟮x⟯ K = G.degreeOf 1 := by
  rw [← h.degreeOf_mul_finrank, h.adjoin_eq_top, IntermediateField.finrank_top, mul_one]

theorem finrank_le_totalDegree : finrank k⟮x⟯ K ≤ G.totalDegree :=
  h.finrank_eq_degreeOf.trans_le (degreeOf_le_totalDegree G 1)

theorem finiteDimensional : FiniteDimensional k⟮x⟯ K :=
  .of_finrank_pos (by grind [h.finrank_eq_degreeOf, h.degreeOf_ne_zero])

theorem powers_independent :
    LinearIndependent k⟮x⟯ fun j : Fin (finrank k⟮x⟯ K) ↦ y ^ (j : ℕ) := by
  rw [h.finrank_eq_degreeOf, ← h.natDegree_minpoly]
  exact linearIndependent_pow y

theorem isFunctionField [PerfectField k] : IsFunctionField k K :=
  have := h.finiteDimensional
  .of_finiteDimensional h.transcendental

end IsPlaneModel

end Curve

import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H12Degree
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H05LinearSys
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H10Basic
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H06RiemannRoch

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/PlaneModel/Monic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Polynomial Bivariate IntermediateField

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem aeval_map_eq_aevalAeval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra R K]
    [Algebra A K] [IsScalarTower R A K] (s : A) (y : K) (u : R[X][Y]) :
    aeval y (u.map (aeval s).toRingHom) = aevalAeval (algebraMap A K s) y u := by
  rw [aeval_def, eval₂_map, aevalAeval_eq_eval₂]
  exact congrArg (eval₂ · y u) (RingHom.ext fun p ↦ (aeval_algebraMap_apply K s p).symm)

variable {G : k[X][Y]} {t y : K}

theorem aevalAeval_mem_fibre {P : Place k K} {a b : k} (ha : P ∈ fibre k t a)
    (hb : P ∈ fibre k y b) (G : k[X][Y]) : P ∈ fibre k (aevalAeval t y G) (G.evalEval a b) := by
  rw [← aeval_equivMvPolynomial, ← eval_equivMvPolynomial]
  exact Place.aeval_mem_fibre (Fin.forall_fin_two.2 ⟨ha, hb⟩) _

theorem exists_monic_isIrreducibleEquation [IsFunctionField k K] (ht : Transcendental k t)
    (regular : ∀ P : Place k K, P.1 t ≤ 1 → P.1 y ≤ 1) :
    ∃ G : k[X][Y], G.Monic ∧ IsIrreducibleEquation (equivMvPolynomial k G) t y := by

  let := (aeval t : k[X] →ₐ[k] K).toAlgebra
  have integral : IsIntegral k[X] y :=
    isIntegral_iff_valuation_le_one.2 fun P finite ↦ regular P (aeval_X (R := k) t ▸ finite X :)
  refine ⟨minpoly k[X] y, minpoly.monic integral, (minpoly.irreducible integral).map _, ht, ?_⟩
  rw [aeval_equivMvPolynomial, aevalAeval_eq_eval₂]
  exact minpoly.aeval k[X] y

namespace IsIrreducibleEquation

variable (hG : IsIrreducibleEquation (equivMvPolynomial k G) t y)
include hG

theorem aevalAeval_eq_zero_iff_dvd_of_irreducible {u : k[X][Y]} : aevalAeval t y u = 0 ↔ G ∣ u := by
  rw [← aeval_equivMvPolynomial, hG.aeval_eq_zero_iff_dvd, map_dvd_iff]

theorem aevalAeval_eq_zero : aevalAeval t y G = 0 :=
  hG.aevalAeval_eq_zero_iff_dvd_of_irreducible.2 dvd_rfl

theorem evalEval_eq_zero_iff [IsFunctionField k K] {a b : k} :
    G.evalEval a b = 0 ↔ ∃ P ∈ fibre k t a, P ∈ fibre k y b := by
  refine ⟨fun root ↦ ?_, fun ⟨P, ha, hb⟩ ↦ ?_⟩
  · simpa using hG.exists_mem_fibre ((eval_equivMvPolynomial ..).trans root)
  · rw [← fibre.value_eq (aevalAeval_mem_fibre ha hb G), hG.aevalAeval_eq_zero, map_zero]

theorem associated_minpoly :
    Associated (minpoly k⟮t⟯ y) (G.map (aeval (AdjoinSimple.gen k t)).toRingHom) := by
  have gen : Transcendental k (AdjoinSimple.gen k t) := mt isAlgebraic_iff.1 hG.transcendental
  refine associated_of_dvd_of_natDegree_le
    (minpoly.dvd _ _ ((aeval_map_eq_aevalAeval ..).trans hG.aevalAeval_eq_zero))
    ((Polynomial.map_ne_zero_iff (transcendental_iff_injective.1 gen)).2
      (ne_zero_of_map hG.irreducible.ne_zero)) ?_
  grw [natDegree_map_le, hG.natDegree_minpoly, degreeOf_one_equivMvPolynomial]

theorem map_eq_minpoly (monic : G.Monic) :
    G.map (aeval (AdjoinSimple.gen k t)).toRingHom = minpoly k⟮t⟯ y :=
  eq_of_monic_of_associated (monic.map _) (minpoly.monic hG.isIntegral) hG.associated_minpoly.symm

end IsIrreducibleEquation

section Separating

variable [PerfectField k] [IsFunctionField k K] {H : MvPolynomial (Fin 2) k}
    (hH : IsIrreducibleEquation H t y)
  (ht : diff k t ≠ 0)
include hH ht

theorem IsIrreducibleEquation.aeval_pderiv_ne_zero : (H.pderiv 1).aeval ![t, y] ≠ 0 := by
  obtain ⟨G, rfl⟩ := (equivMvPolynomial k).surjective H
  have separable : IsSeparable k⟮t⟯ y := (isSeparating_iff_diff_ne_zero.2 ht).separable.1 y
  rw [pderiv_one_equivMvPolynomial, aeval_equivMvPolynomial, ← AdjoinSimple.algebraMap_gen k t,
    ← aeval_map_eq_aevalAeval, ← derivative_map]
  exact (hH.associated_minpoly.separable separable).aeval_derivative_ne_zero
    ((aeval_map_eq_aevalAeval ..).trans hH.aevalAeval_eq_zero)

theorem IsIrreducibleEquation.derivation_eq_neg_pderiv_div_pderiv :
    derivation k t y = -(H.pderiv 0).aeval ![t, y] / (H.pderiv 1).aeval ![t, y] := by
  rw [eq_div_iff (hH.aeval_pderiv_ne_zero ht), eq_neg_iff_add_eq_zero, add_comm, mul_comm]
  simpa [hH.aeval_eq_zero, derivation_self ht] using
    ((derivation k t).map_aeval_eq_sum_pderiv ![t, y] H).symm

end Separating

structure IsMonicPlaneModel (G : k[X][Y]) (t y : K) :
    Prop extends IsPlaneModel (equivMvPolynomial k G) t y where
  monic : G.Monic

namespace IsMonicPlaneModel

noncomputable abbrev derivY (_ : IsMonicPlaneModel G t y) : K := aevalAeval t y G.derivative

noncomputable def form (hG : IsMonicPlaneModel G t y) : Ω[K⁄k] := hG.derivY⁻¹ • diff k t

variable (hG : IsMonicPlaneModel G t y)

section Integral

variable {R : Type*} [CommRing R] [Algebra R k] [Algebra R K] [IsScalarTower R k K]
  (G_mem : G ∈ lifts (mapRingHom (algebraMap R k)))
include hG G_mem

theorem isIntegral_of_mem_lifts {A : Type*} [CommRing A] [Algebra R A] [Algebra A K]
    [IsScalarTower R A K] (s : A) (hs : algebraMap A K s = t) : IsIntegral A y := by

  obtain ⟨G, rfl, -, monic⟩ := lifts_and_natDegree_eq_and_monic G_mem hG.monic
  have root : aeval y (G.map (aeval s).toRingHom) = 0 := by
    rw [← hG.aevalAeval_eq_zero, aevalAeval_map_algebraMap, aeval_map_eq_aevalAeval, hs]
  exact ⟨_, monic.map _, root⟩

theorem adjoin_le_integralOver : Algebra.adjoin R {t, y} ≤ integralOver R {t} :=
  Algebra.adjoin_le <| Set.pair_subset (subset_integralOver rfl) <|
    hG.isIntegral_of_mem_lifts G_mem ⟨t, Algebra.self_mem_adjoin_singleton R t⟩ rfl

end Integral

theorem derivY_eq_aeval_minpoly : hG.derivY = aeval y (minpoly k⟮t⟯ y).derivative := by
  rw [← hG.map_eq_minpoly hG.monic, derivative_map, aeval_map_eq_aevalAeval,
    AdjoinSimple.algebraMap_gen]

variable [CharZero k]

theorem derivY_ne_zero : hG.derivY ≠ 0 := by
  have := hG.isFunctionField
  simpa only [pderiv_one_equivMvPolynomial, aeval_equivMvPolynomial] using
    hG.aeval_pderiv_ne_zero hG.transcendental.diff_ne_zero

theorem form_ne_zero : hG.form ≠ 0 :=
  have := hG.isFunctionField
  smul_ne_zero (inv_ne_zero hG.derivY_ne_zero) hG.transcendental.diff_ne_zero

theorem derivY_smul_form : hG.derivY • hG.form = diff k t :=
  smul_inv_smul₀ hG.derivY_ne_zero _

end IsMonicPlaneModel

end Curve

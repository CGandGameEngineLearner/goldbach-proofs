import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Extension/Centre.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open WithZero

namespace Curve.Place

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [CommRing R]

theorem isUnitIn_ring_iff {P : Place k K} {f : K} : IsUnitIn P.ring f ↔ P.1 f = 1 :=
  P.ring.valuation_eq_one_iff_isUnitIn.symm.trans
    P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm

theorem ord_eq_zero_of_isUnitIn {P : Place k K} {f : K} (hf : IsUnitIn P.ring f) : P.ord f = 0 :=
  (P.1.ord_eq_zero_iff hf.ne_zero).2 (isUnitIn_ring_iff.1 hf)

section LocalRing

open FunctionField

variable {σ : Type*} {P Q : Place k K} {z : σ → K} {p : σ → k} {f : K}
  (hP : ∀ i, P ∈ fibre k (z i) (p i))
include hP

theorem specializesOver_of_mem_fibre : SpecializesOver k z p :=
  fun H zero ↦ fibre.unique (P.aeval_mem_fibre hP H) (by simp [mem_fibre, zero])

theorem exists_common_value (hf : f ∈ localAt (Algebra.adjoin k (.range z)) P.ring) :
    ∃ c, ∀ Q : Place k K, (∀ i, Q ∈ fibre k (z i) (p i)) → Q ∈ fibre k f c := by

  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨_, ⟨G, rfl⟩, unit, H, eq : H.aeval z = G.aeval z * f⟩ := hf
  replace unit : P.1 (G.aeval z) = 1 :=
    P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 unit
  have ne : G.eval p ≠ 0 :=
    (P.valuation_lt_one_iff_of_mem_fibre (P.aeval_mem_fibre hP G)).not.1 unit.not_lt
  refine ⟨(G.eval p)⁻¹ * H.eval p, fun Q hQ ↦ ?_⟩
  simpa [eq, P.ne_zero_of_valuation_eq unit] using
    mul_mem_fibre (inv_mem_fibre (Q.aeval_mem_fibre hQ G) ne) (Q.aeval_mem_fibre hQ H)

theorem eq_of_common_values (hQ : ∀ i, Q ∈ fibre k (z i) (p i))
    (normal : (localAt (Algebra.adjoin k (.range z)) P.ring : Set K) = P.ring) : P = Q :=
  eq_of_ring_le fun _ hf ↦
    have ⟨_, value⟩ := exists_common_value hP (normal.ge hf)
    fibre.valuation_le_one (value Q hQ)

end LocalRing

variable [IsFunctionField k K]

theorem chevalley_exists_mem_fibre [Algebra k R] (φ : R →ₐ[k] K) (χ : R →ₐ[k] k)
    (ker_le : RingHom.ker φ ≤ RingHom.ker χ) : ∃ P : Place k K, ∀ r, P ∈ fibre k (φ r) (χ r) := by

  have prime := RingHom.ker_isPrime χ
  obtain ⟨V, hV⟩ := (RingHom.ker χ).exists_valuationSubring_lt_one_iff φ.toRingHom ker_le
  have close (r) : V.valuation (φ r - algebraMap k K (χ r)) < 1 := by
    simpa using (hV (r - algebraMap k R (χ r))).2
  have constants (c : k) : algebraMap k K c ∈ V := by simpa using (hV (algebraMap k R c)).1
  obtain ⟨P, le⟩ := exists_place_ring_le_valuationSubring V constants
  exact ⟨P, fun r ↦ P.valuation_ring_lt_one_iff.1
    (ValuationSubring.nonunits_le_nonunits.2 le (close r))⟩

theorem isEquiv_comap_of_pole {k' E : Type*} [Field k'] [Field E] [Algebra k' E]
    {P : Place k K} {Q : Place k' E} {φ : K →+* E} {f : K}
    (constants : (Q.ring.comap φ).IsOver k) (regular : f ∈ P.affineRing)
    (pole : 1 < Q.1 (φ f)) : (Q.1.comap φ).IsEquiv P.1 := by

  have proper : Q.ring.comap φ ≠ ⊤ := fun top ↦ pole.not_ge (top.ge trivial)
  obtain ⟨P', eq⟩ := (eq_top_or_exists_ring_eq _ constants).resolve_left proper
  obtain rfl : P' = P := by_contra fun ne ↦ pole.not_ge (eq.le (regular P' ne))
  exact (Valuation.isEquiv_iff_valuationSubring _ _).2 eq.symm

end Curve.Place

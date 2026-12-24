import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Differential/Basis.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Module Set Submodule

namespace Curve

variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] {x y : K} {n : ℕ} {q : κ → K}

variable (k) in

structure IsPluricanonicalBasis (x : K) (n : ℕ) (q : κ → K) : Prop where

  linearIndependent : LinearIndependent k q

  span_eq : span k (range q) = pluricanonical k x n

theorem basis_isPluricanonicalBasis (e : Basis κ k (pluricanonical k x n)) :
    IsPluricanonicalBasis k x n (e · : κ → K) where
  linearIndependent := e.linearIndependent.map' _ (ker_subtype _)
  span_eq := (span_range_subtype_eq_top_iff _ fun i ↦ (e i).2).1 e.span_eq

variable (k x n) in

theorem exists_isPluricanonicalBasis [IsFunctionField k K] :
    ∃ r, ∃ q : Fin r → K, IsPluricanonicalBasis k x n q :=
  ⟨_, _, basis_isPluricanonicalBasis (finBasis k (pluricanonical k x n))⟩

namespace IsPluricanonicalBasis

theorem finrank_eq {r : ℕ} {q : Fin r → K} (hq : IsPluricanonicalBasis k x n q) :
    finrank k (pluricanonical k x n) = r := by
  rw [← hq.span_eq, finrank_span_eq_card hq.linearIndependent, Fintype.card_fin]

variable (hq : IsPluricanonicalBasis k x n q)
include hq

theorem mem (i : κ) : q i ∈ pluricanonical k x n := hq.span_eq ▸ subset_span ⟨i, rfl⟩

open scoped Matrix.Module in

theorem exists_det_ne_zero [Fintype κ] [DecidableEq κ] {q' : κ → K}
    (hq' : IsPluricanonicalBasis k x n q') :
    ∃ g : Matrix κ κ k, g.det ≠ 0 ∧ q' = g • q := by
  obtain ⟨g, ne, eq⟩ :=
    hq'.linearIndependent.exists_det_ne_zero_of_mem_span fun i ↦ hq.span_eq.ge (hq'.mem i)
  exact ⟨g, ne, (funext eq).symm⟩

theorem of_coordinate [PerfectField k] [IsFunctionField k K] (hx : diff k x ≠ 0)
    (hy : diff k y ≠ 0) :
    IsPluricanonicalBasis k y n (q · * derivation k y x ^ n) := by

  let μ : K ≃ₗ[k] K :=
    (Units.mk0 _ (pow_ne_zero n (derivation_ne_zero hy hx))).mulRightLinearEquiv k
  refine ⟨hq.linearIndependent.map' _ μ.ker, ?_⟩
  ext ψ
  obtain ⟨φ, rfl⟩ := μ.surjective ψ
  calc μ φ ∈ span k (range (μ ∘ q)) ↔ φ ∈ pluricanonical k x n := by
        rw [range_comp, ← hq.span_eq]
        exact apply_mem_span_image_iff_mem_span μ.injective
    _ ↔ μ φ ∈ pluricanonical k y n := (mul_derivation_pow_mem_pluricanonical_iff hx hy).symm

end IsPluricanonicalBasis

end Curve

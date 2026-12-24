import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H09Fibre
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H21Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Differential/LocalCoordinate.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Set Submodule WithZero

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {J : ℕ}

variable (D J) in

def wronskianQuotients {ι : Type*} (φ : ι → K) : Set K := {u | ∃ j ≤ J, ∃ a a' : Fin j → ι,
  u = D.iterateWronskian (φ ∘ a) / D.iterateWronskian (φ ∘ a')}

theorem wronskianQuotients_subset {φ : Fin (J + 2) → K} {b : Fin (J + 2)} (ne : φ b ≠ 0) :
    wronskianQuotients D J (fun i ↦ D (φ (b.succAbove i) / φ b)) ⊆
      wronskianQuotients D (J + 1) φ := by
  rintro _ ⟨j, j_le, a, a', rfl⟩
  refine ⟨j + 1, by omega, Fin.cons b (b.succAbove ∘ a), Fin.cons b (b.succAbove ∘ a'), ?_⟩
  simp [D.iterateWronskian_succ, mul_div_mul_left _ _ (pow_ne_zero _ ne), Function.comp_def, ne]

variable [CharZero k] [IsAlgClosed k] [IsFunctionField k K]

namespace Place

variable (P : Place k K) (hD : D ≠ 0) {φ : Fin (J + 1) → K} (independent : LinearIndependent k φ)
include hD independent

theorem exists_two_mul_le_ord (ramified : ∀ u ∈ wronskianQuotients D J φ,
      diff k u ≠ 0 → P.ordForm (diff k u) ≠ 0) :
    ∃ b, ∃ w ≠ 0, φ b * w ∈ span k (range φ) ∧ 2 * J ≤ P.ord w := by
  induction J with
  | zero => exact ⟨0, 1, one_ne_zero, subset_span (by simp), by simp⟩
  | succ J ih =>

  obtain ⟨b, least⟩ := Finite.exists_max fun i ↦ P.1 (φ i)
  have ne := independent.ne_zero b
  let ψ (i) := φ (b.succAbove i) / φ b
  have regular (i) : P.1 (ψ i) ≤ 1 := by simpa [ψ] using div_le_one_of_le₀ (least _) zero_le

  have derived : LinearIndependent k fun i ↦ D (ψ i) :=
    D.linearIndependent_apply_div (fun _ ↦ mem_range_of_derivation_eq_zero hD) independent b
  obtain ⟨a, g, g_ne, mem, many⟩ :=
    ih derived fun u hu ↦ ramified u (wronskianQuotients_subset ne hu)
  obtain ⟨c, Dv⟩ := (mem_span_range_iff_exists_fun k).1 mem
  let v := ∑ i, c i • ψ i

  have Dψ : D (ψ a) ≠ 0 := derived.ne_zero a
  have dψ : diff k (ψ a) ≠ 0 := diff_ne_zero_of_apply_ne_zero D Dψ
  have quotient : ψ a ∈ wronskianQuotients D (J + 1) φ :=
    ⟨1, by omega, ![b.succAbove a], ![b], by simp [ψ, Derivation.iterateWronskian]⟩
  have pos : 0 < P.ordForm (diff k (ψ a)) :=
    (P.ordForm_diff_nonneg (regular a)).lt_of_ne' (ramified _ quotient dψ)

  have g_eq : g = derivation k (ψ a) v := mul_left_cancel₀ Dψ <| by
    rw [← Dv, mul_comm, ← apply_eq_derivation_mul_apply dψ D v]
    simp [v]
  have dv : diff k v ≠ 0 := diff_ne_zero_of_apply_ne_zero _ (g_eq.symm.trans_ne g_ne)
  have hv : Transcendental k v := transcendental_of_diff_ne_zero dv
  rw [g_eq, P.ord_derivation dψ dv, P.ordForm_diff_eq_ord_sub_value hv] at many
  set e := P.value v
  set w := v - algebraMap k K e
  have combination : φ b * w = ∑ i, c i • φ (b.succAbove i) - e • φ b := by
    simp [w, v, ψ, mul_comm (φ b), sub_mul, Finset.sum_mul, ne, ← Algebra.smul_def]
  exact ⟨b, w, sub_algebraMap_ne_zero_of_transcendental hv e, combination ▸ sub_mem
    (sum_smul_mem _ c fun _ _ ↦ subset_span ⟨_, rfl⟩) (smul_mem _ e (subset_span ⟨b, rfl⟩)),
    by omega⟩

open IntermediateField Module in

theorem exists_wronskian_div_localCoordinate {E : Divisor k K} (mem : range φ ⊆ E.sections)
    (deg_lt : E.deg < 2 * J) : ∃ u ∈ wronskianQuotients D J φ,
      diff k u ≠ 0 ∧ P.ordForm (diff k u) = 0 := by

  by_contra! ramified
  obtain ⟨b, w, -, combination, many⟩ := P.exists_two_mul_le_ord hD independent ramified
  refine deg_lt.not_ge ?_
  calc 2 * J ≤ |P.ord w| := many.trans (le_abs_self _)
    _ ≤ finrank k⟮w⟯ K := P.abs_ord_le_finrank w
    _ ≤ E.deg := Divisor.finrank_le_deg_of_mul_mem (independent.ne_zero b) (mem ⟨b, rfl⟩)
      (span_le.2 mem combination)

end Place

end Curve

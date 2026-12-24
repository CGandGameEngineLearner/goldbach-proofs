import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H11Bezoutian
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H14Monic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/Model.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Curve MvPolynomial IntermediateField Module

noncomputable section

namespace PlaneModel

variable {k : Type} [Field k] {N m : ℕ} {G : MvPolynomial (Fin 2) k}

variable (N m G) in

def IsOrbifoldHyperbolic : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : IsFunctionField k L) (t s : L),
    IsIrreducibleEquation G t s ∧ diff k t ≠ 0 ∧ finrank k⟮t⟯ L + finrank k⟮s⟯ L ≤ N ∧
      (m + 1) * (finrank k⟮t⟯ L + finrank k⟮s⟯ L) < m * finrank k⟮derivation k t s⟯ L

namespace IsOrbifoldHyperbolic

variable (h : IsOrbifoldHyperbolic N m G)
include h

theorem one_le : 1 ≤ m := by
  obtain ⟨L, _, _, _, t, s, -, -, -, lt_deg⟩ := h
  exact Nat.pos_of_mul_pos_right lt_deg.pos

theorem totalDegree_mem : G.totalDegree ∈ Set.Ioc 0 N := by
  obtain ⟨L, _, _, _, t, s, equation, -, deg_le, -⟩ := h
  exact ⟨equation.totalDegree_pos, equation.totalDegree_le_finrank_add.trans deg_le⟩

theorem pos : 0 < N := h.totalDegree_mem.1.trans_le h.totalDegree_mem.2

theorem ne_zero : G ≠ 0 := fun zero ↦ by simpa [zero] using h.totalDegree_mem.1

theorem totalDegree_le : G.totalDegree ≤ N := h.totalDegree_mem.2

theorem C_mul {c : k} (ne : c ≠ 0) : IsOrbifoldHyperbolic N m (C c * G) := by
  obtain ⟨L, _, _, _, t, s, equation, degrees⟩ := h
  exact ⟨L, _, _, ‹_›, t, s, equation.C_mul ne, degrees⟩

theorem independent_pderiv_pow {p e : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k]
    (large : m * N * e < p) : IsIndependentMod (fun _ ↦ p + p / m + e) G (pderiv · G ^ p) := by

  intro x x_le relation
  obtain ⟨L, _, _, _, t, s, equation, dt, deg_le, lt_deg⟩ := h
  have : CharP L p := charP_of_injective_algebraMap' k p
  simp only [← equation.aeval_eq_zero_iff_dvd] at relation ⊢
  let γ (l) := aeval ![t, s] (x l)
  have quotient : γ 0 * derivation k t s ^ p = γ 1 := by
    rw [equation.derivation_eq_neg_pderiv_div_pderiv dt, div_pow, neg_pow, neg_one_pow_char,
      ← mul_div_assoc, div_eq_iff (pow_ne_zero p (equation.aeval_pderiv_ne_zero dt))]
    simp [dotProduct] at relation
    linear_combination -relation
  suffices zero : γ 0 = 0 from Fin.forall_fin_two.2 ⟨zero, by simpa [zero] using quotient.symm⟩

  by_contra ne
  set w := p + p / m + e
  set d := finrank k⟮t⟯ L + finrank k⟮s⟯ L
  have le : p * finrank k⟮derivation k t s⟯ L ≤ w * d := by
    rw [← finrank_adjoin_pow]
    exact finrank_le_of_aeval_mul_eq (x_le 0) (x_le 1) ne quotient

  have w_le : m * w ≤ (m + 1) * p + m * e := by linear_combination Nat.mul_div_le p m
  refine lt_irrefl _ <| calc
    m * (w * d) ≤ p * ((m + 1) * d) + m * N * e := by linear_combination d * w_le + m * e * deg_le
    _ < p * ((m + 1) * d + 1) := by linarith
    _ ≤ m * (w * d) := by grw [Nat.add_one_le_of_lt lt_deg, mul_left_comm, le]

end IsOrbifoldHyperbolic

end PlaneModel

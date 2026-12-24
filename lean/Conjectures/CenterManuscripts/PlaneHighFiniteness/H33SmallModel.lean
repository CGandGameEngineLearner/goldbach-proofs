import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H13LocalCoordinate
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H30Model

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/SmallModel.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Curve IntermediateField Module Size WithZero Set

namespace PlaneModel

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
  {m : ℕ} {t s : Ω} (ht : Transcendental k t)
  (ramified : (finrank k⟮t⟯ Ω : ℤ) < m * (2 * genus k Ω - 2 + (poles k t).support.card))
include ht ramified

theorem lt_finrank_derivation_pow [IsFunctionField k Ω] (hs : Transcendental k s)
    (simple : ∀ P : Place k Ω, -1 ≤ P.ord s)
    (coordinate : ∀ P : Place k Ω, P.ordForm (diff k t) ≠ 0 →
      P.ord s = 0 ∧ P.ordForm (diff k s) = 0) :
    (m + 1) * (finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω) < m * finrank k⟮derivation k t (s ^ m)⟯ Ω := by
  have hm : 0 < m := by grind
  have dt := ht.diff_ne_zero
  have ds := hs.diff_ne_zero

  let ψ := derivation k t (s ^ m)
  have order (P : Place k Ω) :
      P.ord ψ = (m - 1) * P.ord s + (P.ordForm (diff k s) - P.ordForm (diff k t)) := by
    have ψ_eq : ψ = (m : k) • (s ^ (m - 1) * derivation k t s) := by simp [ψ, Algebra.smul_def]
    rw [ψ_eq, P.ord_smul (by simpa using hm.ne'), ← P.ord_derivation dt ds]
    simp [P.1.ord_mul, hs.ne_zero, derivation_ne_zero dt ds, hm]

  have le : (divForm (diff k t))⁺ + (m + 1) • poles k s ≤ poles k ψ := by
    intro P
    simp only [Finsupp.add_apply, Finsupp.smul_apply, posPart_def, poles_apply]
    by_cases pole : P.ord s = -1
    ·
      have dt_order : P.ordForm (diff k t) = 0 := by grind [coordinate P]
      simp [order, pole, dt_order, P.ordForm_diff_of_ord_ne_zero]
      omega
    ·
      have regular : 0 ≤ P.ord s := by grind [simple P]
      simp [order, regular]
      grind [coordinate P]

  have count : 2 * genus k Ω - 2 + (poles k t).support.card + finrank k⟮t⟯ Ω +
      (m + 1) * finrank k⟮s⟯ Ω ≤ (finrank k⟮ψ⟯ Ω : ℤ) := by
    simpa [riemann_hurwitz ht, deg_poles_eq_finrank, add_right_comm] using Divisor.deg_mono le
  rw [finrank_adjoin_pow]
  zify
  grw [← count]
  linarith

theorem exists_isOrbifoldHyperbolic {G : MvPolynomial (Fin 2) k} {x y : Ω} {δ D : ℕ} {S : Set k}
    (model : IsPlaneModel G x y) (degree_le : G.totalDegree ≤ δ)
    (hG : G ∈ smallPolysOver (7 * δ) S (Fin 2))
    (t_mem : t ∈ smallFractions (7 * δ) (planeGenerators S x y)) (hD : (15 * δ * m) ^ 24 ≤ D) :
    ∃ s ∈ smallFractions D (planeGenerators S x y),
      ∃ N, (8 * (m * N)) ^ 3 ≤ D ∧ ∃ H ∈ smallPolysOver (D ^ 33) S (Fin 2),
        IsOrbifoldHyperbolic N m H ∧ H.aeval ![t, s ^ m] = 0 := by
  have := model.isFunctionField

  have card_le : (divForm (diff k t)).support.card ≤ (7 * δ) ^ 2 :=
    (card_support_divForm_diff_le model degree_le ht t_mem).trans (by nlinarith)
  obtain ⟨v, v_mem, dv, v_coordinate⟩ := exists_small_forall_localCoordinate model hG card_le
  obtain ⟨s, s_mem, hs, simple, -, s_coordinate⟩ :=
    exists_small_simplePoles model (by omega) dv v_mem card_le

  have slope : (m + 1) * (finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω) <
      m * finrank k⟮derivation k t (s ^ m)⟯ Ω := lt_finrank_derivation_pow ht ramified hs simple
    (by simpa using fun P hP ↦ s_coordinate P hP (v_coordinate P hP))

  have δ_pos := model.totalDegree_pos.trans_le degree_le
  have le_pow : 7 * δ ≤ (7 * δ) ^ 7 := Nat.le_self_pow (by simp) _
  replace s_mem : s ∈ smallFractions (66 * (7 * δ) ^ 7) (planeGenerators S x y) :=
    smallFractions_mono (by omega) subset_rfl s_mem

  have hm : 0 < m := by grind
  set e := m * (66 * (7 * δ) ^ 7)
  have s_le : 66 * (7 * δ) ^ 7 ≤ e := Nat.le_mul_of_pos_left _ hm
  have G_le : 7 * δ ≤ e := by omega
  have power : s ^ m ∈ smallFractions e (planeGenerators S x y) :=
    pow_mem_smallFractions s_mem m
  replace t_mem := smallFractions_mono G_le subset_rfl t_mem

  have deg_add_le : finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω ≤ e * (4 * δ) := by
    grw [model.finrank_le_of_mem_smallFractions t_mem,
      model.finrank_le_of_mem_smallFractions power, degree_le]
    lia

  have base : 8 * (m * (e * (4 * δ))) ≤ (15 * δ * m) ^ 8 :=
    calc _ = 8 * (4 * 66 * 7 ^ 7) * δ ^ 8 * m ^ 2 := by ring
      _ ≤ _ := by rw [mul_pow, mul_pow]; gcongr <;> omega
  have large : (8 * (m * (e * (4 * δ)))) ^ 3 ≤ D :=
    (Nat.pow_le_pow_left base 3).trans ((pow_mul ..).symm.trans_le hD)

  obtain ⟨H, H_mem, equation⟩ := model.exists_small_isIrreducibleEquation
    (smallPolysOver_mono G_le subset_rfl hG) t_mem power ht
  have e_le : 2 * e ≤ D := by
    grw [← large, ← Nat.le_self_pow three_ne_zero]
    nlinarith only [mul_pos hm δ_pos]

  have hyperbolic : IsOrbifoldHyperbolic (e * (4 * δ)) m H :=
    ⟨Ω, _, _, ‹_›, t, s ^ m, equation, ht.diff_ne_zero, deg_add_le, slope⟩
  exact ⟨s, smallFractions_mono (by omega) subset_rfl s_mem, _, large, H,
    smallPolysOver_mono (by gcongr) subset_rfl H_mem, hyperbolic, equation.aeval_eq_zero⟩

end PlaneModel

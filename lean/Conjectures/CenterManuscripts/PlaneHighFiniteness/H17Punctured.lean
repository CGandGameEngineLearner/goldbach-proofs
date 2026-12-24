import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H05LinearSys
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H09Fibre

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Pointed/Punctured.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open FunctionField Module

noncomputable section

namespace Curve.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] (x : Place k K)

section Normal

variable [PerfectField k]

theorem exists_isSeparating_mem_affineRing : ∃ t ∈ x.affineRing, IsSeparating k t ∧ 1 < x.1 t := by

  obtain ⟨P, hP⟩ := exists_ne x
  obtain ⟨t, regular, zero⟩ := exists_mem_affineRing_ord_eq_one hP
  have ht := isSeparating_iff_diff_ne_zero.2 (P.diff_ne_zero_of_ord_eq_one zero)
  obtain ⟨Q, pole⟩ := exists_one_lt_valuation_of_transcendental ht.transcendental
  obtain rfl : Q = x := by_contra fun ne ↦ pole.not_ge (regular Q ne)
  exact ⟨t, regular, ht, pole⟩

theorem exists_affineRing_eq_integralOver :
    ∃ t, IsSeparating k t ∧ x.affineRing = integralOver k {t} := by
  obtain ⟨t, regular, ht, pole⟩ := x.exists_isSeparating_mem_affineRing
  refine ⟨t, ht, le_antisymm (fun f hf ↦ mem_integralOver fun P finite ↦ hf P ?_)
    fun _ hf P ne ↦ P.integralOver_subset (regular P ne) hf⟩
  rintro rfl
  exact pole.not_ge finite

instance isFractionRing_affineRing : IsFractionRing x.affineRing K :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  eq ▸ inferInstance

instance finiteType_affineRing : Algebra.FiniteType k x.affineRing :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  eq ▸ inferInstance

theorem coe_localAt_affineRing {P : Place k K} (ne : P ≠ x) :
    (localAt x.affineRing P.ring : Set K) = P.ring :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  coe_localAt_eq eq.ge fun f (hf : f ∈ x.affineRing) ↦ hf P ne

end Normal

omit [IsFunctionField k K] in

theorem mem_sections_single_iff {n : ℤ} {f : K} :
    f ∈ Divisor.sections (Finsupp.single x n) ↔ f ∈ x.affineRing ∧ x.1 f ≤ WithZero.exp n := by

  refine ⟨fun hf ↦ ⟨fun P ne ↦ by simpa [ne] using hf P, by simpa using hf x⟩, fun hf P ↦ ?_⟩
  obtain rfl | ne := eq_or_ne P x
  · simpa using hf.2
  · simpa [ne] using hf.1 P ne

variable {x}

theorem eq_zero_of_mem_affineRing {f : K} (regular : f ∈ x.affineRing) (zero : x.1 f < 1) :
    f = 0 := by
  rw [← Submodule.mem_bot k, ← Divisor.sections_neg_single x, ← Finsupp.single_neg]
  exact x.mem_sections_single_iff.2 ⟨regular, x.valuation_le_exp_neg_one zero⟩

theorem eq_algebraMap_of_mem_fibre {f : K} {a : k} (regular : f ∈ x.affineRing)
    (value : x ∈ fibre k f a) : f = algebraMap k K a :=
  sub_eq_zero.1 (eq_zero_of_mem_affineRing (sub_mem regular (algebraMap_mem ..)) value)

def character (P : ({x}ᶜ : Set (Place k K)))
    (deg : P.1.deg = 1 := by exact Curve.Place.deg_eq_one _) : x.affineRing →ₐ[k] k :=
  (P.1.isAlgHomOn_value deg).toAlgHom fun _ hf ↦ hf P P.2

theorem character_injective [IsAlgClosed k] : Function.Injective (character (x := x) ·) := by

  rintro ⟨P, P_ne⟩ ⟨Q, Q_ne⟩ eq
  have at_P (f : x.affineRing) : P ∈ fibre k f.1 (Q.value f) :=
    P.mem_fibre_iff.2 ⟨f.2 P P_ne, congr($eq f)⟩
  have at_Q (f : x.affineRing) : Q ∈ fibre k f.1 (Q.value f) := Q.mem_fibre_iff.2 ⟨f.2 Q Q_ne, rfl⟩
  exact Subtype.ext <| eq_of_common_values at_P at_Q <| by
    simpa [Algebra.adjoin_eq] using x.coe_localAt_affineRing P_ne

theorem character_surjective [IsAlgClosed k] : Function.Surjective (character (x := x) ·) := by

  intro χ
  obtain ⟨P, hP⟩ := chevalley_exists_mem_fibre (k := k) x.affineRing.val χ
    fun a zero ↦ (Subtype.ext zero : a = 0) ▸ zero_mem _
  obtain ⟨s, regular, -, pole⟩ := x.exists_isSeparating_mem_affineRing
  have ne : P ≠ x := fun eq ↦ pole.not_ge (eq ▸ fibre.valuation_le_one (hP ⟨s, regular⟩))
  exact ⟨⟨P, ne⟩, AlgHom.ext fun a ↦ fibre.value_eq (hP a)⟩

end Curve.Place

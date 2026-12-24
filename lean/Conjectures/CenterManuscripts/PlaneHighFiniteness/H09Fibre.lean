import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H06RiemannRoch

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Extension/Fibre.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Module IntermediateField

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {x : K} {P : Place k K}

theorem sub_algebraMap_ne_zero_of_transcendental {t : K} (ht : Transcendental k t) (c : k) :
    t - algebraMap k K c ≠ 0 :=
  sub_ne_zero.2 fun eq ↦ ht (eq ▸ isAlgebraic_algebraMap c)

theorem Place.ord_sub_algebraMap_eq_zero_iff (P : Place k K) (hx : Transcendental k x) (a : k) :
    P.ord (x - algebraMap k K a) = 0 ↔ P.1 x ≤ 1 ∧ P ∉ fibre k x a := by

  have regular : P.1 (x - algebraMap k K a) ≤ 1 ↔ P.1 x ≤ 1 :=
    (P.1.leSubmodule 1).sub_mem_iff_left (P.algebraMap_mem_ring a)
  rw [P.1.ord_eq_zero_iff (sub_algebraMap_ne_zero_of_transcendental hx a), eq_iff_le_not_lt,
    regular, mem_fibre]

variable [IsFunctionField k K]

theorem fibre_eq (hx : Transcendental k x) (a : k) :
    fibre k x a = (div k (x - algebraMap k K a))⁺.support := by
  ext P
  simp [posPart_def, mem_fibre,
    P.valuation_lt_one_iff (sub_algebraMap_ne_zero_of_transcendental hx a)]

theorem finite_fibre (hx : Transcendental k x) (a : k) : (fibre k x a).Finite :=
  fibre_eq hx a ▸ Finset.finite_toSet _

theorem card_support_poles_le (x : K) : (poles k x).support.card ≤ finrank k⟮x⟯ K :=
  mod_cast (Divisor.card_support_le_deg (poles_nonneg x)).trans_eq (deg_poles_eq_finrank x)

theorem encard_fibre_le (hx : Transcendental k x) (a : k) :
    (fibre k x a).encard ≤ finrank k⟮x⟯ K := by
  rw [fibre_eq hx, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Divisor.card_support_le_deg (posPart_nonneg _)).trans_eq
    (deg_posPart_div_sub_algebraMap x a)

section IsAlgClosed

variable [IsAlgClosed k]

theorem Place.mem_fibre_iff (P : Place k K) {a : k} : P ∈ fibre k x a ↔ P.1 x ≤ 1 ∧ P.value x = a :=
  ⟨fun above ↦ ⟨fibre.valuation_le_one above, fibre.value_eq above⟩,
    fun ⟨regular, value_eq⟩ ↦ value_eq ▸ P.mem_fibre_value P.deg_eq_one regular⟩

theorem Place.ord_sub_value_ne_zero (P : Place k K) (hx : Transcendental k x) :
    P.ord (x - algebraMap k K (P.value x)) ≠ 0 := by
  simp [P.ord_sub_algebraMap_eq_zero_iff hx, P.mem_fibre_iff]

end IsAlgClosed

theorem Place.abs_ord_sub_algebraMap_le (P : Place k K) (x : K) (a : k) :
    |P.ord (x - algebraMap k K a)| ≤ finrank k⟮x⟯ K :=
  adjoin_simple_sub_algebraMap x a ▸ P.abs_ord_le_finrank _

section Tame

variable [PerfectField k] [IsTame k x] (P) {a : k}

theorem Place.ordForm_diff_of_tame (ne : P.ord (x - algebraMap k K a) ≠ 0) :
    P.ordForm (diff k x) = P.ord (x - algebraMap k K a) - 1 := by

  simpa using P.ordForm_diff_eq_ord_sub_one
    (IsTame.intCast_ne_zero ne (P.abs_ord_sub_algebraMap_le x a))

theorem Place.ordForm_diff_of_ord_ne_zero (hx : P.ord x ≠ 0) :
    P.ordForm (diff k x) = P.ord x - 1 := by
  simpa using P.ordForm_diff_of_tame (a := 0) (by simpa using hx)

omit [PerfectField k] in

theorem Place.ordForm_diff_eq_ord_sub_value [IsAlgClosed k] (hx : Transcendental k x) :
    P.ordForm (diff k x) = P.ord (x - algebraMap k K (P.value x)) - 1 :=
  P.ordForm_diff_of_tame (P.ord_sub_value_ne_zero hx)

end Tame

section RiemannHurwitz

variable [IsAlgClosed k] [IsTame k x] (hx : Transcendental k x)
include hx

theorem riemann_hurwitz : (divForm (diff k x))⁺.deg =
    2 * genus k K - 2 + finrank k⟮x⟯ K + (poles k x).support.card := by

  have poles_eq : (divForm (diff k x))⁻ = poles k x + .ofSet (poles k x).support := by
    classical
    ext P
    obtain pole | regular := lt_or_ge (P.ord x) 0
    · have order : P.ordForm (diff k x) = P.ord x - 1 := P.ordForm_diff_of_ord_ne_zero pole.ne
      simp [negPart_def, poles_apply, order, pole]
      omega
    · have order : 0 ≤ P.ordForm (diff k x) :=
        P.ordForm_diff_nonneg (P.valuation_le_one_iff.2 regular)
      simp [negPart_def, poles_apply, order, regular]
  rw [eq_add_of_sub_eq (posPart_sub_negPart (divForm (diff k x))), poles_eq]
  simp [deg_divForm hx.diff_ne_zero, Divisor.deg_ofSet, deg_poles_eq_finrank, add_assoc]

theorem deg_posPart_divForm_diff_le :
    (divForm (diff k x))⁺.deg ≤ 2 * genus k K + 2 * finrank k⟮x⟯ K := by
  grw [riemann_hurwitz hx, card_support_poles_le]
  linarith

end RiemannHurwitz

end Curve

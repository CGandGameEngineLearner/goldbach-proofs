import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H01Operator

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Differential/Cartier.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Cartier

namespace Curve

variable {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} {x f : F}
  [PerfectField k] [IsFunctionField k F] [Fact p.Prime]

section

variable (hx : diff k x ≠ 0)
include hx

section

variable [CharP F p]

theorem mem_pthField_of_diff_ne_zero (f : F) : f ∈ pthField p fun _ : Unit ↦ x :=
  mem_pthField_of_isSeparable
    (Set.range_const (ι := Unit) ▸ (isSeparating_iff_diff_ne_zero.2 hx).separable) f

omit [PerfectField k] [IsFunctionField k F] in
variable (p) in

theorem isPIndependent_of_diff_ne_zero : IsPIndependent p fun _ : Unit ↦ x :=
  Derivation.linearIndependent_monomial (D := fun _ ↦ derivation k x) p (frobenius F p).range
    (by simp [frobenius_def]) fun _ _ ↦ derivation_self hx

omit [PerfectField k] [IsFunctionField k F] in
variable (p) in

theorem cartierOperator_pow_char_sub_one : (cartierOperator p fun _ : Unit ↦ x) (x ^ (p - 1)) = 1 := by
  simpa using (isPIndependent_of_diff_ne_zero p hx).cartierOperator_pow_mul_prod_pow_sub_one 1

theorem katz_formula {D : Derivation k F F} {u c φ g : F} {n : ℕ} (hu : diff k u ≠ 0)
    (hc : D^[p] u = c * D u) (hg : g = φ * D x ^ (n * p + 1)) :
    ((cartierOperator p fun _ : Unit ↦ x) φ * D x ^ (n + 1)) ^ p = c * g - D^[p - 1] g := by

  have power : D^[p] x = c * D x := by
    obtain ⟨E, eq⟩ := D.exists_coe_eq_iterate (p := p)
    rw [← eq, apply_eq_derivation_mul_apply hu E, eq, hc, apply_eq_derivation_mul_apply hu D x,
      mul_left_comm]

  let ψ := (D x ^ n) ^ p * φ
  obtain ⟨a, expansion⟩ := mem_pthField_iff.1 (mem_pthField_of_diff_ne_zero (p := p) hx ψ)
  let t := ∑ i with (i ()).1 + 1 = p, a i ^ p
  have top : (cartierOperator p fun _ : Unit ↦ x) ψ ^ p = t := by
    simp [t, expansion, cartierOperator_pow_mul,
      (isPIndependent_of_diff_ne_zero p hx).cartierOperator_monomial, sum_pow_char,
      Finset.sum_filter, NeZero.ne p, Unique.forall_iff, -Finset.univ_unique]
  have hochschild : D^[p - 1] (ψ * D x) = ψ * D^[p] x - D x ^ p * t := by
    simpa [Finset.compl_singleton] using D.iterate_mul_of_eq_sum (j := ()) (by simp) expansion
  rw [show g = ψ * D x by rw [hg]; ring, hochschild, power, ← top, cartierOperator_pow_mul]
  ring

theorem cartierOperator_pow (φ : F) : (cartierOperator p fun _ : Unit ↦ x) φ ^ p = -(derivation k x)^[p - 1] φ := by
  simpa [derivation_self hx] using katz_formula hx (D := derivation k x) (n := 0) (c := 0) hx
    (by simp [derivation_self hx, Derivation.iterate_char_eq_zero]) rfl

end

theorem derivation_ne_pow_char_sub_one [CharP k p] (z : F) :
    derivation k x z ≠ x ^ (p - 1) := fun eq ↦ by
  have : CharP F p := charP_of_injective_algebraMap' k p
  simpa [eq, cartierOperator_pow_char_sub_one p hx] using
    (isPIndependent_of_diff_ne_zero p hx).cartierOperator_derivation_eq_zero (j := ())
      (fun _ ↦ derivation_self hx) (mem_pthField_of_diff_ne_zero hx) z

end

variable (p) in

theorem exists_pow_eq_of_diff_eq_zero [CharP F p] (zero : diff k f = 0) : ∃ c, c ^ p = f := by

  obtain ⟨x, separating⟩ := IsFunctionField.exists_isSeparating (k := k) (K := F)
  have hx := separating.diff_ne_zero


  -- Use the operator at the chosen separating element.
  have linear (φ) : (cartierOperator p fun _ : Unit ↦ x) (f * φ) ^ p = f * (cartierOperator p fun _ : Unit ↦ x) φ ^ p := by
    rw [cartierOperator_pow hx, cartierOperator_pow hx,
      Derivation.iterate_mul_of_eq_zero _ _ ((derivation_eq_zero_iff hx).2 zero), mul_neg]
  exact ⟨(cartierOperator p fun _ : Unit ↦ x) (f * x ^ (p - 1)), by simp [linear, cartierOperator_pow_char_sub_one p hx]⟩

end Curve

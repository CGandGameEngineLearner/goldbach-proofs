import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H19Tate

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Residue/Coefficient.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open WithZero
open scoped LaurentSeries

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] [PerfectField k]

namespace Place

variable {P : Place k K}

theorem res_smul_of_simple_pole (hP : P.deg = 1) {f : K} (hf : P.1 f ≤ 1) {ω : Ω[K⁄k]}
    (hω : -1 ≤ P.ordForm ω) : P.res (f • ω) = P.value f * P.res ω := by
  obtain rfl | ω_ne := eq_or_ne ω 0
  · simp

  have vanishes : P.1 (f - algebraMap k K (P.value f)) ≤ exp (-1) :=
    P.valuation_le_exp_neg_one (P.mem_fibre_value hP hf)
  simpa [sub_smul, sub_eq_zero] using
    (P.forall_res_smul_eq_zero_iff_le_ordForm ω_ne).2 hω _ vanishes

open LaurentSeries in

theorem res_eq_coeff {u : K} {j : K →ₐ[k] k⸨X⸩} (hj : P.IsExpansionAlong u j) (ω : Ω[K⁄k]) :
    P.res ω = (expandForm j ω).coeff (-1) := by

  let ρ : Module.Dual k Ω[K⁄k] := formCoeff j 0
  have value (f g) : ρ (f • diff k g) = (j f * derivative k (j g)).coeff (-1) := by
    simp [ρ, formCoeff, -derivative_apply]

  have hu : P.ord u = 1 := hj.ord_eq
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero (P.diff_ne_zero_of_ord_eq_one hu) ω
  let V : Submodule k K := (P.res.eqLocus ρ).comap (.smulRight .id (diff k u))
  change f ∈ V

  have regular (φ) (hφ : φ ∈ P.ring) : φ ∈ V := by
    have series : (0 : ℤ) ≤ (j φ * derivative k (j u)).orderTop :=
      le_orderTop_mul (hj.mem_ring_iff.1 hφ) hj.startsWith.derivative.le
    simpa [V, res_smul_diff_eq_zero_of_le_one hφ (P.mem_ring_of_ord_eq_one hu), value] using
      (le_orderTop_iff.1 series (-1) (by simp)).symm
  have pole : ∀ n > 0, u⁻¹ ^ n ∈ V
    | 1, _ => by

      have trace_one : Algebra.trace k P.ResidueField 1 = 1 := by
        rw [← map_one (algebraMap k _), Algebra.trace_algebraMap, ← deg, hj.deg_eq_one, one_smul]
      simpa [V, value, trace_one, coeff_neg_one_inv_mul_derivative_eq_order, hj.order_map, hu,
        -derivative_apply] using res_div_smul_diff hu 1
    | n + 2, _ => by

      have higher : P.res (u⁻¹ ^ n • diff k u⁻¹) = ρ (u⁻¹ ^ n • diff k u⁻¹) := by
        rw [res_pow_smul_diff, value, map_pow, coeff_neg_one_pow_mul_derivative_eq_zero]
      simpa [V, Derivation.leibniz_inv, smul_smul, ← pow_add, -inv_pow] using higher

  obtain ⟨e, mem, close⟩ := hj.exists_zero_le_orderTop_sub pole (j f)
  have rest : f - e ∈ P.ring := hj.mem_ring_iff.2 (by simpa using close)
  simpa using add_mem mem (regular _ rest)

theorem res_inv_smul_diff [IsAlgClosed k] (f : K) : P.res (f⁻¹ • diff k f) = P.ord f := by
  obtain ⟨j, -, hj⟩ := P.exists_isExpansionAlong P.deg_eq_one P.ord_uniformizer
  simp [res_eq_coeff hj, LaurentSeries.coeff_neg_one_inv_mul_derivative_eq_order, hj.order_map,
    -LaurentSeries.derivative_apply]

theorem neg_one_le_ordForm_inv_smul_diff (f : K) : -1 ≤ P.ordForm (f⁻¹ • diff k f) := by
  rcases eq_or_ne (diff k f) 0 with hdf | hdf
  · simp [hdf]
  rw [P.ordForm_smul (inv_ne_zero (ne_zero_of_diff_ne_zero hdf)) hdf]
  linarith [P.ord_sub_one_le_ordForm_diff hdf, P.1.ord_inv f]

theorem res_smul_inv_smul_diff [IsAlgClosed k] {g : K} (hg : P.1 g ≤ 1) (f : K) :
    P.res (g • f⁻¹ • diff k f) = P.value g * P.ord f := by
  rw [res_smul_of_simple_pole P.deg_eq_one hg (neg_one_le_ordForm_inv_smul_diff f),
    res_inv_smul_diff]

theorem finite_support_res (ω : Ω[K⁄k]) :
    (Function.support fun P : Place k K ↦ P.res ω).Finite := by
  refine (finite_support_ordForm ω).subset fun P res_ne_zero ordForm_eq_zero ↦ ?_
  exact res_ne_zero (res_eq_zero_of_ordForm_nonneg ordForm_eq_zero.ge)

end Place

open Classical in

theorem finsum_res_inv_smul_diff [IsAlgClosed k] (S : Set (Place k K)) (f : K) :
    ∑ᶠ P ∈ S, P.res (f⁻¹ • diff k f) = Divisor.deg ((div k f).filter (· ∈ S)) := by
  simpa [Place.res_inv_smul_diff, Divisor.deg_filter] using
    ((Int.castAddHom k).map_finsum_mem' ((finite_support_ord k f).inter_of_right S)).symm

end Curve

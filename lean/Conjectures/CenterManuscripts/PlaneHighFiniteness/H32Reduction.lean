import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H26Noether
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H30Model

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/Reduction.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Curve NumberField IntermediateField Module

noncomputable section

namespace PlaneModel

theorem exists_aeval_derivation_eq_zero_iff_dvd {R : Type} [CommRing R]
    (H P : MvPolynomial (Fin 2) R) : ∃ Q : MvPolynomial (Fin 2) R,
      ∀ {κ L : Type} [Field κ] [PerfectField κ] [Field L] [Algebra κ L] [IsFunctionField κ L]
        (φ : R →+* κ) {t s : L}, IsIrreducibleEquation (H.map φ) t s → diff κ t ≠ 0 →
          ((P.map φ).aeval ![t, derivation κ t s] = 0 ↔ H.map φ ∣ Q.map φ) := by

  let x : Fin 3 → MvPolynomial (Fin 2) R := ![H.pderiv 1, .X 0 * H.pderiv 1, -H.pderiv 0]
  use (P.homogenize 0 Fin.succ P.totalDegree).aeval x
  intro κ L _ _ _ _ _ φ t s equation dt
  algebraize [φ, (algebraMap κ L).comp φ]
  have value (A : MvPolynomial (Fin 2) R) (z : Fin 2 → L) : (A.map φ).aeval z = A.aeval z :=
    A.aeval_map_algebraMap κ z
  have simple : (H.pderiv 1).aeval ![t, s] ≠ 0 := by
    simpa [MvPolynomial.pderiv_map, value] using equation.aeval_pderiv_ne_zero dt
  have point : ∀ l, (x l.succ).aeval ![t, s] = ![t, derivation κ t s] l * (x 0).aeval ![t, s] := by
    simp [x, equation.derivation_eq_neg_pderiv_div_pderiv dt, MvPolynomial.pderiv_map, value,
      neg_div, div_mul_cancel₀ _ simple]
  have numerator : ((P.homogenize 0 Fin.succ P.totalDegree).aeval x).aeval ![t, s] =
      (x 0).aeval ![t, s] ^ P.totalDegree * P.aeval ![t, derivation κ t s] :=
    (MvPolynomial.comp_aeval_apply ..).trans (MvPolynomial.aeval_homogenize le_rfl point)
  rw [← equation.aeval_eq_zero_iff_dvd, value, value, numerator, mul_eq_zero_iff_left]
  exact pow_ne_zero _ simple

theorem lt_finrank_iff {κ L : Type} [Field κ] [Field L] [Algebra κ L]
    [IsFunctionField κ L] {H P : MvPolynomial (Fin 2) κ} {t s ψ : L} {m : ℕ}
    (hH : IsIrreducibleEquation H t s) (hP : IsIrreducibleEquation P t ψ) :
    (m + 1) * (finrank κ⟮t⟯ L + finrank κ⟮s⟯ L) < m * finrank κ⟮ψ⟯ L ↔
      (m + 1) * (1 + H.degreeOf 0 / H.degreeOf 1 : ℚ) < m * (P.degreeOf 0 / P.degreeOf 1) := by

  have ratio {Q : MvPolynomial (Fin 2) κ} {u} (h : IsIrreducibleEquation Q t u) :
      (finrank κ⟮u⟯ L : ℚ) = Q.degreeOf 0 / Q.degreeOf 1 * finrank κ⟮t⟯ L := by
    simp [← h.degreeOf_mul_finrank, ← h.degreeOf_zero_mul_finrank, h.degreeOf_ne_zero, ← mul_assoc]
  have := finiteDimensional_adjoin hH.transcendental
  have pos : (0 : ℚ) < finrank κ⟮t⟯ L := mod_cast finrank_pos
  qify
  rw [ratio hH, ratio hP, ← one_add_mul, ← mul_assoc, ← mul_assoc, mul_lt_mul_iff_left₀ pos]

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {N m : ℕ}

theorem IsOrbifoldHyperbolic.good_reduction_of_large_prime [Algebra.IsAlgebraic ℚ k] {F : Type}
    [Field F]
    [Algebra F k] {G : MvPolynomial (Fin 2) (𝓞 F)}
    (h : IsOrbifoldHyperbolic N m (G.map (algebraMap _ k))) :
    ∀ᶠ p in Filter.atTop, ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] (φ : 𝓞 F →+* κ),
      IsOrbifoldHyperbolic N m (G.map φ) := by

  let R := 𝓞 k
  have : Algebra.IsAlgebraic ℤ k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 ‹_›
  have : IsFractionRing R k := integralClosure.isFractionRing_of_algebraic (by simp)
  rw [IsScalarTower.algebraMap_eq _ R, ← MvPolynomial.map_map] at h
  set H := G.map (algebraMap _ R)

  obtain ⟨L, _, _, _, t, s, hH, dt, deg_le, lt_deg⟩ := h
  obtain ⟨P₀, hP₀⟩ := exists_isIrreducibleEquation hH.transcendental (derivation k t s)
  obtain ⟨c, hc, P, P_eq⟩ := P₀.exists_map_eq_smul (nonZeroDivisors R)
  have hP : IsIrreducibleEquation (P.map (algebraMap R k)) t (derivation k t s) := by
    rw [P_eq, ← algebraMap_smul k, MvPolynomial.smul_eq_C_mul]
    exact hP₀.C_mul (by simpa using hc)

  obtain ⟨Q, vanishes_iff⟩ := exists_aeval_derivation_eq_zero_iff_dvd H P
  simp only [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span] at vanishes_iff
  filter_upwards [Q.eventually_map_mem k ((vanishes_iff _ hH dt).1 hP.aeval_eq_zero),
    H.eventually_irreducible_map k hH.irreducible, P.eventually_irreducible_map k hP.irreducible,
    Filter.eventually_gt_atTop N.factorial] with p reduce_dvd reduce_H reduce_P large κ _ _ _ φ₀

  obtain ⟨φ, rfl⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral (B := R) φ₀ (by simp)
  rw [← MvPolynomial.map_map]
  obtain ⟨same_H, H_irreducible⟩ := reduce_H κ φ
  obtain ⟨same_P, P_irreducible⟩ := reduce_P κ φ

  obtain ⟨L', _, _, t', s', model⟩ :=
    exists_isPlaneModel_of_irreducible H_irreducible (same_H 1 ▸ hH.degreeOf_ne_zero)
  have := model.isFunctionField
  have deg_le' : finrank κ⟮t'⟯ L' + finrank κ⟮s'⟯ L' ≤ N := by
    grw [model.finrank_eq_degreeOf, model.finrank_snd_eq_degreeOf, same_H, same_H,
      hH.degreeOf_add_le_finrank_add, deg_le]

  have : IsTame κ t' := .of_not_dvd κ <| Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos _) <|
    (Nat.factorial_le (le_of_add_le_left deg_le')).trans_lt large
  have dt' : diff κ t' ≠ 0 := model.transcendental.diff_ne_zero
  have hP' : IsIrreducibleEquation (P.map φ) t' (derivation κ t' s') :=
    ⟨P_irreducible, model.transcendental, (vanishes_iff φ model.1 dt').2 (reduce_dvd κ φ)⟩
  refine ⟨L', _, _, ‹_›, t', s', model.1, dt', deg_le', ?_⟩
  rwa [lt_finrank_iff model.1 hP', same_H, same_H, same_P, same_P, ← lt_finrank_iff hH hP]

end PlaneModel

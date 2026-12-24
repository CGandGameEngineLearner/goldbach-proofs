import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.J01Lehmer
import Conjectures.CenterManuscripts.GoelMatrixDecision.J05SmallSum

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Recurrence/ClassForm.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField Module Polynomial Size
open GrowthScale (fixedTower)

namespace Recurrence

variable {H L r s t : ℕ} {E : LinearRecurrence ℤ} {u : ℕ → ℤ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {τ : GrowthScale}

theorem factorial_two_mul_pow_four_le (k : ℕ) : (2 * k ^ 4).factorial ≤ fixedTower 0 (k + 4) := by

  have lt : k < 2 ^ k := k.lt_two_pow_self
  have le_dim : 2 * k ^ 4 ≤ 2 ^ 2 ^ (k + 3) :=
    calc 2 * k ^ 4 ≤ 2 * (2 ^ k) ^ 4 := by gcongr
      _ = 2 ^ (4 * k + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by grind)
  exact (fixedTower 0).factorial_le le_dim

theorem charPoly_eq (E : LinearRecurrence ℤ) :
    E.charPoly = X ^ E.order - ∑ i, C (E.coeffs i) * X ^ (i : ℕ) := by
  simp only [LinearRecurrence.charPoly, ← C_mul_X_pow_eq_monomial, map_one, one_mul]

theorem natDegree_charPoly (E : LinearRecurrence ℤ) : E.charPoly.natDegree = E.order :=
  natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order

noncomputable abbrev charRoots (E : LinearRecurrence ℤ) : Multiset ℂ := E.charPoly.aroots ℂ

section Root

variable {α α' : ℂ} (hα : α ∈ charRoots E)
include hα

theorem isIntegral_of_mem_charRoots : IsIntegral ℤ α :=
  ⟨E.charPoly, E.charPoly_monic, (mem_aroots.1 hα).2⟩

theorem mem_smallPolyRoots_of_mem_charRoots (hk : E.order ≤ τ.dim t) {S : Set ℂ}
    (ha : ∀ i : Fin E.order, (E.coeffs i : ℂ) ∈ smallPolyValues (τ t) S) :
    α ∈ smallPolyRoots (τ (t + 5)) S := by
  refine ⟨X ^ E.order - ∑ i : Fin E.order, C (E.coeffs i : ℂ) * X ^ (i : ℕ), by (focus open Size in ((with_reducible apply sub_mem_smallPolyValues); (with_reducible apply pow_mem_smallPolyValues); (refine mem_smallPolyValues_of_mem ?_; solve | assumption | simp [*]); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible apply sum_mem_smallPolyValues); (apply GrowthScale.le_two_pow_of_le); (simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply polynomial_C_mem_smallPolyValues); ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible apply pow_mem_smallPolyValues); (refine mem_smallPolyValues_of_mem ?_; solve | assumption | simp [*]))); rename_i i h; exact GrowthScale.le_size_of_le_dim (i.isLt.le.trans hk) (by omega),
    (monic_X_pow_sub (degree_sum_fin_lt _)).ne_zero, ?_⟩
  simpa [charPoly_eq, eval_finsetSum] using (mem_aroots.1 hα).2

open IntermediateField in

theorem div_pow_eq_one (hα' : α' ∈ charRoots E) (finite : IsOfFinOrder (α / α'))
    (dvd : (2 * E.order ^ 4).factorial ∣ L) : (α / α') ^ L = 1 := by

  refine orderOf_dvd_iff_pow_eq_one.1 ((Nat.dvd_factorial finite.orderOf_pos ?_).trans dvd)
  have integral {z} (hz : z ∈ charRoots E) : IsIntegral ℚ z :=
    (isIntegral_of_mem_charRoots hz).tower_top
  have finrank_le {z} (hz : z ∈ charRoots E) : finrank ℚ ℚ⟮z⟯ ≤ E.order := by
    rw [adjoin.finrank (integral hz), ← natDegree_charPoly E,
      ← E.charPoly_monic.natDegree_map (algebraMap ℤ ℚ)]
    exact natDegree_le_natDegree (minpoly.min ℚ z (E.charPoly_monic.map _)
      ((aeval_map_algebraMap ..).trans (mem_aroots.1 hz).2))
  have := adjoin.finiteDimensional (integral hα)
  have := adjoin.finiteDimensional (integral hα')
  let K := ℚ⟮α⟯ ⊔ ℚ⟮α'⟯
  let ζ : K := ⟨α / α', div_mem (adjoin_simple_le_iff.1 le_sup_left)
      (adjoin_simple_le_iff.1 le_sup_right)⟩
  calc orderOf (α / α') = orderOf ζ := orderOf_submonoid (H := K.toSubmonoid) ζ
    _ ≤ 2 * (E.order * E.order) ^ 2 := by
        grw [orderOf_le_two_mul_finrank_sq, finrank_sup_le, finrank_le hα, finrank_le hα']
    _ = 2 * E.order ^ 4 := by ring

end Root

theorem zero_notMem_charRoots (coeff_ne : E.charPoly.coeff 0 ≠ 0) : 0 ∉ charRoots E :=
  fun mem => coeff_ne (by simpa [← coeff_zero_eq_aeval_zero'] using (mem_aroots.1 mem).2)

section Class

variable (hu : E.IsSolution u) (coeff_ne : E.charPoly.coeff 0 ≠ 0)
include hu coeff_ne

variable (L r) in

theorem exists_eq_expPolySum_charRoots : ∃ (s : ℕ) (α : Fin s → ℂ) (P : Fin s → ℂ[X]),
    (∀ i, (P i).natDegree < (charRoots E).count (α i)) ∧
      ∀ m, u (L * m + r) = expPolySum (α ^ L) P m := by

  have solves : aeval leftShift (E.charPoly.map (algebraMap ℤ ℂ)) (fun n => u n) = 0 := by
    ext n
    simp [charPoly_eq, Polynomial.map_sum, leftShift_pow_apply, hu n]
  obtain ⟨s, α, P, degree_lt, eq_sum⟩ :=
    exists_eq_expPolySum (E.charPoly_monic.map _) (zero_notMem_charRoots coeff_ne) solves
  let P' (i) := α i ^ r • (P i).comp (C (L : ℂ) * X + C (r : ℂ))
  have degree_le (i) : (P' i).natDegree ≤ (P i).natDegree := by
    grw [natDegree_smul_le, natDegree_comp, natDegree_linear_le, mul_one]
  refine ⟨s, α, P', fun i => (degree_le i).trans_lt (degree_lt i), fun m => ?_⟩
  refine (congrFun eq_sum _).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [P']
  ring

variable (L r) in

theorem exists_isClassForm :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u L r β Q := by

  obtain ⟨_, α, P, degree_lt, eq_sum⟩ := exists_eq_expPolySum_charRoots L r hu coeff_ne
  let D : ℂ →₀ ℂ[X] := ∑ i, .single ((α ^ L) i) (P i)
  obtain ⟨s, β, support_eq⟩ := Finset.exists_eq_map_univ D.support
  have mem (j) : β j ∈ D.support := by simp [support_eq]
  have ne_zero (i) : α i ≠ 0 :=
    ne_of_mem_of_not_mem (Multiset.count_pos.1 (degree_lt i).pos) (zero_notMem_charRoots coeff_ne)

  have zero_notMem : 0 ∉ D.support := by simp [D, ne_zero]

  have collected (m) : u (L * m + r) = expPolySum β (D <| β ·) m :=
    calc _ = D.sum fun b R => R.eval (m : ℂ) * b ^ m := by
          simp [D, eq_sum, expPolySum, ← Finsupp.sum_finsetSum_index, add_mul]
      _ = _ := by rw [Finsupp.sum, support_eq, Finset.sum_map, expPolySum]
  exact ⟨s, β, _, β.injective, fun j => ne_of_mem_of_not_mem (mem j) zero_notMem,
    fun j => Finsupp.mem_support_iff.1 (mem j), collected⟩

variable (form : IsClassForm u L r β Q)
include form

theorem exists_charRoot_pow_eq_natDegree_lt_count (j : Fin s) : ∃ α ∈ charRoots E,
    α ^ L = β j ∧ (Q j).natDegree < (charRoots E).count α := by

  obtain ⟨injective, hβ, hQ, form_eq⟩ := form
  obtain ⟨_, α, P, degree_lt, eq_sum⟩ := exists_eq_expPolySum_charRoots L r hu coeff_ne
  have collected : Q j = ∑ i with α i ^ L = β j, P i :=
    eq_sum_filter injective hβ (fun m => (form_eq m).symm.trans (eq_sum m)) j
  obtain ⟨i, mem, le : (Q j).degree ≤ (P i).degree⟩ :=
    (Finset.le_sup_iff (degree_ne_bot.2 (hQ j)).bot_lt).1
      ((congrArg degree collected).trans_le (degree_sum_le ..))
  exact ⟨α i, Multiset.count_pos.1 (degree_lt i).pos, (Finset.mem_filter.1 mem).2,
    (natDegree_le_natDegree le).trans_lt (degree_lt i)⟩

theorem sum_natDegree_add_one_le : ∑ i, ((Q i).natDegree + 1) ≤ E.order := by
  choose α mem pow_eq degree_lt using exists_charRoot_pow_eq_natDegree_lt_count hu coeff_ne form
  calc _ ≤ ∑ b ∈ (charRoots E).toFinset, (charRoots E).count b :=
        Finset.sum_le_sum_of_injOn α (fun i _ j _ eq => form.1 (by rw [← pow_eq, eq, pow_eq]))
          (by simp [Finset.image_subset_iff, mem]) (fun i _ => degree_lt i) (by simp)
    _ = E.order := by
        rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_aroots_eq_natDegree,
          natDegree_charPoly]

theorem dominantDegree_eq_zero_of_separable
    (separable : (E.charPoly.map (Int.castRingHom ℚ)).Separable) : dominantDegree β Q = 0 := by
  choose α _ _ degree_lt using exists_charRoot_pow_eq_natDegree_lt_count hu coeff_ne form
  have complex : (E.charPoly.map (algebraMap ℤ ℂ)).Separable := by
    simpa only [Polynomial.map_map, RingHom.ext_int _ (algebraMap ℤ ℂ)] using
      separable.map (f := algebraMap ℚ ℂ)
  simp [dominantDegree, Nat.lt_one_iff.1 ((degree_lt _).trans_le (count_roots_le_one complex _))]

theorem isNondegenerate_of_factorial_dvd (pos : 0 < L) (dvd : (2 * E.order ^ 4).factorial ∣ L) :
    IsNondegenerate β := by

  choose α mem pow_eq _ using exists_charRoot_pow_eq_natDegree_lt_count hu coeff_ne form
  refine fun i j finite => form.1 (eq_of_div_eq_one ?_)
  rw [← pow_eq, ← pow_eq, ← div_pow] at finite ⊢
  exact div_pow_eq_one (mem i) (mem j) (finite.of_pow pos.ne') dvd

end Class

structure IsBoundedSolution (E : LinearRecurrence ℤ) (H : ℕ) (u : ℕ → ℤ) : Prop where
  isSolution : E.IsSolution u

  coeff_ne_zero : E.charPoly.coeff 0 ≠ 0
  coeffs_le : ∀ i, |E.coeffs i| ≤ H
  initial_le : ∀ i < E.order, |u i| ≤ H

variable (hu : IsBoundedSolution E H u)
include hu

theorem natAbs_apply_le {n N : ℕ} (lt : n < N) : (u n).natAbs ≤ (H + 1) ^ N := by
  obtain ⟨k, a⟩ := E
  obtain ⟨recurrence, -, coeff_le, init_le⟩ := hu
  induction n using Nat.strong_induction_on generalizing N with | _ n ih
  obtain early | late := lt_or_ge n k
  · exact (Nat.le_self_pow lt.ne_bot _).trans' (by grind [init_le n early])

  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' late
  have le (i : Fin k) : (a i * u (n + i)).natAbs ≤ (H + 1) ^ (n + 1) * ((H + 1) ^ i.1 * H) := by
    grw [Int.natAbs_mul, show (a i).natAbs ≤ H by grind [coeff_le i], ih _ (by simp) (lt_add_one _)]
    exact le_of_eq (by ring)
  calc (u (n + k)).natAbs ≤ (H + 1) ^ (n + 1) * ((∑ i ∈ .range k, (H + 1) ^ i) * H + 1) := by
        grw [recurrence n, Int.natAbs_sum_le, le, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_range, Nat.le_succ (_ * H)]
    _ ≤ (H + 1) ^ N := by
        rw [geom_sum_mul_add, ← pow_add]
        exact Nat.pow_le_pow_right H.succ_pos (by omega)

theorem isSmallPowerSum_of_isClassForm (hk : E.order ≤ τ.dim t) (hL : L ≤ τ t) (hr : r < L)
    (form : IsClassForm u L r β Q) (nondegenerate : IsNondegenerate β) {S : Set ℂ}
    (hS : ∀ z : ℤ, z.natAbs ≤ (H + 1) ^ (E.order * L) → (z : ℂ) ∈ smallPolyValues (τ t) S) :
    IsSmallPowerSum τ (t + 35) β Q S := by
  choose α mem pow_eq _ using
    exists_charRoot_pow_eq_natDegree_lt_count hu.isSolution hu.coeff_ne_zero form
  have order_le : ∑ i, ((Q i).natDegree + 1) ≤ E.order :=
    sum_natDegree_add_one_le hu.isSolution hu.coeff_ne_zero form
  have ⟨injective, hβ, hQ, form_eq⟩ := form

  have values (n) (hn : n < E.order) : expPolySum β Q n ∈ smallPolyValues (τ t) S :=
    form_eq n ▸ hS _ (natAbs_apply_le hu (by nlinarith))
  have coeff_le (i) : (E.coeffs i).natAbs ≤ (H + 1) ^ (E.order * L) :=
    (Nat.le_self_pow (mul_pos i.pos hr.pos).ne' _).trans' (by grind [hu.coeffs_le i])

  have root_mem (i) : β i ∈ smallPolyRoots (τ (t + 15)) S := pow_eq i ▸ pow_mem_smallPolyRoots
    (mem_smallPolyRoots_of_mem_charRoots (mem i) hk fun j => hS _ (coeff_le j)) (by (focus open Size in (((with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
  exact {
    root_ne_zero := hβ, coeff_ne_zero := hQ
    conj_eq m := by rw [← form_eq, map_intCast]
    eq_of_isOfFinOrder_div := nondegenerate
    order_le := order_le.trans (by (focus open Size in (((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
    root_mem := by (focus open Size in ((with_reducible intro _); ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
    coeff_mem := coeff_mem_smallPolyRoots injective hβ (order_le.trans (by (focus open Size in (((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))) root_mem
      fun n hn => mem_smallPolyValues_of_le (values n (hn.trans_le order_le)) le_self_add }

theorem isSmallPowerSum_fixedTower (order_le : E.order ≤ H) (hL : L ≤ fixedTower 0 H) (hr : r < L)
    (form : IsClassForm u L r β Q) (nondegenerate : IsNondegenerate β) :
    IsSmallPowerSum (fixedTower 0) (H + 45) β Q := by
  generalize fixedTower 0 = τ at *
  have hH : H ≤ τ.dim H := τ.le_dim_of_le_add_two le_self_add
  have hk : E.order ≤ τ.dim H := order_le.trans hH

  have terms_le : (H + 1) ^ (E.order * L) ≤ 2 ^ τ (H + 10) := by (focus open Size in ((with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); (apply GrowthScale.le_two_pow_of_le); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible show OfNat.ofNat _ ≤ _); apply GrowthScale.le_two_pow_of_le); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (with_reducible apply GrowthScale.mul_le); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  exact isSmallPowerSum_of_isClassForm (t := H + 10) hu (by (focus open Size in (((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) (by (focus open Size in (((with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) hr form nondegenerate
    fun z le => intCast_mem_smallPolyValues (le.trans terms_le)

end Recurrence

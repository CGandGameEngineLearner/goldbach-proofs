import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Algebra
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Positivity

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Translate.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Positive coefficient representatives by triangular translation. -/
noncomputable section
namespace OGP.Geo
open Polynomial Filter Finset

theorem top_coeff {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (P : R[X]) (k : ℕ) (e : k ≤ P.natDegree) :
    (hasseDeriv k P).leadingCoeff = (P.natDegree.choose k:R)*P.leadingCoeff := by
  rw [leadingCoeff,natDegree_hasseDeriv,hasseDeriv_coeff,Nat.sub_add_cancel e]
  rfl

theorem eventual_eval (P : ℤ[X]) (b : 0 < P.leadingCoeff) :
    ∀ᶠ n : ℤ in atTop, 0 ≤ P.eval n := by
  rcases Nat.eq_zero_or_pos P.natDegree with u|u
  · have e : P = C P.leadingCoeff := by
      conv_rhs => rw [leadingCoeff,u]
      exact eq_C_of_natDegree_eq_zero u
    exact Eventually.of_forall fun n => by rw [e,eval_C]; exact b.le
  let f := Int.castRingHom ℚ
  have a : Function.Injective f := Int.cast_injective
  have e : 0 < (P.map f).degree := by
    rw [← natDegree_pos_iff_degree_pos,natDegree_map_eq_of_injective a]
    exact u
  have l : 0 ≤ (P.map f).leadingCoeff := by
    rw [leadingCoeff_map_of_injective a]
    change (0:ℚ) ≤ (P.leadingCoeff:ℚ)
    exact_mod_cast b.le
  have g : Tendsto f atTop atTop := tendsto_intCast_atTop_atTop
  filter_upwards [((tendsto_atTop_of_leadingCoeff_nonneg e l).comp g).eventually_ge_atTop 0]
    with n h
  change 0 ≤ (P.map f).eval (f n) at h
  rw [eval_map_apply] at h
  change (0:ℚ) ≤ ((P.eval n:ℤ):ℚ) at h
  exact_mod_cast h

theorem eventual_translate (P : ℤ[X]) (b : 0 ≤ P.leadingCoeff) :
    ∀ᶠ n : ℤ in atTop, ∀ i, 0 ≤ (taylor n P).coeff i := by
  rcases eq_or_lt_of_le b with h|h
  · have := leadingCoeff_eq_zero.mp h.symm
    subst P
    simp
  have e : ∀ᶠ n : ℤ in atTop, ∀ i ∈ range (P.natDegree+1),
      0 ≤ (taylor n P).coeff i := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have d := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [taylor_coeff]
    apply eventual_eval
    rw [top_coeff _ _ d]
    exact mul_pos (by exact_mod_cast Nat.choose_pos d) h
  filter_upwards [e] with n g i
  rcases le_or_gt i P.natDegree with l|l
  · exact g i (mem_range.mpr (Nat.lt_succ_of_le l))
  rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]

theorem eventual_power (P : Poly) (h : 0 < P.leadingCoeff.leadingCoeff) :
    ∀ᶠ B : ℕ in atTop, 0 < (P.eval (X^B)).leadingCoeff := by
  rcases Nat.eq_zero_or_pos P.natDegree with u|u
  · have e : P = C P.leadingCoeff := by
      conv_rhs => rw [leadingCoeff,u]
      exact eq_C_of_natDegree_eq_zero u
    exact Eventually.of_forall fun n => by rw [e,eval_C]; exact h
  have e : ∀ᶠ B : ℕ in atTop, ∀ i ∈ range P.natDegree, (P.coeff i).natDegree < B := by
    apply (eventually_all_finset _).mpr
    exact fun i _ => eventually_gt_atTop _
  filter_upwards [e,eventually_gt_atTop 0] with B v hb
  have nz : P.leadingCoeff ≠ 0 := fun z => by simp [z] at h
  rw [eval_eq_sum_range,sum_range_succ,← leadingCoeff]
  apply lt_of_lt_of_eq h
  symm
  rw [leadingCoeff_add_of_degree_lt]
  · rw [leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,leadingCoeff_X,one_pow,one_pow,mul_one]
  apply degree_lt_degree
  rw [natDegree_mul nz (by simp),← pow_mul,natDegree_X_pow]
  have a : 0 < B * P.natDegree := Nat.mul_pos hb u
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ (n:=B*P.natDegree-1) _ ?_) (by omega)
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul,natDegree_X_pow]
  have d := v i hi
  have z := Nat.mul_le_mul_left B (mem_range.mp hi : i+1 ≤ P.natDegree)
  rw [Nat.mul_succ] at z
  omega

theorem translate_outer (P : Poly) (m : P.Monic) :
    ∀ᶠ B : ℕ in atTop, ∀ k, 0 ≤ ((taylor (X^B) P).coeff k).leadingCoeff := by
  have e : ∀ᶠ B : ℕ in atTop, ∀ i ∈ range (P.natDegree+1),
      0 < ((taylor (X^B) P).coeff i).leadingCoeff := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have d := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [taylor_coeff]
    apply eventual_power
    rw [top_coeff _ _ d,m.leadingCoeff,mul_one,
      show (P.natDegree.choose i:ℤ[X]) = C (P.natDegree.choose i:ℤ) by simp,
      leadingCoeff_C]
    exact_mod_cast Nat.choose_pos d
  filter_upwards [e] with B h k
  rcases le_or_gt k P.natDegree with l|l
  · exact (h k (mem_range.mpr (Nat.lt_succ_of_le l))).le
  rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]),leadingCoeff_zero]

theorem translate_inner (P : Poly) (m : ∀ k, 0 ≤ (P.coeff k).leadingCoeff) :
    ∀ᶠ a : ℤ in atTop, ∀ k j, 0 ≤ (taylor a (P.coeff k)).coeff j := by
  have e : ∀ᶠ a : ℤ in atTop, ∀ i ∈ range (P.natDegree+1), ∀ j,
      0 ≤ (taylor a (P.coeff i)).coeff j :=
    (eventually_all_finset _).mpr fun i _ => eventual_translate _ (m i)
  filter_upwards [e] with a h k j
  rcases le_or_gt k P.natDegree with l|l
  · exact h k (mem_range.mpr (Nat.lt_succ_of_le l)) j
  simp [coeff_eq_zero_of_natDegree_lt l]
end OGP.Geo

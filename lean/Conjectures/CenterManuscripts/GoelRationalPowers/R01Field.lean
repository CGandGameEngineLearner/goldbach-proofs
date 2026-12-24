import Conjectures.CenterManuscripts.GoelRationalQuotients.G28Extract

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat.Power

open Module IntermediateField Polynomial
variable {B d : ℕ}

def discrBound (d B : ℕ) := 4 * d^4 * (B+1)

theorem root_height {F : Type} [Field F] [CharZero F] {x : F}
    (hd : 0 < d) (hx : absLogHeight₁ (x^d) ≤ B) : absLogHeight₁ x ≤ B := by
  rw [absLogHeight₁_pow] at hx
  exact (le_mul_of_one_le_left (absLogHeight₁_nonneg x)
    (show (1:ℝ) ≤ d by exact_mod_cast hd)).trans hx

theorem field_root {a : ℚ} (hd : 0 < d) (ha : 0 < a) (h : absLogHeight₁ a ≤ B) :
    ∃ (K : IntermediateField ℚ ℝ) (_ : NumberField K) (u : K),
      0 < (u:ℝ) ∧ (u:ℝ)^d = a ∧ absLogHeight₁ u ≤ B ∧ finrank ℚ K ≤ d ∧
        Real.log |(discr K:ℝ)| ≤ discrBound d B := by
  classical
  let z : ℝ := (a:ℝ) ^ (d:ℝ)⁻¹
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hz : z^d = a := Real.rpow_inv_natCast_pow hp.le hd.ne'
  have h1 : (aeval z) (X^d - C a) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C,eq_ratCast,hz,sub_self]
  have hi : IsIntegral ℚ z := ⟨_,monic_X_pow_sub_C a hd.ne',h1⟩
  let K := IntermediateField.adjoin ℚ ({z} : Set ℝ)
  let u : K := ⟨z,subset_adjoin ℚ {z} (Set.mem_singleton z)⟩
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  let : NumberField K := NumberField.of_module_finite ℚ K
  have low : absLogHeight₁ z ≤ B := by
    apply root_height hd
    rw [hz,← eq_ratCast (algebraMap ℚ ℝ),absLogHeight₁_map]
    exact h
  have dim : finrank ℚ K ≤ d := by
    rw [show finrank ℚ K = _ from adjoin.finrank hi]
    exact (natDegree_le_natDegree (minpoly.min ℚ z (monic_X_pow_sub_C a hd.ne') h1)).trans_eq
      (natDegree_X_pow_sub_C a)
  refine ⟨K,inferInstance,u,Real.rpow_pos_of_pos hp _,hz,?_,dim,?_⟩
  · rw [← absLogHeight₁_coe K]
    exact low
  have ht : IntermediateField.adjoin ℚ ((fun x : K ↦ (x:ℝ)) ⁻¹' {z}) = ⊤ :=
    adjoin_preimage_val_eq_top ℚ {z}
  refine (log_abs_discr_le_of_generators_height_le ht (Nat.cast_nonneg B) ?_).trans ?_
  · intro y hy
    change (y:ℝ) = z at hy
    rw [← absLogHeight₁_coe K,hy]
    exact low
  · unfold discrBound
    push_cast
    gcongr

theorem real_proximity {K : IntermediateField ℚ ℝ} [NumberField K]
    {S : Finset (Place K)} (hi : ∀ v, Place.infinite v ∈ S) (y : K) :
    Real.log |(y:ℝ)| ≤ finrank ℚ K * PowerSum.proximityOn S y := by
  let v := InfinitePlace.mk (Complex.ofRealHom.comp K.val.toRingHom)
  have h := PowerSum.log_le_finrank_mul_proximityOn (hi v) y
  rw [Place.abs_infinite] at h
  change Real.log ‖((y:ℝ):ℂ)‖ ≤ _ at h
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h
end SparseRat.Power

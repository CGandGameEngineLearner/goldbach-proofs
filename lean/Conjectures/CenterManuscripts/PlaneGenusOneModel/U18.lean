import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U01
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Gen

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Disc.
-/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- The integral matrix argument below is adapted and generalized from
   Vilin97/MazurTheorem at 9327963d4ec14fba49c7b14b004fd00707ffc2e9,
   MazurTorsion/NumberTheory/XOneEighteenTwoDivisionMinkowski.lean.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   The sextic field and the numerical bounds are different here. -/

namespace X13
open Polynomial NumberField IntermediateField Module NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

theorem noReal (hm : minpoly ℚ (θ : K) = F) : nrRealPlaces K = 0 := by
  obtain ⟨i, hi, _⟩ := hasIota hm
  classical
  refine (@Fintype.card_eq_zero_iff _ _).2 ⟨fun ⟨v,hv⟩ => ?_⟩
  let f := (embedding_of_isReal hv).comp (algebraMap (𝓞 K) K)
  have h := congrArg f hi
  rw [map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (f i)]

theorem threeComplex (hm : minpoly ℚ (θ : K) = F) (hd : finrank ℚ K = 6) :
    nrComplexPlaces K = 3 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [noReal hm, hd] at h
  omega

private theorem discr_dvd_int {n : ℕ} (b : Basis (Fin n) ℚ K) (h : ∀ j, IsIntegral ℤ (b j))
    {d : ℤ} (he : Algebra.discr ℚ b = (d : ℚ)) : NumberField.discr K ∣ d := by
  let e := (integralBasis K).indexEquiv b
  let b' := (integralBasis K).reindex e
  have hdisc : Algebra.discr ℚ b' = (NumberField.discr K : ℚ) := by
    simp only [b', Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr]
  have hentry : ∀ i j, IsIntegral ℤ (b'.toMatrix b i j) := by
    intro i j
    let x : 𝓞 K := ⟨b j, h j⟩
    have hx := NumberField.integralBasis_repr_apply (K := K) x (e.symm i)
    rw [Basis.toMatrix_apply]
    change IsIntegral ℤ (b'.repr (x : K) i)
    rw [show b'.repr (x : K) i = (integralBasis K).repr (x : K) (e.symm i) by
      simp only [b', Basis.repr_reindex_apply], hx]
    exact isIntegral_algebraMap
  have heq : Algebra.discr ℚ b =
      (b'.toMatrix b).det ^ 2 * Algebra.discr ℚ b' := by
    nth_rw 1 [← b'.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hentry)
  rw [he, hdisc, ← hz] at heq
  refine ⟨z^2, Rat.intCast_inj.mp ?_⟩
  rw [Int.cast_mul, Int.cast_pow, mul_comm]
  simpa only [algebraMap.coe_inj, eq_intCast] using heq

theorem discBound (hm : minpoly ℚ (θ : K) = F) (hd : finrank ℚ K = 6) :
    (NumberField.discr K).natAbs ≤ 10816 := by
  obtain ⟨w, hw, ht⟩ := small_gen hm
  obtain ⟨hmin, htop⟩ := w_minpoly hm hd hw ht
  have hwa : Algebra.adjoin ℚ {(w : K)} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => IsAlgebraic.of_finite ℚ x), htop]
    rfl
  let b := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (w : K)) hwa
  have hb : b.gen = (w : K) := rfl
  let a := AdjoinRoot.powerBasis G_monic.ne_zero
  haveI : Fact (Irreducible G) := ⟨hmin ▸ minpoly.irreducible (IsIntegral.of_finite ℚ (w : K))⟩
  have hmin' : minpoly ℚ a.gen = minpoly ℚ b.gen := by
    rw [hb, hmin]
    change minpoly ℚ (AdjoinRoot.root G) = G
    exact (AdjoinRoot.minpoly_root G_monic.ne_zero).trans (by rw [G_monic.leadingCoeff, inv_one, map_one, mul_one])
  let e := a.equivOfMinpoly b hmin'
  have hgen : e a.gen = b.gen := PowerBasis.equivOfMinpoly_gen _ _ _
  let c := a.basis.map e.toLinearEquiv
  have hi : ∀ j, IsIntegral ℤ (c j) := by
    intro j
    change IsIntegral ℤ (e (a.basis j))
    rw [a.basis_eq_pow, map_pow, hgen, hb]
    exact w.property.pow j
  have he : Algebra.discr ℚ c = ((-10816 : ℤ) : ℚ) := by
    calc
      Algebra.discr ℚ c = Algebra.discr ℚ (e ∘ a.basis) := by congr 1
      _ = Algebra.discr ℚ a.basis := (Algebra.discr_eq_discr_of_algEquiv a.basis e).symm
      _ = G.discr := AdjoinRoot.discr_powerBasis_eq_discr G_monic deriv_G_deg
      _ = _ := by rw [G_discr]; norm_num
  simpa using Int.natAbs_le_of_dvd_ne_zero (discr_dvd_int c hi he)
    (by norm_num : (-10816 : ℤ) ≠ 0)

theorem minkowski_small (hm : minpoly ℚ (θ : K) = F) (hd : finrank ℚ K = 6) :
    ⌊(4 / Real.pi) ^ nrComplexPlaces K *
      ((Nat.factorial (finrank ℚ K) : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) *
        Real.sqrt |(NumberField.discr K : ℝ)|)⌋₊ ≤ 3 := by
  have hD : |NumberField.discr K| ≤ (10816 : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast discBound hm hd
  have hs : Real.sqrt |(NumberField.discr K : ℝ)| ≤ 104 := by
    rw [Real.sqrt_le_iff, ← Int.cast_abs]
    exact ⟨by norm_num, by norm_num; exact_mod_cast hD⟩
  have hp : 0 < Real.pi := Real.pi_pos
  rw [threeComplex hm hd, hd]
  apply Nat.le_of_lt_succ
  refine (Nat.floor_lt' (by decide : 3+1 ≠ 0)).mpr ?_
  calc
    _ ≤ (4 / (3.14 : ℝ)) ^ 3 * ((Nat.factorial 6 : ℝ) / (6 : ℝ)^6 * 104) := by
      simp only [Nat.cast_ofNat]
      gcongr
      exact Real.pi_gt_d2.le
    _ < _ := by norm_num [Nat.factorial]

end X13

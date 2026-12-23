import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book068
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book081
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book083
import Mathlib.Analysis.MeanInequalities
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass

theorem Character.shared_branch_le (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {s : ℕ} (A : Fin s → Tensor Coeff X Y Z) (i : Fin s) :
    f (ofTensor (A i)) ≤ f (ofTensor (Separation.shared A)) := by
  have hr := CoefficientTensor.Restricts.pullback (Separation.shared A)
    id (fun y => (i, y)) (fun z => (i, z))
  have heq : Tensor.pullback id (fun y => (i, y)) (fun z => (i, z))
      (Separation.shared A) = A i := by
    funext x y z
    simp [Tensor.pullback, Separation.shared]
  rw [heq] at hr
  exact f.monotone' (ofTensor_le hr)

theorem Character.one_le_of_tensor_ne_zero (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (hT : T ≠ 0) : 1 ≤ f (ofTensor T) := by
  have h := f.monotone' (ofTensor_le
    (CoefficientTensor.nonzero_restricts_natTensor_one hT))
  have hunit : ofTensor (CoefficientTensor.natTensor 1) = (1 : TensorClass) := by
    simpa only [Nat.cast_one] using (natCast_eq_ofTensor_natTensor 1).symm
  calc
    1 = f.toHom (ofTensor (CoefficientTensor.natTensor 1)) := by
      rw [hunit]
      exact f.toHom.map_one.symm
    _ ≤ f.toHom (ofTensor T) := h

theorem Character.tag_count_fiber (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {s N : ℕ} (A : Fin s → Tensor Coeff X Y Z)
    (c : TagWords.CountVector s N) (hc : 0 < (TagWords.fiber c).card) :
    ((TagWords.fiber c).card : ℝ) ^ f.pX *
        TagWords.countWeight (fun i => (f (ofTensor (A i)) : ℝ)) c ≤
      5 * (f (ofTensor (Separation.shared A)) : ℝ) ^ N := by
  classical
  let M := (TagWords.fiber c).card
  let e : Fin M ≃ {w // w ∈ TagWords.fiber c} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (TagWords.fiber c))).symm
  let B := fun i : Fin M => TagTensorWords.wordBranch A (e i).val
  let C : ℝ≥0 := TagWords.countWeight (fun i => f (ofTensor (A i))) c
  have hvalue : ∀ i, f (ofTensor (B i)) = C := by
    intro i
    exact TagTensorWords.map_wordBranch_of_mem_fiber f A (e i).property
  have hsep := f.charged_separation_equal hc B C hvalue
  have hselect := TagTensorWords.restricts_power_shared_fiber_enumeration A c e
  have hmono : f (ofTensor (Separation.shared B)) ≤
      (f (ofTensor (Separation.shared A))) ^ N := by
    have h := f.monotone' (ofTensor_le hselect)
    simpa only [Character.map_power_tensor] using h
  have hfinite : C * f (dotX M) ≤
      5 * (f (ofTensor (Separation.shared A))) ^ N :=
    hsep.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))
  have hreal : (C : ℝ) * f.dotXValue M ≤
      5 * (f (ofTensor (Separation.shared A)) : ℝ) ^ N := by
    exact_mod_cast hfinite
  rw [f.dotXValue_eq_rpow M (Nat.succ_le_iff.mpr hc)] at hreal
  have hC : (C : ℝ) =
      TagWords.countWeight (fun i => (f (ofTensor (A i)) : ℝ)) c := by
    simp [C, TagWords.countWeight]
  rw [hC, mul_comm] at hreal
  exact hreal

end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper

theorem polynomialTensor_ne_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    polynomialTensor a b ≠ 0 := by
  intro heq
  let i : Fin a := ⟨0, by omega⟩
  let j : Fin b := ⟨0, by omega⟩
  let k : Fin (a + b - 1) := ⟨0, by omega⟩
  have h := congrFun (congrFun (congrFun heq i) j) k
  norm_num [polynomialTensor, i, j, k] at h

namespace TensorClass

theorem Character.polynomial_value_pos (f : Character) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < (f (ofTensor (polynomialTensor a b)) : ℝ) := by
  have h := f.one_le_of_tensor_ne_zero _ (polynomialTensor_ne_zero ha hb)
  have hr : (1 : ℝ) ≤ f (ofTensor (polynomialTensor a b)) := by exact_mod_cast h
  linarith

theorem Character.polynomial_value_le (f : Character) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (f (ofTensor (polynomialTensor a b)) : ℝ) ≤ (a : ℝ) + (b : ℝ) - 1 := by
  have hRank : rank (ofTensor (polynomialTensor a b)) ≤ a + b - 1 := by
    rw [rank_ofTensor]
    exact (CoefficientTensor.rank_le_iff _ _).mpr (polynomialTensor_rankAtMost a b)
  have hnn : f (ofTensor (polynomialTensor a b)) ≤ (a + b - 1 : ℕ) :=
    (f.le_rank _).trans (Nat.cast_le.mpr hRank)
  have hr : (f (ofTensor (polynomialTensor a b)) : ℝ) ≤ ((a + b - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnn
  have hab : 1 ≤ a + b := by omega
  simpa only [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one] using hr

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass

theorem Character.shared_tag_optimized_of_pos (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {s : ℕ} (hs : 0 < s) (A : Fin s → Tensor Coeff X Y Z)
    (hA : ∀ i, 0 < (f (ofTensor (A i)) : ℝ)) (hp : 0 < f.pX) :
    (∑ i, (f (ofTensor (A i)) : ℝ) ^ (1 / f.pX)) ^ f.pX ≤
      (f (ofTensor (Separation.shared A)) : ℝ) := by
  apply TensorSpectrum.tag_optimized_of_fiber_bounds hs f.pX hp
    (fun i => (f (ofTensor (A i)) : ℝ)) hA
    (f (ofTensor (Separation.shared A)) : ℝ)
    (f (ofTensor (Separation.shared A))).coe_nonneg
  intro N hN c hc
  exact f.tag_count_fiber A c hc

theorem Character.shared_tag_optimized (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {s : ℕ} (hs : 0 < s) (A : Fin s → Tensor Coeff X Y Z)
    (hA : ∀ i, A i ≠ 0) (hp : 0 < f.pX) :
    (∑ i, (f (ofTensor (A i)) : ℝ) ^ (1 / f.pX)) ^ f.pX ≤
      (f (ofTensor (Separation.shared A)) : ℝ) := by
  apply f.shared_tag_optimized_of_pos hs A (fun i => ?_) hp
  have h := f.one_le_of_tensor_ne_zero (A i) (hA i)
  have hr : (1 : ℝ) ≤ f (ofTensor (A i)) := by exact_mod_cast h
  linarith

theorem Character.shared_tag_entropy (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {s : ℕ} (hs : 0 < s) (A : Fin s → Tensor Coeff X Y Z)
    (hA : ∀ i, 0 < (f (ofTensor (A i)) : ℝ))
    (q : Fin s → ℝ) (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    Real.exp (f.pX * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (f (ofTensor (A i)) : ℝ) ^ q i) ≤
      (f (ofTensor (Separation.shared A)) : ℝ) := by
  by_cases hp : f.pX = 0
  · rw [hp]
    apply TensorSpectrum.tag_entropy_exp_zero_le
      (fun i => (f (ofTensor (A i)) : ℝ)) q
      (f (ofTensor (Separation.shared A)) : ℝ) hA hq hqsum
    intro i
    exact_mod_cast f.shared_branch_le A i
  · have hp' : 0 < f.pX := lt_of_le_of_ne f.pX_nonneg (Ne.symm hp)
    exact TensorSpectrum.tag_entropy_exp_le_of_bound f.pX
      (f (ofTensor (Separation.shared A)) : ℝ)
      (fun i => (f (ofTensor (A i)) : ℝ)) q hp' hA hq hqsum
      (f.shared_tag_optimized_of_pos hs A hA hp')

end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass

theorem polynomialTensor_one_left_class (n : ℕ) :
    ofTensor (polynomialTensor 1 n) = dotX n := by
  let u : Fin 1 ≃ Unit := Equiv.ofUnique _ _
  let e : Fin (1 + n - 1) ≃ Fin n := finCongr (by omega)
  have h : polynomialTensor 1 n =
      Tensor.pullback u (Equiv.refl _) e (CoefficientTensor.dotXCoeff n) := by
    funext i j k
    simp [Tensor.pullback, CoefficientTensor.dotXCoeff,
      Fin.ext_iff, e]
  change ofTensor (polynomialTensor 1 n) = ofTensor (CoefficientTensor.dotXCoeff n)
  rw [h]
  exact ofTensor_pullback_equiv _ _ _ _

namespace Character

private theorem rpow_two_injective {p q : ℝ}
    (h : (2 : ℝ) ^ p = (2 : ℝ) ^ q) : p = q := by
  have hlog := congrArg Real.log h
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
  have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  nlinarith

theorem permuted_dotXValue (f : Character) (i : Fin 6) (n : ℕ) :
    (f.permuted i).dotXValue n =
      ![f.dotXValue n, f.dotYValue n, f.dotXValue n,
        f.dotYValue n, f.dotZValue n, f.dotZValue n] i := by
  unfold dotXValue
  rw [f.permuted_dotX]
  fin_cases i <;> rfl

theorem permuted_pX (f : Character) (i : Fin 6) :
    (f.permuted i).pX = ![f.pX, f.pY, f.pX, f.pY, f.pZ, f.pZ] i := by
  apply rpow_two_injective
  have hvalue := (f.permuted i).dotXValue_eq_rpow 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hvalue
  rw [← hvalue, permuted_dotXValue]
  simp only [f.dotXValue_eq_rpow 2 (by norm_num),
    f.dotYValue_eq_rpow 2 (by norm_num), f.dotZValue_eq_rpow 2 (by norm_num),
    Nat.cast_ofNat]
  fin_cases i <;> rfl

theorem sum_permuted_pX (f : Character) :
    (∑ i : Fin 6, (f.permuted i).pX) = 2 * (f.pX + f.pY + f.pZ) := by
  simp [permuted_pX, Fin.sum_univ_succ]
  ring

def meanExponent (f : Character) : ℝ := (f.pX + f.pY + f.pZ) / 3

theorem meanExponent_nonneg (f : Character) : 0 ≤ f.meanExponent :=
  div_nonneg f.sum_exponents_nonneg (by norm_num)

theorem meanExponent_le_one (f : Character) : f.meanExponent ≤ 1 := by
  unfold meanExponent
  linarith [f.sum_exponents_le_three]

theorem sum_exponents_eq_three_meanExponent (f : Character) :
    f.pX + f.pY + f.pZ = 3 * f.meanExponent := by
  unfold meanExponent
  ring

theorem sum_permuted_pX_eq_six_meanExponent (f : Character) :
    (∑ i : Fin 6, (f.permuted i).pX) = 6 * f.meanExponent := by
  rw [sum_permuted_pX]
  unfold meanExponent
  ring

theorem sum_exponents_permuted (f : Character) (i : Fin 6) :
    (f.permuted i).pX + (f.permuted i).pY + (f.permuted i).pZ =
      f.pX + f.pY + f.pZ := by
  apply rpow_two_injective
  have hleft := (f.permuted i).square_value_eq_rpow 2 (by norm_num)
  have hright := f.square_value_eq_rpow 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hleft hright
  rw [← hleft, ← hright, f.permuted_square]

@[simp] theorem meanExponent_permuted (f : Character) (i : Fin 6) :
    (f.permuted i).meanExponent = f.meanExponent := by
  unfold meanExponent
  rw [sum_exponents_permuted]

theorem permuted_polynomialTensor_one_left_value
    (f : Character) (i : Fin 6) (n : ℕ) (hn : 1 ≤ n) :
    (f.permuted i (ofTensor (polynomialTensor 1 n)) : ℝ) =
      (n : ℝ) ^ (f.permuted i).pX := by
  rw [polynomialTensor_one_left_class]
  exact (f.permuted i).dotXValue_eq_rpow n hn

theorem permuted_polynomialTensor_one_left_vector
    (f : Character) (i : Fin 6) (n : ℕ) (hn : 1 ≤ n) :
    (f.permuted i (ofTensor (polynomialTensor 1 n)) : ℝ) =
      (n : ℝ) ^ (![f.pX, f.pY, f.pX, f.pY, f.pZ, f.pZ] i) := by
  rw [permuted_polynomialTensor_one_left_value f i n hn, permuted_pX]

theorem permuted_polynomialTensor_one_right_value
    (f : Character) (i : Fin 6) (n : ℕ) (hn : 1 ≤ n) :
    (f.permuted i (ofTensor (polynomialTensor n 1)) : ℝ) =
      (n : ℝ) ^ (f.permuted (permuteSwapXY i)).pX := by
  rw [← swapXY_polynomialTensor 1 n, f.permuted_swapXY]
  exact f.permuted_polynomialTensor_one_left_value (permuteSwapXY i) n hn

end Character
end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TagHeterogeneous

def determinantQuotientTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 3)) (Fin (a + b + 3)) :=
  fun i j k => if i.val + j.val = k.val then 1 else 0

def determinantKernelTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 1)) (Fin (a + b + 1)) :=
  fun i j k => if i.val + j.val = k.val then 1 else 0

theorem determinantGradedTensor_eq_sharedTwo (a b : ℕ) :
    determinantGradedTensor a b =
      sharedTwo (determinantQuotientTensor a b) (determinantKernelTensor a b) := by
  funext i j k
  cases j <;> cases k <;> rfl

theorem ofTensor_determinantQuotient (a b : ℕ) :
    TensorClass.ofTensor (determinantQuotientTensor a b) =
      TensorClass.ofTensor (polynomialTensor (a + 1) (b + 3)) := by
  let e : Fin (a + b + 3) ≃ Fin (a + 1 + (b + 3) - 1) := finCongr (by omega)
  have heq : determinantQuotientTensor a b =
      Tensor.pullback (Equiv.refl _) (Equiv.refl _) e
        (polynomialTensor (a + 1) (b + 3)) := by
    funext i j k
    rfl
  rw [heq]
  exact TensorClass.ofTensor_pullback_equiv _ _ _ _

theorem ofTensor_determinantKernel (a b : ℕ) :
    TensorClass.ofTensor (determinantKernelTensor a b) =
      TensorClass.ofTensor (polynomialTensor (a + 1) (b + 1)) := by
  let e : Fin (a + b + 1) ≃ Fin (a + 1 + (b + 1) - 1) := finCongr (by omega)
  have heq : determinantKernelTensor a b =
      Tensor.pullback (Equiv.refl _) (Equiv.refl _) e
        (polynomialTensor (a + 1) (b + 1)) := by
    funext i j k
    rfl
  rw [heq]
  exact TensorClass.ofTensor_pullback_equiv _ _ _ _

theorem ofTensor_determinant_uniform (a b : ℕ) :
    TensorClass.ofTensor (Separation.shared
      (twoFamily (determinantQuotientTensor a b) (determinantKernelTensor a b))) =
      TensorClass.ofTensor (determinantGradedTensor a b) := by
  rw [ofTensor_shared_twoFamily, determinantGradedTensor_eq_sharedTwo]

theorem ofTensor_determinant_family (a b : ℕ) (j : Fin 2) :
    TensorClass.ofTensor
      (twoFamily (determinantQuotientTensor a b) (determinantKernelTensor a b) j) =
      ![TensorClass.ofTensor (polynomialTensor (a + 1) (b + 3)),
        TensorClass.ofTensor (polynomialTensor (a + 1) (b + 1))] j := by
  rw [ofTensor_twoFamily, ofTensor_determinantQuotient, ofTensor_determinantKernel]

def triplingReverseEquiv (a : ℕ) : Fin a ≃ Fin a where
  toFun := triplingReverse
  invFun := triplingReverse
  left_inv := triplingReverse_involutive
  right_inv := triplingReverse_involutive

theorem ofTensor_triplingMiddle (a h : ℕ) :
    TensorClass.ofTensor (triplingMiddleTensor a h) =
      TensorClass.swapYZ (TensorClass.ofTensor (polynomialTensor a h)) := by
  have heq : triplingMiddleTensor a h =
      Tensor.pullback (triplingReverseEquiv a) (Equiv.refl _) (Equiv.refl _)
        (CoefficientTensor.swapYZ (polynomialTensor a h)) := rfl
  rw [heq, TensorClass.ofTensor_pullback_equiv, TensorClass.swapYZ_ofTensor]

theorem ofTensor_tripling_family (a h : ℕ) (j : Fin 3) :
    TensorClass.ofTensor
      (threeFamily (polynomialTensor a h) (triplingMiddleTensor a h)
        (polynomialTensor a h) j) =
      ![TensorClass.ofTensor (polynomialTensor a h),
        TensorClass.swapYZ (TensorClass.ofTensor (polynomialTensor a h)),
        TensorClass.ofTensor (polynomialTensor a h)] j := by
  rw [ofTensor_threeFamily, ofTensor_triplingMiddle]

theorem determinant_family_value_pos (f : TensorClass.Character) (a b : ℕ) (j : Fin 2) :
    0 < (f (TensorClass.ofTensor
      (twoFamily (determinantQuotientTensor a b) (determinantKernelTensor a b) j)) : ℝ) := by
  rw [ofTensor_determinant_family]
  fin_cases j <;> simp only
  · exact f.polynomial_value_pos _ _ (by omega) (by omega)
  · exact f.polynomial_value_pos _ _ (by omega) (by omega)

theorem tripling_middle_value_pos (f : TensorClass.Character) (a h : ℕ)
    (ha : 1 ≤ a) (hh : 1 ≤ h) :
    0 < (f (TensorClass.ofTensor (triplingMiddleTensor a h)) : ℝ) := by
  rw [ofTensor_triplingMiddle]
  have hp := (f.permuted 2).polynomial_value_pos a h ha hh
  simpa [TensorClass.Character.permuted_apply, TensorClass.permute,
    TensorClass.permuteHom, TensorClass.swapYZHom] using hp

theorem tripling_family_value_pos (f : TensorClass.Character) (a h : ℕ)
    (ha : 1 ≤ a) (hh : 1 ≤ h) (j : Fin 3) :
    0 < (f (TensorClass.ofTensor
      (threeFamily (polynomialTensor a h) (triplingMiddleTensor a h)
        (polynomialTensor a h) j)) : ℝ) := by
  rw [ofTensor_threeFamily]
  fin_cases j <;> simp only
  · exact f.polynomial_value_pos _ _ ha hh
  · exact tripling_middle_value_pos f a h ha hh
  · exact f.polynomial_value_pos _ _ ha hh

end OAI.LinearAlgebra.MatrixExponent.Upper.TagHeterogeneous
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Upper Upper.TensorClass Upper.TagHeterogeneous

private def poly (f : Character) (m n : ℕ) : ℝ :=
  f (ofTensor (polynomialTensor (m + 1) (n + 1)))

private theorem poly_pos (f : Character) (m n : ℕ) : 0 < poly f m n :=
  f.polynomial_value_pos _ _ (by omega) (by omega)

private theorem root_le {a b p : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (h : a ^ p ≤ b) :
    a ≤ b ^ (1 / p) := by
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg ha p) h (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one] at ht

private theorem concave (f : Character) (hp : 0 < f.pX) (m n : ℕ) :
    poly f m (n + 2) ^ (1 / f.pX) + poly f m n ^ (1 / f.pX) ≤
      2 * poly f m (n + 1) ^ (1 / f.pX) := by
  have h := f.shared_tag_optimized_of_pos (by decide : 0 < 2) _
    (determinant_family_value_pos f m n) hp
  rw [ofTensor_determinant_uniform] at h
  have ht := h.trans (f.determinant_graded_le m n)
  simp only [ofTensor_determinant_family, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ht
  change (poly f m (n + 2) ^ (1 / f.pX) + poly f m n ^ (1 / f.pX)) ^ f.pX ≤
    (2 : ℝ) ^ f.pX * poly f m (n + 1) at ht
  have h₁ := poly_pos f m n
  have h₂ := poly_pos f m (n + 2)
  have he := root_le hp (by positivity) ht
  rwa [Real.mul_rpow (by positivity) (poly_pos f _ _).le, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hp.ne', Real.rpow_one] at he

theorem poly_row (f : Character) (hp : 0 < f.pX) (m : ℕ) :
    Row (fun n => poly f m n ^ (1 / f.pX))
      (fun n => (f (swapYZ (ofTensor (polynomialTensor (m + 1) (n + 1)))) : ℝ) ^ (1 / f.pX)) m := by
  refine ⟨fun n => Real.rpow_pos_of_pos (poly_pos f _ _) _, ?_, ?_⟩
  · apply antitone_nat_of_succ_le
    intro n
    simp only [TensorSpectrum.rowDifference, Nat.add_assoc, Nat.reduceAdd]
    linarith only [concave f hp m n]
  · intro n
    have h := f.shared_tag_optimized_of_pos (by decide : 0 < 3) _
      (tripling_family_value_pos f (m + 1) (n + 1) (by omega) (by omega)) hp
    rw [ofTensor_tripling_uniform] at h
    have ht := h.trans (f.tripling_graded_le (m + 1) (n + 1) (by omega) (by omega))
    simp only [ofTensor_tripling_family, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ht
    rw [show 3 * (n + 1) + (m + 1) - 1 = (3 * n + m + 2) + 1 by omega] at ht
    have he := root_le hp (by positivity) ht
    unfold poly
    linarith only [he]

private def price (f : Character) (i : Fin 6) (m n : ℕ) : ℝ :=
  Real.log (poly (f.permuted i) m n)

private theorem price_bound (f : Character) (i : Fin 6) : LogBound (price f i) := by
  intro m n
  apply Real.log_le_log (poly_pos _ _ _)
  have h := (f.permuted i).polynomial_value_le (m + 1) (n + 1) (by omega) (by omega)
  push_cast at h
  unfold poly
  linarith

private theorem price_swap (f : Character) (i : Fin 6) :
    Function.swap (price f i) = price f (permuteSwapXY i) := by
  funext m n
  unfold Function.swap price poly
  rw [← swapXY_polynomialTensor (m + 1) (n + 1), f.permuted_swapXY]

private theorem paired_prices (f : Character) (i j : Fin 6) {d : ℝ}
    (hd : 0 < d) (hi : (f.permuted i).pX = d) (hj : (f.permuted j).pX = d)
    (hij : permuteSwapYZ i = j) (hji : permuteSwapYZ j = i) :
    Increments (price f i) (price f j) d := by
  apply increments_of_rows hd (poly_pos _) (poly_pos _)
  · intro m
    have h := poly_row (f.permuted i) (hi.symm ▸ hd) m
    simp only [hi, f.permuted_swapYZ, hij] at h
    exact h
  · intro m
    have h := poly_row (f.permuted j) (hj.symm ▸ hd) m
    simp only [hj, f.permuted_swapYZ, hji] at h
    exact h

theorem character_bound (f : Character) (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    4 * (f.pX * B * C + f.pY * A * C + f.pZ * A * B) ≤ ((A : ℝ) + B + C) ^ 2 := by
  have h (x : ℝ) (hx : x ≤ 1) (i j : ℕ) : x * i * j ≤ (i : ℝ) * j :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hx) (by positivity)
  have h₁ := h _ f.pX_le_one B C
  have h₂ := h _ f.pY_le_one A C
  have h₃ := h _ f.pZ_le_one A B
  rcases eq_or_lt_of_le f.pX_nonneg with hx | hx
  · rw [← hx]
    linarith only [h₂, h₃, sq_nonneg ((A : ℝ) - B - C)]
  rcases eq_or_lt_of_le f.pY_nonneg with hy | hy
  · rw [← hy]
    linarith only [h₁, h₃, sq_nonneg ((B : ℝ) - A - C)]
  rcases eq_or_lt_of_le f.pZ_nonneg with hz | hz
  · rw [← hz]
    linarith only [h₁, h₂, sq_nonneg ((C : ℝ) - A - B)]
  refine weighted_growth hx.le hy.le hz.le ?_ ?_ ?_
    (price_bound f 0) (price_bound f 2) (price_bound f 3) hA hB hC
  · exact paired_prices f 0 2 hx (by rw [f.permuted_pX]; rfl) (by rw [f.permuted_pX]; rfl)
      rfl rfl
  · rw [price_swap]
    exact paired_prices f 1 3 hy (by rw [f.permuted_pX]; rfl) (by rw [f.permuted_pX]; rfl)
      rfl rfl
  · rw [price_swap, price_swap]
    exact paired_prices f 4 5 hz (by rw [f.permuted_pX]; rfl) (by rw [f.permuted_pX]; rfl)
      rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Upper Upper.TensorClass

private def dots (i j k : ℕ) : TensorClass := dotX j * dotY i * dotZ k

private theorem dots_power (i j k t : ℕ) : dots (i ^ t) (j ^ t) (k ^ t) = (dots i j k) ^ t := by
  induction t with
  | zero => simp [dots]
  | succ t ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ, ← ih]
    simp only [dots, ← dotX_mul, ← dotY_mul, ← dotZ_mul]
    exact (congrArg (· * _) (mul_mul_mul_comm _ _ _ _)).trans (mul_mul_mul_comm _ _ _ _)

open OAI.MatrixMultiplication.Foundation Upper.CoefficientTensor in
private theorem rank_of_dots {i j k r : ℕ} (h : dots i j k ≤ (r : TensorClass)) :
    RankLE Coeff i j k r := by
  have hr := TensorClass.rank_mono h
  rw [rank_natCast, dots, dotX, dotY, dotZ, ofTensor_mul, ofTensor_mul, rank_ofTensor] at hr
  obtain ⟨a, b, c, he⟩ := (CoefficientTensor.rank_le_iff _ _).mp hr
  refine ⟨fun l x => a l (((), x.1), x.2), fun l y => b l ((y.2, ()), y.1),
    fun l z => c l ((z.2, z.1), ()), ?_⟩
  intro x y z
  have hh := congrFun (congrFun (congrFun he (((), x.1), x.2)) ((y.2, ()), y.1)) ((z.2, z.1), ())
  refine hh.symm.trans ?_
  simp [Tensor.product, dotXCoeff, dotYCoeff, dotZCoeff, ite_and]
  grind

private theorem rounded_dot {n : ℕ} (hn : 0 < n) {a p : ℝ} (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (side n a : ℝ) ^ p ≤ 2 * (n : ℝ) ^ (a * p) := by
  calc
    _ ≤ (2 * (n : ℝ) ^ a) ^ p :=
      Real.rpow_le_rpow (by positivity) (side_le hn ha) hp
    _ = (2 : ℝ) ^ p * (n : ℝ) ^ (a * p) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp'

private theorem price_dots (f : Character) {n : ℕ} (hn : 0 < n) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (f (dots (side n a) (side n b) (side n c)) : ℝ) ≤
      8 * (n : ℝ) ^ (b * f.pX + a * f.pY + c * f.pZ) := by
  simp only [dots, Character.map_mul, NNReal.coe_mul]
  change f.dotXValue _ * f.dotYValue _ * f.dotZValue _ ≤ _
  rw [f.dotXValue_eq_rpow _ (side_pos hn b), f.dotYValue_eq_rpow _ (side_pos hn a),
    f.dotZValue_eq_rpow _ (side_pos hn c)]
  have hn₀ : 0 < (n : ℝ) := by positivity
  calc
    _ ≤ (2 * (n : ℝ) ^ (b * f.pX)) * (2 * (n : ℝ) ^ (a * f.pY)) *
        (2 * (n : ℝ) ^ (c * f.pZ)) := by
      gcongr
      · exact rounded_dot hn hb f.pX_nonneg f.pX_le_one
      · exact rounded_dot hn ha f.pY_nonneg f.pY_le_one
      · exact rounded_dot hn hc f.pZ_nonneg f.pZ_le_one
    _ = _ := by rw [Real.rpow_add hn₀, Real.rpow_add hn₀]; ring

theorem exponent_le_of_characters {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : ∀ f : Character, b * f.pX + a * f.pY + c * f.pZ ≤ s) :
    exponent Coeff a b c ≤ s := by
  by_contra! hlt
  obtain ⟨n, r, hn, hlo, hhi⟩ := price_gap hs hlt
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 < (r : ℝ) := (by positivity : 0 ≤ 8 * (n : ℝ) ^ s).trans_lt hlo
  have hne : (r : TensorClass) ≠ 0 := by
    intro he
    have he' := (rank_eq_zero_iff _).mpr he
    rw [rank_natCast] at he'
    exact hr.ne' (by exact_mod_cast he')
  let M := dots (side n a) (side n b) (side n c)
  have hp (g : TensorClass →+* NNReal) (hg : Monotone g) : g M < g (r : TensorClass) := by
    let f : Character := ⟨g, hg⟩
    rw [map_natCast]
    apply NNReal.coe_lt_coe.mp
    calc
      (g M : ℝ) ≤ 8 * (n : ℝ) ^ (b * f.pX + a * f.pY + c * f.pZ) :=
        price_dots f (by omega) ha hb hc
      _ ≤ 8 * (n : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (h f)) (by norm_num)
      _ < (r : ℝ) := hlo
  obtain ⟨C, hC⟩ := Spectrum.strictComparison
    (fun _ _ _ h => add_mono h le_rfl) (fun _ _ _ h => mul_mono le_rfl h)
    TensorClass.zero_le (fun _ => one_le_of_ne_zero) (fun A => ⟨rank A, le_rank_natCast A⟩) hne hp
  obtain ⟨p, hp', hsave⟩ := absorb_overhead (D := C) hn hr hhi
  have hR : RankLE Coeff ((side n a) ^ p) ((side n b) ^ p) ((side n c) ^ p) (r ^ p * C) := by
    apply rank_of_dots
    rw [dots_power, Nat.cast_mul, Nat.cast_pow, mul_comm]
    exact hC p
  exact lt_irrefl _ (exponent_lt_of_rank ha hb hc hp'
    (hR.cut (side_pow le_rfl p) (side_pow le_rfl p) (side_pow le_rfl p)) hsave)

theorem coeff_discrete
    (h : ∀ (f : Character) (A B C : ℕ), 0 < A → 0 < B → 0 < C →
      4 * (f.pX * B * C + f.pY * A * C + f.pZ * A * B) ≤ ((A : ℝ) + B + C) ^ 2) :
    DiscreteBound Coeff := by
  intro A B C hA hB hC
  apply exponent_le_of_characters (by positivity) (by positivity) (by positivity) (by positivity)
  intro f
  linarith only [h f B C A hB hC hA]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Upper Upper.TensorClass OAI.MatrixMultiplication.Foundation

theorem tag_nonneg (f : Character) {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {n : ℕ} (A : Fin n → Tensor Coeff X Y Z) (hp : 0 < f.pX) :
    (∑ i, (f (ofTensor (A i)) : ℝ) ^ (1 / f.pX)) ^ f.pX ≤
      (f (ofTensor (Separation.shared A)) : ℝ) := by
  induction n with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ n ih =>
    by_cases h : ∀ i, 0 < (f (ofTensor (A i)) : ℝ)
    · exact f.shared_tag_optimized_of_pos (Nat.succ_pos _) A h hp
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : (f (ofTensor (A i)) : ℝ) = 0 := le_antisymm hi (by positivity)
    rw [Fin.sum_univ_succAbove _ i, hi', Real.zero_rpow (by positivity), zero_add]
    apply (ih (fun j => A (i.succAbove j))).trans
    apply NNReal.coe_le_coe.mpr
    apply f.monotone'
    apply ofTensor_le
    let y (p : Fin n × Y) := (i.succAbove p.1, p.2)
    let z (p : Fin n × Z) := (i.succAbove p.1, p.2)
    have he : Tensor.pullback id y z (Separation.shared A) =
        Separation.shared (fun j => A (i.succAbove j)) := by
      funext p q r
      simp [Tensor.pullback, Separation.shared, y, z]
    rw [← he]
    exact CoefficientTensor.Restricts.pullback _ _ _ _

theorem meanTag (f : Character) {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {n : ℕ} (hn : 0 < n) (A : Fin n → Tensor Coeff X Y Z) :
    (n : ℝ) ^ f.pX * (∑ i, (f (ofTensor (A i)) : ℝ)) ≤
      n * (f (ofTensor (Separation.shared A)) : ℝ) := by
  rcases eq_or_lt_of_le f.pX_nonneg with hp | hp
  · rw [← hp, Real.rpow_zero, one_mul]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => NNReal.coe_le_coe.mpr
      (f.shared_branch_le A i))
  let v i := (f (ofTensor (A i)) : ℝ)
  have hv i : 0 ≤ v i := (f (ofTensor (A i))).coe_nonneg
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => hv i)
  have hpow : 0 ≤ ∑ i, v i ^ (1 / f.pX) := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hv i) _)
  have hq : 1 ≤ 1 / f.pX := (le_div_iff₀ hp).mpr (by simpa using f.pX_le_one)
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hq (fun i _ => hv i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hsum _) h hp.le
  rw [← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) hpow, ← Real.rpow_mul (by positivity),
    show (1 / f.pX - 1) * f.pX = 1 - f.pX by field_simp] at h'
  calc
    _ ≤ (n : ℝ) ^ f.pX * ((n : ℝ) ^ (1 - f.pX) * (∑ i, v i ^ (1 / f.pX)) ^ f.pX) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = (n : ℝ) * (∑ i, v i ^ (1 / f.pX)) ^ f.pX := by
      rw [← mul_assoc, ← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (tag_nonneg f A hp) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Upper Upper.TensorClass OAI.MatrixMultiplication.Foundation

theorem gibbs {n : ℕ} {q p : Fin n → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (hp : ∀ i, 0 ≤ p i)
    (hs' : ∑ i, p i ≤ 1) (hv : ∀ i, 0 < q i → 0 < p i) :
    ∑ i, q i * (Real.log (p i) - Real.log (q i)) ≤ 0 := by
  calc
    _ ≤ ∑ i, (p i - q i) := by
      apply Finset.sum_le_sum
      intro i _
      rcases eq_or_lt_of_le (hq i) with h | h
      · simp [← h, hp i]
      have he := Real.log_le_sub_one_of_pos (div_pos (hv i h) h)
      rw [Real.log_div (hv i h).ne' h.ne'] at he
      have := mul_le_mul_of_nonneg_left he h.le
      rw [mul_sub (q i) (_ / _), mul_div_cancel₀ _ h.ne', mul_one] at this
      exact this
    _ ≤ 0 := by rw [Finset.sum_sub_distrib, hs]; linarith

theorem entropy_log_card {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
    -(∑ i, q i * Real.log (q i)) ≤ Real.log n := by
  have he := gibbs (p := fun _ => (n : ℝ)⁻¹) hq hs (fun _ => by positivity)
    (by simp [hn.ne']) (fun _ _ => by positivity)
  simp only [Real.log_inv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] at he
  linarith

theorem logTag (f : Character) {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {n : ℕ} (A : Fin n → Tensor Coeff X Y Z) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (hv : ∀ i, 0 < q i → 0 < (f (ofTensor (A i)) : ℝ)) :
    0 < (f (ofTensor (Separation.shared A)) : ℝ) ∧
    ∑ i, q i * (Real.log (f (ofTensor (A i))) - f.pX * Real.log (q i)) ≤
      Real.log (f (ofTensor (Separation.shared A))) := by
  let v i := (f (ofTensor (A i)) : ℝ)
  let V := (f (ofTensor (Separation.shared A)) : ℝ)
  have hv₀ i : 0 ≤ v i := NNReal.coe_nonneg _
  have hb i : v i ≤ V := NNReal.coe_le_coe.mpr (f.shared_branch_le A i)
  have hV : 0 < V := by
    by_contra! h
    have h' i : q i ≤ 0 := le_of_not_gt fun hi => (hv i hi).not_ge ((hb i).trans h)
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h' i)
    linarith
  refine ⟨hV, ?_⟩
  change ∑ i, q i * (Real.log (v i) - f.pX * Real.log (q i)) ≤ Real.log V
  rcases eq_or_lt_of_le f.pX_nonneg with hd | hd
  · calc
      _ ≤ ∑ i, q i * Real.log V := by
        apply Finset.sum_le_sum
        intro i _
        rcases eq_or_lt_of_le (hq i) with h | h
        · simp [← h]
        rw [← hd, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (hv i h) (hb i)) h.le
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  let p i := (v i / V) ^ (1 / f.pX)
  have hp i : 0 ≤ p i := Real.rpow_nonneg (div_nonneg (hv₀ i) hV.le) _
  have hp' i (h : 0 < q i) : 0 < p i := Real.rpow_pos_of_pos (div_pos (hv i h) hV) _
  have hsum : ∑ i, p i ≤ 1 := by
    have h₀ : 0 ≤ ∑ i, (v i) ^ (1 / f.pX) :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hv₀ i) _
    have he := Real.rpow_le_rpow (Real.rpow_nonneg h₀ _) (tag_nonneg f A hd)
      (by positivity : 0 ≤ 1 / f.pX)
    rw [← Real.rpow_mul h₀, mul_one_div_cancel hd.ne', Real.rpow_one] at he
    simp only [p, Real.div_rpow (hv₀ _) hV.le, ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr he
  have hl := gibbs hq hs hp hsum hp'
  calc
    _ = ∑ i, (q i * Real.log V + f.pX * (q i * (Real.log (p i) - Real.log (q i)))) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases eq_or_lt_of_le (hq i) with h | h
      · simp [← h]
      have hi : 0 < v i := hv i h
      rw [show Real.log (p i) = 1 / f.pX * (Real.log (v i) - Real.log V) by
        unfold p; rw [Real.log_rpow (by positivity), Real.log_div hi.ne' hV.ne']]
      field_simp
      ring
    _ ≤ Real.log V := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, ← Finset.mul_sum]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd.le hl)

theorem uniformTag (f : Character) {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {n : ℕ} (A : Fin n → Tensor Coeff X Y Z) (s : Finset (Fin n)) (hs : s.Nonempty)
    {t : ℝ} (hv : ∀ i ∈ s, 0 < (f (ofTensor (A i)) : ℝ) ∧ t ≤ Real.log (f (ofTensor (A i)))) :
    0 < (f (ofTensor (Separation.shared A)) : ℝ) ∧
      t + f.pX * Real.log s.card ≤ Real.log (f (ofTensor (Separation.shared A))) := by
  classical
  let q i := if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hq (i) : 0 ≤ q i := by unfold q; positivity
  have hsum : ∑ i, q i = 1 := by simp [q, hs.card_pos.ne']
  have hpos {i} (h : 0 < q i) : i ∈ s := by by_contra hi; simp [q, hi] at h
  obtain ⟨hp, he⟩ := logTag f A q hq hsum (fun i h => (hv i (hpos h)).1)
  refine ⟨hp, le_trans ?_ he⟩
  have heq : t + f.pX * Real.log s.card = ∑ i, q i * (t + f.pX * Real.log s.card) := by
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [heq]
  apply Finset.sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (hq i) with h | h
  · rw [← h, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ h.le
  have hi := hpos h
  simp only [q, ite_eq_left hi, Real.log_inv]
  linarith [(hv i hi).2]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Upper Upper.TensorClass OAI.MatrixMultiplication.Foundation

variable {X Y Z X' Y' Z' : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']

theorem scaled_pullback (T : Tensor Coeff X Y Z) (a : X' → X) (b : Y' → Y) (c : Z' → Z)
    (α : X' → Coeff) (β : Y' → Coeff) (γ : Z' → Coeff) :
    ofTensor (fun x y z => α x * β y * γ z * T (a x) (b y) (c z)) ≤ ofTensor T := by
  classical
  apply ofTensor_le
  obtain ⟨A, B, C, he⟩ := CoefficientTensor.Restricts.pullback T a b c
  refine ⟨fun x i => α x * A x i, fun y j => β y * B y j, fun z k => γ z * C z k, ?_⟩
  rw [Separation.restrict_scaled, ← he]
  rfl

private theorem read_label (T : Tensor Coeff X Y Z) (f : Character) {n : ℕ} (hn : 0 < n)
    (a : Y → Fin n) (b : Z → Fin n) (h : ∀ x y z, T x y z ≠ 0 → a y = b z)
    (A : Fin n → Tensor Coeff X Y Z)
    (hA : ∀ i x y z, A i x y z = if a y = i then T x y z else 0) :
    (n : ℝ) ^ f.pX * ∑ i, (f (ofTensor (A i)) : ℝ) ≤ n * (f (ofTensor T) : ℝ) := by
  classical
  have he := scaled_pullback T id (Prod.snd : Fin n × Y → Y) (Prod.snd : Fin n × Z → Z)
    (fun _ => 1) (fun y => if a y.2 = y.1 then 1 else 0) (fun z => if b z.2 = z.1 then 1 else 0)
  have hs : ofTensor (Separation.shared A) ≤ ofTensor T := by
    convert he using 1
    congr 1
    funext x y z
    simp only [Separation.shared, hA, id_eq]
    by_cases hz : T x y.2 z.2 = 0
    · simp [hz]
    rw [← h _ _ _ hz]
    grind
  exact (meanTag f hn A).trans (mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.mpr (f.monotone' hs)) (by positivity))

abbrev Table (F : Type*) (i j k : ℕ) := Fin i → Fin j → Fin k → F
variable {i j k n : ℕ}

def coeff (w : Table Coeff i j k) : Tensor Coeff (Pos i k) (Pos k j) (Pos i j) :=
  fun x y z => if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then w x.1 y.2 x.2 else 0

def price (f : Character) (w : Table Coeff i j k) : ℝ := f (ofTensor (coeff w))

def byRow (a : Fin i → Fin n) (w : Table Coeff i j k) (d : Fin n) : Table Coeff i j k :=
  fun x y z => if a x = d then w x y z else 0

def byCol (a : Fin j → Fin n) (w : Table Coeff i j k) (d : Fin n) : Table Coeff i j k :=
  fun x y z => if a y = d then w x y z else 0

def byKey (a : Fin k → Fin n) (w : Table Coeff i j k) (d : Fin n) : Table Coeff i j k :=
  fun x y z => if a z = d then w x y z else 0

theorem read_col (f : Character) (w : Table Coeff i j k) (a : Fin j → Fin n) (hn : 0 < n) :
    (n : ℝ) ^ f.pX * ∑ t, price f (byCol a w t) ≤ n * price f w := by
  apply read_label (coeff w) f hn (fun y => a y.2) (fun z => a z.2) _
    (fun t => coeff (byCol a w t)) <;> intros <;> grind [coeff, byCol]

theorem read_row (f : Character) (w : Table Coeff i j k) (a : Fin i → Fin n) (hn : 0 < n) :
    (n : ℝ) ^ f.pY * ∑ t, price f (byRow a w t) ≤ n * price f w := by
  let T (w : Table Coeff i j k) := CoefficientTensor.swapXY (coeff w)
  have he (w : Table Coeff i j k) : (f.permuted 1 (ofTensor (T w)) : ℝ) = price f w := rfl
  have h := read_label (T w) (f.permuted 1) hn (fun x => a x.1) (fun z => a z.1)
    (by intros; unfold T at *; grind [coeff, CoefficientTensor.swapXY])
    (fun t => T (byRow a w t)) (by intros; unfold T at *; grind [coeff, byRow, CoefficientTensor.swapXY])
  simpa only [he, show (f.permuted 1).pX = f.pY by rw [f.permuted_pX]; rfl] using h

theorem read_key (f : Character) (w : Table Coeff i j k) (a : Fin k → Fin n) (hn : 0 < n) :
    (n : ℝ) ^ f.pZ * ∑ t, price f (byKey a w t) ≤ n * price f w := by
  let T (w : Table Coeff i j k) := CoefficientTensor.swapXY (CoefficientTensor.swapYZ (coeff w))
  have he (w : Table Coeff i j k) : (f.permuted 4 (ofTensor (T w)) : ℝ) = price f w := rfl
  have h := read_label (T w) (f.permuted 4) hn (fun x => a x.2) (fun y => a y.1)
    (by intros; unfold T at *; grind [coeff, CoefficientTensor.swapXY, CoefficientTensor.swapYZ])
    (fun t => T (byKey a w t))
    (by intros; unfold T at *; grind [coeff, byKey, CoefficientTensor.swapXY, CoefficientTensor.swapYZ])
  simpa only [he, show (f.permuted 4).pX = f.pZ by rw [f.permuted_pX]; rfl] using h

theorem price_rank (f : Character) {w : Table Coeff i j k} {r : ℕ}
    (h : WeightedRankLE w r) : price f w ≤ r := by
  have hr : Tensor.RankAtMost (coeff w) r := by
    obtain ⟨a, b, c, he⟩ := h
    exact ⟨a, b, c, funext fun x => funext fun y => funext fun z => (he x y z).symm⟩
  have he := f.le_rank (ofTensor (coeff w))
  rw [rank_ofTensor] at he
  exact_mod_cast he.trans (Nat.cast_le.mpr ((CoefficientTensor.rank_le_iff _ _).mpr hr))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Upper Upper.TensorClass OAI.MatrixMultiplication.Foundation

variable {i j k : ℕ}

theorem diagonal_price (f : Character) (w : Table Coeff i j k) (S : Finset (Cell i j k))
    (hs : ∀ t ∈ S, w t.1 t.2.1 t.2.2 ≠ 0)
    (ha : ∀ t ∈ S, ∀ x, w x t.2.1 t.2.2 ≠ 0 → x = t.1)
    (hb : ∀ t ∈ S, ∀ y, w t.1 y t.2.2 ≠ 0 → y = t.2.1)
    (hc : ∀ t ∈ S, ∀ z, w t.1 t.2.1 z ≠ 0 → z = t.2.2) :
    (S.card : ℝ) ≤ price f w := by
  classical
  let T : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let a l := (T l).val.1
  let b l := (T l).val.2.1
  let c l := (T l).val.2.2
  have hinj (x y : Fin S.card) (h₁ : a x = a y) (h₂ : b x = b y) (h₃ : c x = c y) : x = y :=
    T.injective (Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃)))
  have he : (fun x y z => (w (a x) (b x) (c x))⁻¹ * 1 * 1 *
      coeff w (a x, c x) (c y, b y) (a z, b z)) = CoefficientTensor.natTensor S.card := by
    funext x y z
    simp only [coeff, CoefficientTensor.natTensor, mul_one]
    by_cases h : x = y ∧ x = z
    · obtain ⟨rfl, rfl⟩ := h
      simp [show w (a x) (b x) (c x) ≠ 0 from hs _ (T x).property]
    rw [ite_eq_right h]
    split_ifs with hh
    · have hz : w (a x) (b y) (c x) = 0 := by
        by_contra h'
        have hh₁ : a x = a y := ha _ (T y).property _ (by rw [hh.2.1] at h'; exact h')
        have hh₂ : b y = b x := hb _ (T x).property _ h'
        have hh₃ : c x = c z := hc _ (T z).property _ (by rw [hh.1, hh.2.2] at h'; exact h')
        exact h ⟨hinj x y hh₁ hh₂.symm hh.2.1, hinj x z hh.1 (hh₂.symm.trans hh.2.2) hh₃⟩
      rw [hz, mul_zero]
    · rw [mul_zero]
  have h := scaled_pullback (coeff w) (fun x => (a x, c x)) (fun y => (c y, b y))
    (fun z => (a z, b z)) (fun x => (w (a x) (b x) (c x))⁻¹) (fun _ => 1) (fun _ => 1)
  rw [he, ← natCast_eq_ofTensor_natTensor] at h
  have hr := f.monotone' h
  change f.toHom (S.card : TensorClass) ≤ _ at hr
  rw [map_natCast] at hr
  exact_mod_cast hr

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Upper Upper.TensorClass Finset

variable {i j k I J K : ℕ}
    (a : Fin i → Fin I) (b : Fin j → Fin J) (c : Fin k → Fin K) (w : Table Coeff i j k)

private def key (t : Cell i j k) : Cell I J K := (a t.1, b t.2.1, c t.2.2)

private def bucket (t : Cell I J K) := byKey c (byCol b (byRow a w t.1) t.2.1) t.2.2

private theorem bucket_iff (s : Cell I J K) (x y z) :
    bucket a b c w s x y z ≠ 0 ↔ (x, y, z) ∈ support w ∧ key a b c (x, y, z) = s := by
  simp only [bucket, byKey, byCol, byRow, key, support, mem_filter, mem_univ, true_and, Prod.ext_iff]
  grind

private theorem read_all (f : Character) (hI : 0 < I) (hJ : 0 < J) (hK : 0 < K) :
    (I : ℝ) ^ f.pY * (J : ℝ) ^ f.pX * (K : ℝ) ^ f.pZ * (∑ s, price f (bucket a b c w s)) ≤
      (I : ℝ) * J * K * price f w := by
  have h₁ := read_row f w a hI
  have h₂ := sum_le_sum (s := univ) (fun t _ => read_col f (byRow a w t) b hJ)
  have h₃ := sum_le_sum (s := univ) fun s _ =>
    sum_le_sum (s := univ) fun t _ => read_key f (byCol b (byRow a w s) t) c hK
  simp only [← mul_sum] at h₂ h₃
  simp only [Fintype.sum_prod_type, bucket]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (J : ℝ) * K),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (I : ℝ) ^ f.pY * K),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (I : ℝ) ^ f.pY * (J : ℝ) ^ f.pX)]

private theorem isolate (f : Character) (V : Finset (Cell i j k)) (hs : V ⊆ support w)
    (ha : ∀ t ∈ V, ∀ x ∈ rows (support w) t, a x = a t.1 → x = t.1)
    (hb : ∀ t ∈ V, ∀ y ∈ cols (support w) t, b y = b t.2.1 → y = t.2.1)
    (hc : ∀ t ∈ V, ∀ z ∈ inner (support w) t, c z = c t.2.2 → z = t.2.2) :
    (V.card : ℝ) ≤ ∑ s, price f (bucket a b c w s) := by
  classical
  let W s := V.filter (fun t => key a b c t = s)
  have hh (s) : ((W s).card : ℝ) ≤ price f (bucket a b c w s) := by
    apply diagonal_price
    · intro t ht
      exact (bucket_iff _ _ _ _ _ _ _ _).mpr ⟨hs (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
    · intro t ht x hx
      obtain ⟨ht, he⟩ := mem_filter.mp ht
      obtain ⟨hx, hx'⟩ := (bucket_iff _ _ _ _ _ _ _ _).mp hx
      exact ha t ht x (mem_filter.mpr ⟨mem_univ _, hx⟩) (congrArg Prod.fst (hx'.trans he.symm))
    · intro t ht y hy
      obtain ⟨ht, he⟩ := mem_filter.mp ht
      obtain ⟨hy, hy'⟩ := (bucket_iff _ _ _ _ _ _ _ _).mp hy
      exact hb t ht y (mem_filter.mpr ⟨mem_univ _, hy⟩) (congrArg (fun u => u.2.1) (hy'.trans he.symm))
    · intro t ht z hz
      obtain ⟨ht, he⟩ := mem_filter.mp ht
      obtain ⟨hz, hz'⟩ := (bucket_iff _ _ _ _ _ _ _ _).mp hz
      exact hc t ht z (mem_filter.mpr ⟨mem_univ _, hz⟩) (congrArg (fun u => u.2.2) (hz'.trans he.symm))
  have he : ∑ s, (W s).card = V.card := by
    simpa [W] using sum_fiberwise V (key a b c) (fun _ => (1 : ℕ))
  rw [← he, Nat.cast_sum]
  exact sum_le_sum fun s _ => hh s

theorem colored {r : ℕ} (hr : WeightedRankLE w r) (f : Character)
    (U : Finset (Cell i j k)) (hu : U ⊆ support w) (hI : 0 < I) (hJ : 0 < J) (hK : 0 < K)
    (h₁ : ∀ t ∈ U, (rows (support w) t).card ≤ I)
    (h₂ : ∀ t ∈ U, (cols (support w) t).card ≤ J)
    (h₃ : ∀ t ∈ U, (inner (support w) t).card ≤ K) :
    (I : ℝ) ^ f.pY * (J : ℝ) ^ f.pX * (K : ℝ) ^ f.pZ * U.card ≤ 432 * (I : ℝ) * J * K * r := by
  obtain ⟨a, b, c, V, hv, hv', ha, hb, hc⟩ := color (support w) U hI hJ hK h₁ h₂ h₃
  have he := read_all a b c w f (by positivity) (by positivity) (by positivity)
  have hl := isolate a b c w f V (hv.trans hu) ha hb hc
  have hV : (U.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hv'
  have hbound (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : (n : ℝ) ^ x ≤ (6 * n : ℕ) ^ x :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : n ≤ 6 * n)) hx
  have hs : (I : ℝ) ^ f.pY * (J : ℝ) ^ f.pX * (K : ℝ) ^ f.pZ * V.card ≤
      (6 * I : ℕ) * (6 * J : ℕ) * (6 * K : ℕ) * (r : ℝ) := by
    refine (le_trans ?_ he).trans ?_
    · exact mul_le_mul (mul_le_mul (mul_le_mul (hbound I _ f.pY_nonneg) (hbound J _ f.pX_nonneg)
        (by positivity) (by positivity)) (hbound K _ f.pZ_nonneg) (by positivity) (by positivity))
        hl (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_left (price_rank f hr) (by positivity)
  push_cast at hs
  linarith only [hs, mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (I : ℝ) ^ f.pY * (J : ℝ) ^ f.pX * (K : ℝ) ^ f.pZ)]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Upper Upper.TensorClass OAI.MatrixMultiplication.Foundation

variable {i j k : ℕ} (w : Fin i → Fin j → Fin k → Coeff)

def leaf (a : Fin i) (b : Fin j) (c : Fin k) : Tensor Coeff Unit Unit Unit :=
  fun _ _ _ => w a b c

def inner (b : Fin j) (a : Fin i) :=
  CoefficientTensor.swapYZ (CoefficientTensor.swapXY (Upper.Separation.shared (leaf w a b)))

def rows (b : Fin j) := CoefficientTensor.swapXY (Upper.Separation.shared (inner w b))

def allRows := Upper.Separation.shared (rows w)

theorem price_le_rank (f : Character) {r : ℕ} (h : WeightedRankLE w r) :
    (f (ofTensor (allRows w)) : ℝ) ≤ r := by
  have hr : Tensor.RankAtMost (allRows w) r := by
    obtain ⟨a, b, c, he⟩ := h
    refine ⟨fun l x => a l (x.1, x.2.1), fun l y => b l (y.2.1, y.1),
      fun l z => c l (z.2.1, z.1), ?_⟩
    funext x y z
    simp only [Tensor.rankOne]
    rw [he]
    simp only [allRows, rows, inner, leaf, Upper.Separation.shared, CoefficientTensor.swapXY,
      CoefficientTensor.swapYZ]
    grind
  have hb := f.le_rank (ofTensor (allRows w))
  rw [rank_ofTensor] at hb
  exact_mod_cast hb.trans (Nat.cast_le.mpr ((CoefficientTensor.rank_le_iff _ _).mpr hr))

private theorem combine (f : Character) {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {n : ℕ} (hn : 0 < n) (A : Fin n → Tensor Coeff X Y Z) (m : Fin n → ℕ)
    {p q : ℝ} (hq : 0 ≤ q) (h : ∀ i, (m i : ℝ) * p ≤ q * (f (ofTensor (A i)) : ℝ)) :
    (∑ i, m i : ℕ) * (p * (n : ℝ) ^ f.pX) ≤ (q * n) * (f (ofTensor (Upper.Separation.shared A)) : ℝ) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum] at he
  have ht := mul_le_mul_of_nonneg_left (meanTag f hn A) hq
  linarith only [ht, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n : ℝ) ^ f.pX)]

private theorem density_price (f : Character) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    supportSize w * ((j : ℝ) ^ f.pX * (i : ℝ) ^ f.pY * (k : ℝ) ^ f.pZ) ≤
      (i : ℝ) * j * k * (f (ofTensor (allRows w)) : ℝ) := by
  classical
  let bit (b : Fin j) (a : Fin i) (c : Fin k) := if w a b c = 0 then 0 else 1
  have hleaf (b : Fin j) (a : Fin i) (c : Fin k) :
      (bit b a c : ℝ) * 1 ≤ 1 * (f.permuted 5 (ofTensor (leaf w a b c)) : ℝ) := by
    unfold bit
    split_ifs with h
    · simp
    · have he : leaf w a b c ≠ 0 := fun he => h (congrFun (congrFun (congrFun he ()) ()) ())
      simpa only [Nat.cast_one, one_mul] using
        (show (1 : ℝ) ≤ f.permuted 5 (ofTensor (leaf w a b c)) by
          exact_mod_cast (f.permuted 5).one_le_of_tensor_ne_zero _ he)
  have hk' (b : Fin j) (a : Fin i) :
      (∑ c, bit b a c : ℕ) * (k : ℝ) ^ f.pZ ≤ k * (f.permuted 1 (ofTensor (inner w b a)) : ℝ) := by
    have he := combine (f.permuted 5) hk (leaf w a b) (bit b a) (by norm_num) (hleaf b a)
    rw [show (f.permuted 5).pX = f.pZ by rw [f.permuted_pX]; rfl, one_mul, one_mul] at he
    exact he
  have hi' (b : Fin j) :
      (∑ a, ∑ c, bit b a c : ℕ) * ((k : ℝ) ^ f.pZ * (i : ℝ) ^ f.pY) ≤
        ((k : ℝ) * i) * (f (ofTensor (rows w b)) : ℝ) := by
    have he := combine (f.permuted 1) hi (inner w b) (fun a => ∑ c, bit b a c)
      (by positivity) (hk' b)
    rw [show (f.permuted 1).pX = f.pY by rw [f.permuted_pX]; rfl] at he
    exact he
  have he := combine f hj (rows w) (fun b => ∑ a, ∑ c, bit b a c) (by positivity) hi'
  change supportSize w * ((k : ℝ) ^ f.pZ * (i : ℝ) ^ f.pY * (j : ℝ) ^ f.pX) ≤
    (k : ℝ) * i * j * (f (ofTensor (allRows w)) : ℝ) at he
  linarith only [he]

private theorem size_le : supportSize w ≤ i * j * k := by
  classical
  unfold supportSize
  calc
    _ ≤ ∑ _ : Fin j, ∑ _ : Fin i, ∑ _ : Fin k, (1 : ℕ) := by
      gcongr
      split <;> omega
    _ = _ := by simp [mul_comm, mul_left_comm]

private theorem size_zero (h : WeightedRankLE w 0) : supportSize w = 0 := by
  obtain ⟨a, b, c, h⟩ := h
  have hz (x y z) : w x y z = 0 := by simpa using (h (x, z) (z, y) (x, y)).symm
  simp [supportSize, hz]

theorem coeff_density : DensityBound Coeff := by
  intro i j k r hi hj hk w hr
  rcases eq_or_lt_of_le (Nat.zero_le (supportSize w)) with h | h
  · rw [← h, Nat.cast_zero, zero_mul]
    positivity
  have hsize : 0 < (supportSize w : ℝ) := by exact_mod_cast h
  have hr' : 1 ≤ r := Nat.pos_of_ne_zero fun he => h.ne' (size_zero w (he ▸ hr))
  let s := (i : ℝ) * j * k * r / supportSize w
  have hs : 1 ≤ s := (one_le_div hsize).2 (by
    exact_mod_cast (size_le w).trans (Nat.le_mul_of_pos_right _ hr'))
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast hi
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hL : exponent Coeff (Real.log i) (Real.log j) (Real.log k) ≤ Real.log s := by
    apply exponent_le_of_characters (Real.log_nonneg hi') (Real.log_nonneg hj')
      (Real.log_nonneg hk') (Real.log_nonneg hs)
    intro f
    apply (Real.le_log_iff_exp_le (by positivity)).2
    rw [Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos (by positivity),
      ← Real.rpow_def_of_pos (by positivity), ← Real.rpow_def_of_pos (by positivity)]
    apply (le_div_iff₀ hsize).mpr
    rw [mul_comm]
    exact (density_price w f hi hj hk).trans
      (mul_le_mul_of_nonneg_left (price_le_rank w f hr) (by positivity))
  rw [mul_comm]
  apply (le_div_iff₀ hsize).mp
  exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le hs)).mp hL

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Upper Upper.TensorClass

variable {i j k r : ℕ} (u : Finset (Pos i j))

private def column (b : Fin j) := Finset.univ.filter fun a : Fin i => (a, b) ∈ u

private theorem sum_column : ∑ b, (column u b).card = u.card := by
  classical
  simp only [column, Finset.card_filter]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun p : Pos i j => if p ∈ u then 1 else 0)]
  simp

private def prob (b : Fin j) := (column u b).card / (u.card : ℝ)
private def width := ∑ b, prob u b * Real.log (column u b).card

private theorem prob_nonneg (b) : 0 ≤ prob u b := by unfold prob; positivity

private theorem prob_sum (hu : u.Nonempty) : ∑ b, prob u b = 1 := by
  simp only [prob, ← Finset.sum_div, ← Nat.cast_sum, sum_column]
  exact div_self (by exact_mod_cast hu.card_pos.ne')

private theorem column_pos {b} (h : 0 < prob u b) : (column u b).Nonempty := by
  by_contra! he
  simp [prob, he] at h

private theorem entropy_eq (hu : u.Nonempty) :
    -(∑ b, prob u b * Real.log (prob u b)) = Real.log u.card - width u := by
  have he (b) : prob u b * Real.log (prob u b) =
      prob u b * Real.log (column u b).card - prob u b * Real.log u.card := by
    rcases eq_or_lt_of_le (prob_nonneg u b) with hb | hb
    · simp [← hb]
    have hc := (column_pos u hb).card_pos
    have hd := hu.card_pos
    unfold prob
    rw [Real.log_div (by positivity) (by positivity), mul_sub]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, prob_sum u hu, one_mul, neg_sub]
  rfl

private theorem width_bounds (hu : u.Nonempty) (hj : 0 < j) :
    0 ≤ width u ∧ width u ≤ Real.log i ∧ 0 ≤ Real.log u.card - width u ∧
      Real.log u.card - width u ≤ Real.log j := by
  have hq := prob_nonneg u
  have hs := prob_sum u hu
  have hw₀ : 0 ≤ width u := by
    apply Finset.sum_nonneg
    intro b _
    rcases eq_or_lt_of_le (hq b) with h | h
    · simp [← h]
    exact mul_nonneg h.le (Real.log_nonneg (by exact_mod_cast (column_pos u h).card_pos))
  have hw : width u ≤ Real.log i := by
    calc
      _ ≤ ∑ b, prob u b * Real.log i := by
        apply Finset.sum_le_sum
        intro b _
        rcases eq_or_lt_of_le (hq b) with h | h
        · simp [← h]
        apply mul_le_mul_of_nonneg_left _ h.le
        refine Real.log_le_log (by exact_mod_cast (column_pos u h).card_pos) ?_
        exact_mod_cast (show (column u b).card ≤ i by simpa using (column u b).card_le_univ)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  rw [← entropy_eq u hu]
  refine ⟨hw₀, hw, neg_nonneg.mpr (Finset.sum_nonpos ?_), entropy_log_card hj _ hq hs⟩
  intro b _
  have he : prob u b ≤ 1 := hs ▸ Finset.single_le_sum (fun a _ => hq a) (Finset.mem_univ b)
  exact mul_nonpos_of_nonneg_of_nonpos (hq b) (Real.log_nonpos (hq b) he)

variable {w : Fin i → Fin j → Fin k → Coeff}

private theorem row_price (f : Character) (hk : 0 < k)
    (hw : ∀ x y z, w x y z ≠ 0 ↔ (x, y) ∈ u) {b : Fin j} (hb : 0 < prob u b) :
    0 < (f (ofTensor (rows w b)) : ℝ) ∧
    f.pZ * Real.log k + f.pY * Real.log (column u b).card ≤ Real.log (f (ofTensor (rows w b))) := by
  have hf (a : Fin i) (ha : a ∈ column u b) :
      0 < (f.permuted 1 (ofTensor (inner w b a)) : ℝ) ∧
      f.pZ * Real.log k ≤ Real.log (f.permuted 1 (ofTensor (inner w b a))) := by
    have hl (c : Fin k) (_ : c ∈ Finset.univ) :
        0 < (f.permuted 5 (ofTensor (leaf w a b c)) : ℝ) ∧
        0 ≤ Real.log (f.permuted 5 (ofTensor (leaf w a b c))) := by
      have hh : w a b c ≠ 0 := (hw a b c).2 (Finset.mem_filter.mp ha).2
      have hn : leaf w a b c ≠ 0 := fun he => hh (congrFun (congrFun (congrFun he ()) ()) ())
      have he : (1 : ℝ) ≤ f.permuted 5 (ofTensor (leaf w a b c)) := by
        exact_mod_cast (f.permuted 5).one_le_of_tensor_ne_zero _ hn
      exact ⟨zero_lt_one.trans_le he, Real.log_nonneg he⟩
    have he := uniformTag (f.permuted 5) (leaf w a b) Finset.univ
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩ hl
    rw [show (f.permuted 5).pX = f.pZ by rw [f.permuted_pX]; rfl,
      Finset.card_univ, Fintype.card_fin, zero_add] at he
    exact he
  have he := uniformTag (f.permuted 1) (inner w b) _ (column_pos u hb) hf
  rw [show (f.permuted 1).pX = f.pY by rw [f.permuted_pX]; rfl] at he
  exact he

private theorem cell_price (f : Character) (hk : 0 < k) (hu : u.Nonempty)
    (hw : ∀ x y z, w x y z ≠ 0 ↔ (x, y) ∈ u) (hr : WeightedRankLE w r) :
    (Real.log u.card - width u) * f.pX + width u * f.pY + Real.log k * f.pZ ≤ Real.log r := by
  have hb {b : Fin j} := row_price u f hk hw (b := b)
  obtain ⟨hp, he⟩ := logTag f (rows w) (prob u) (prob_nonneg u) (prob_sum u hu)
    (fun b h => (hb h).1)
  refine le_trans ?_ (he.trans (Real.log_le_log hp (price_le_rank w f hr)))
  rw [← entropy_eq u hu]
  calc
    _ = ∑ b, (prob u b * Real.log (prob u b) * (-f.pX) +
        prob u b * Real.log (column u b).card * f.pY + prob u b * (Real.log k * f.pZ)) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, prob_sum u hu, width]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      rcases eq_or_lt_of_le (prob_nonneg u b) with h | h
      · simp [← h]
      linarith only [mul_le_mul_of_nonneg_left (hb h).2 h.le]

private theorem balance {F : Type} [Field F] {a b c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : min a b ≤ t) (ht' : t ≤ max a b) :
    exponent F t (a + b - t) c ≤ exponent F a b c := by
  have h₁ : 0 ≤ t := (le_min ha hb).trans ht
  have h₂ : 0 ≤ a + b - t := by linarith [max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)]
  obtain ⟨x, y, z, hp, he⟩ := (support F).attains h₁ h₂ hc
  have hab := (support F).bound ha hb hc hp
  have hba := (support F).bound hb ha hc hp
  rw [transpose F hb ha hc] at hba
  rw [← he]
  unfold load at *
  rcases le_total y z with h | h
  · rcases min_le_iff.mp ht with h' | h' <;>
      linarith only [hab, hba, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  · rcases le_max_iff.mp ht' with h' | h' <;>
      linarith only [hab, hba, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

theorem coeff_cells : CellBound Coeff := by
  intro i j k r hi hj hk w u hu hw hr
  have hr' : 0 < r := by
    by_contra! hn
    have he : r = 0 := by omega
    subst r
    obtain ⟨_, _, _, h⟩ := hr
    obtain ⟨⟨a, b⟩, hab⟩ := hu
    let c : Fin k := ⟨0, hk⟩
    apply (hw a b c).mpr hab
    simpa using (h (a, c) (c, b) (a, b)).symm
  let a := width u
  let b := Real.log u.card - a
  have he : a + b = Real.log u.card := by unfold b; ring
  obtain ⟨ha, ha', hb, hb'⟩ := width_bounds u hu hj
  have hc : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hs : exponent Coeff a b (Real.log k) ≤ Real.log r :=
    exponent_le_of_characters ha hb hc (Real.log_nonneg (by exact_mod_cast hr'))
      (fun f => cell_price u f hk hu hw hr)
  have ht : min a b ≤ short i j u.card :=
    le_min (le_min ((min_le_left _ _).trans ha') ((min_le_right _ _).trans hb'))
      (by linarith [min_le_left a b, min_le_right a b])
  have ht' : short i j u.card ≤ max a b :=
    (min_le_right _ _).trans (by linarith [le_max_left a b, le_max_right a b])
  have hh := balance (F := Coeff) (a := a) (b := b) ha hb hc ht ht'
  rw [he] at hh
  exact (Real.le_log_iff_exp_le (by positivity)).mp (hh.trans hs)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Upper Upper.TensorClass

private theorem character_exists : Nonempty Character := by
  obtain ⟨f, hf, _⟩ := Spectrum.extension
    (fun _ _ _ h => add_mono h le_rfl) (fun _ _ _ h => mul_mono le_rfl h)
    TensorClass.zero_le (fun _ => one_le_of_ne_zero) (fun A => ⟨rank A, le_rank_natCast A⟩)
    (Nat.castRingHom TensorClass) (Nat.castRingHom NNReal)
    (fun m n h => Nat.cast_le.mpr ((natCast_le_natCast_iff m n).mp h))
  exact ⟨⟨f, hf⟩⟩

theorem coeff_degrees : DegreeBound Coeff := by
  intro i j k I J K r hI hJ hK w U hu h₁ h₂ h₃ hr
  rcases U.card.eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, zero_mul]; positivity
  have hU : 0 < (U.card : ℝ) := by positivity
  let b := 432 * (I : ℝ) * J * K * r / U.card
  have hb (f : Character) :
      Real.exp (Real.log J * f.pX + Real.log I * f.pY + Real.log K * f.pZ) ≤ b := by
    apply (le_div_iff₀ hU).mpr
    rw [Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos (by positivity),
      ← Real.rpow_def_of_pos (by positivity), ← Real.rpow_def_of_pos (by positivity),
      mul_comm ((J : ℝ) ^ f.pX)]
    exact colored w hr f U hu hI hJ hK h₁ h₂ h₃
  have hl {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  obtain ⟨f⟩ := character_exists
  have hpos : 1 ≤ b := le_trans (Real.one_le_exp (add_nonneg (add_nonneg
    (mul_nonneg (hl hJ) f.pX_nonneg) (mul_nonneg (hl hI) f.pY_nonneg))
    (mul_nonneg (hl hK) f.pZ_nonneg))) (hb f)
  have hp := zero_lt_one.trans_le hpos
  have he := exponent_le_of_characters (hl hI) (hl hJ) (hl hK) (Real.log_nonneg hpos)
    (fun f => (Real.le_log_iff_exp_le hp).mpr (hb f))
  rw [mul_comm]
  exact (le_div_iff₀ hU).mp ((Real.le_log_iff_exp_le hp).mp he)

theorem degrees_of_closed (h : ∀ (K : Type) [Field K] [IsAlgClosed K], DegreeBound K)
    (F : Type*) [Field F] : DegreeBound F := by
  intro i j k I J K r hI hJ hK w U hu h₁ h₂ h₃ hr
  obtain ⟨L, _, φ, v, hv, he⟩ := small_witness hr
  let _ : Algebra L F := φ.toAlgebra
  let ψ := algebraMap L (AlgebraicClosure L)
  have hs : support (fun x y z => ψ (v x y z)) = support w := by
    rw [← he]
    ext t
    simp [support]
  rw [← hs] at hu h₁ h₂ h₃
  have he := h (AlgebraicClosure L) i j k I J K r hI hJ hK _ U hu h₁ h₂ h₃ (hv.map ψ)
  have hl {n : ℕ} (hn : 0 < n) := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n : ℝ))
  rw [exponent_extension L F (hl hI) (hl hJ) (hl hK)]
  rwa [exponent_extension L (AlgebraicClosure L) (hl hI) (hl hJ) (hl hK)] at he

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion
open scoped Classical

abbrev Tree : ℕ → Type → Type
  | 0, X => X
  | j + 1, X => Tree j (Block X)

instance treeFinite : (j : ℕ) → (X : Type) → [Fintype X] → Fintype (Tree j X)
  | 0, _, h => h
  | j + 1, X, _ => treeFinite j (Block X)

instance treeNonempty : (j : ℕ) → (X : Type) → [Nonempty X] → Nonempty (Tree j X)
  | 0, _, h => h
  | j + 1, X, _ => treeNonempty j (Block X)

variable {X Y F : Type} [Field F]

def treeOrder : (j : ℕ) → {X : Type} → Order X → Order (Tree j X)
  | 0, _, o => o
  | j + 1, _, o => treeOrder j o.block

def action : (j : ℕ) → {X : Type} → Matrix X X F → Matrix (Tree j X) (Tree j X) F
  | 0, _, A => A
  | j + 1, _, A => action j (matPower (fun _ : Fin 100 => A))

theorem action_mul [Fintype X] (j : ℕ) (A B : Matrix X X F) :
    action j (A * B) = action j A * action j B := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    simp only [action]
    rw [matPower_mul, ih]

theorem tree_mono (j : ℕ) {p o : Order X} (h : ∀ x y, p.rel x y → o.rel x y) (x y : Tree j X)
    (he : (treeOrder j p).rel x y) : (treeOrder j o).rel x y := by
  induction j generalizing X with
  | zero => exact h x y he
  | succ j ih => exact ih (p := p.block) (o := o.block) (fun _ _ e i => h _ _ (e i)) x y he

theorem tree_focus [Fintype X] (j : ℕ) (o : Order X) {K : ℝ} (h : Focus o.grade K) :
    Focus (treeOrder j o).grade (10 ^ j * K) := by
  induction j generalizing X K with
  | zero => simpa [treeOrder] using h
  | succ j ih =>
    rw [pow_succ, mul_assoc]
    exact ih o.block h.block

theorem card_tree [Fintype X] (j : ℕ) : Fintype.card (Tree j X) = Fintype.card X ^ (100 ^ j) := by
  induction j generalizing X with
  | zero => simp [Tree]
  | succ j ih =>
    change Fintype.card (Tree j (Block X)) = _
    rw [ih, Fintype.card_fun, Fintype.card_fin, ← pow_mul, pow_succ']

def mismatch (x y : X) : ℝ := if x = y then 0 else 1

def next (c : X → X → ℝ) (x y : Block X) := mismatch x y + ∑ i, c (x i) (y i)

def fee : (j : ℕ) → {X : Type} → (X → X → ℝ) → Tree j X → Tree j X → ℝ
  | 0, _, c => c
  | j + 1, _, c => fee j (next c)

theorem fee_refl (j : ℕ) {c : X → X → ℝ} (h : ∀ x, c x x = 0) (x : Tree j X) :
    fee j c x x = 0 := by
  induction j generalizing X with
  | zero => exact h x
  | succ j ih => exact ih (c := next c) (by intro y; simp [next, mismatch, h]) x

theorem fee_nonneg (j : ℕ) {c : X → X → ℝ} (h : ∀ x y, 0 ≤ c x y) (x y : Tree j X) :
    0 ≤ fee j c x y := by
  induction j generalizing X with
  | zero => exact h x y
  | succ j ih =>
    apply ih (c := next c) _ x y
    intro u v
    exact add_nonneg (by unfold mismatch; positivity) (sum_nonneg (fun _ _ => h _ _))

theorem mismatch_triangle (x y z : X) : mismatch x z ≤ mismatch x y + mismatch y z := by
  unfold mismatch
  grind

theorem fee_triangle (j : ℕ) {c : X → X → ℝ} (h : ∀ x y z, c x z ≤ c x y + c y z)
    (x y z : Tree j X) : fee j c x z ≤ fee j c x y + fee j c y z := by
  induction j generalizing X with
  | zero => exact h _ _ _
  | succ j ih =>
    apply ih (c := next c) _ x y z
    intro u v w
    have hh := sum_le_sum (s := univ) fun i _ => h (u i) (v i) (w i)
    rw [sum_add_distrib] at hh
    unfold next
    linarith only [hh, mismatch_triangle u v w]

theorem mismatch_grade (o : Order X) {x y : X} (hr : o.rel x y) :
    mismatch x y ≤ (o.grade y : ℝ) - o.grade x := by
  unfold mismatch
  split_ifs with h
  · simp [h]
  have he : (o.grade x : ℝ) + 1 ≤ o.grade y := by exact_mod_cast o.inc hr h
  linarith

private theorem fee_grade (j : ℕ) (o : Order X) (d e : X → X → ℝ)
    (h : ∀ x y, o.rel x y → d x y ≤ e x y + ((o.grade y : ℝ) - o.grade x))
    (x y : Tree j X) (hr : (treeOrder j o).rel x y) :
    fee j d x y ≤ fee j e x y + (((treeOrder j o).grade y : ℝ) - (treeOrder j o).grade x) := by
  induction j generalizing X with
  | zero => exact h _ _ hr
  | succ j ih =>
    apply ih o.block (next d) (next e) _ x y hr
    intro u v h'
    have hh := sum_le_sum (s := univ) fun i _ => h (u i) (v i) (h' i)
    rw [sum_add_distrib, sum_sub_distrib] at hh
    simp only [next, Order.block, blockGrade, Nat.cast_sum]
    linarith only [hh]

theorem refine_fee (j : ℕ) (o : Order X) (x y : Tree j (Block X))
    (hr : (treeOrder j o.block).rel x y) :
    fee (j + 1) (@mismatch X) x y ≤ fee j (@mismatch (Block X)) x y +
      (((treeOrder j o.block).grade y : ℝ) - (treeOrder j o.block).grade x) := by
  apply fee_grade j o.block (next mismatch) mismatch _ x y hr
  intro u v h
  simp only [next, Order.block, blockGrade, Nat.cast_sum, ← sum_sub_distrib]
  exact add_le_add_right (sum_le_sum (fun i _ => mismatch_grade o (h i))) _

abbrev Word (m j : ℕ) (X : Type) := Fin m → Tree j X

def bits (m j : ℕ) := m * 100 ^ j

theorem card_word [Fintype X] (m j : ℕ) : Fintype.card (Word m j X) = Fintype.card X ^ bits m j := by
  rw [Fintype.card_fun, Fintype.card_fin, card_tree, ← pow_mul, mul_comm, bits]

def edits (m j : ℕ) (X : Type) (x y : Word m j X) := ∑ i, fee j (@mismatch X) (x i) (y i)

theorem edits_refl (m j : ℕ) (X : Type) (x : Word m j X) : edits m j X x x = 0 :=
  sum_eq_zero fun _ _ => fee_refl _ (fun _ => by simp [mismatch]) _

theorem edits_triangle (m j : ℕ) (X : Type) (x y z : Word m j X) :
    edits m j X x z ≤ edits m j X x y + edits m j X y z := by
  unfold edits; rw [← sum_add_distrib]
  exact sum_le_sum (fun _ _ => fee_triangle _ mismatch_triangle _ _ _)

def run (m j : ℕ) (A : Matrix X X F) : Matrix (Word m j X) (Word m j X) F :=
  matPower (fun _ => action j A)

theorem run_mul [Fintype X] (m j : ℕ) (A B : Matrix X X F) :
    run m j (A * B) = run m j A * run m j B := by
  unfold run; rw [action_mul, matPower_mul]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Real
open scoped Classical

variable {X : Type} [Fintype X]

private def Mass (c : X → X → ℝ) : Prop := ∀ x, ∑ y, exp (-100 * c x y) ≤ 2

private theorem Mass.parallel {c : X → X → ℝ} (h : Mass c) {m : ℕ} (x : Fin m → X) :
    ∑ y : Fin m → X, exp (-100*∑ i, c (x i) (y i)) ≤ 2 ^ m := by
  simp_rw [mul_sum, exp_sum]
  rw [← Fintype.prod_sum (fun i t => exp (-100 * c (x i) t))]
  simpa using prod_le_prod₀ (s := univ) (fun i _ => by positivity) (fun i _ => h (x i))

private theorem Mass.block {c : X → X → ℝ} (h : Mass c) (hr : ∀ x, c x x = 0) : Mass (next c) := by
  intro x
  have he : (2 : ℝ) ^ 100 ≤ exp 100 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show (2 : ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 100
    simpa only [← exp_nat_mul, Nat.cast_ofNat, mul_one] using hh
  calc
    _ ≤ ∑ y : Block X, ((if x = y then 1 else 0) + exp (-100) * exp (-100*∑ i, c (x i) (y i))) := by
      apply sum_le_sum
      intro y _
      unfold next mismatch
      by_cases hy : x = y
      · subst y; simp [hr, (exp_pos _).le]
      · simp [hy, mul_add, exp_add]
    _ ≤ 1 + exp (-100) * 2 ^ 100 := by
      rw [sum_add_distrib, ← mul_sum, Fintype.sum_ite_eq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (h.parallel x) (exp_nonneg _)) _
    _ ≤ 2 := by
      rw [exp_neg]
      linarith [(inv_mul_le_one₀ (exp_pos 100)).mpr he]

private theorem Mass.tree {c : X → X → ℝ} (h : Mass c) (hr : ∀ x, c x x = 0) (j : ℕ) :
    Mass (fee j c) := by
  induction j generalizing X with
  | zero => exact h
  | succ j ih => exact ih (h.block hr) (fun x => by simp [next, mismatch, hr])

theorem edits_mass (m j : ℕ) (x : Word m j Bool) :
    ∑ y, exp (-100 * edits m j Bool x y) ≤ 2 ^ m := by
  have h : Mass (@mismatch Bool) := by
    intro x
    simpa using sum_le_sum (s := univ) (fun y _ => show exp (-100 * mismatch x y) ≤ 1 from
      exp_le_one_iff.mpr (by unfold mismatch; split <;> norm_num))
  exact (h.tree (fun _ => by simp [mismatch]) j).parallel x

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Prices.Motion Finset
open scoped Classical

variable {X Y F : Type} [Field F]

private def liftPair : (j : ℕ) → {X Y : Type} → (X → X → Y) → Tree j X → Tree j X → Tree j Y
  | 0, _, _, f => f
  | j + 1, _, _, f => liftPair j (fun x y i => f (x i) (y i))

def paired (m j : ℕ) (x : Word m j Bool × Word m j Bool) : Word m j (Col 1) :=
  fun i => liftPair j (fun a b => ![a, b]) (x.1 i) (x.2 i)

private theorem pair_cost (j : ℕ) (f : X → X → Y) (d : X → X → ℝ) (e : Y → Y → ℝ)
    (h : ∀ a b x y, f a b = f x y → a = x)
    (hle : ∀ a b x y, d a x ≤ e (f a b) (f x y)) (a b x y : Tree j X) :
    fee j d a x ≤ fee j e (liftPair j f a b) (liftPair j f x y) := by
  induction j generalizing X Y with
  | zero => exact hle _ _ _ _
  | succ j ih =>
    let g (u v : Block X) : Block Y := fun i => f (u i) (v i)
    have hg (u v r s : Block X) (he : g u v = g r s) : u = r :=
      funext fun i => h _ _ _ _ (congrFun he i)
    apply ih g (next d) (next e) hg _ a b x y
    intro u v r s
    apply add_le_add _ (sum_le_sum (fun i _ => hle (u i) (v i) (r i) (s i)))
    change mismatch u r ≤ mismatch (g u v) (g r s)
    by_cases he : g u v = g r s
    · rw [he, hg _ _ _ _ he]; simp [mismatch]
    · simp only [mismatch, ite_eq_right he]; split <;> norm_num

theorem paired_cost (m j : ℕ) (x y : Word m j Bool × Word m j Bool) :
    edits m j Bool x.1 y.1 ≤ edits m j (Col 1) (paired m j x) (paired m j y) := by
  have h (a b x y : Bool) (he : ![a, b] = ![x, y]) : a = x := congrFun he 0
  have hle (a b x y : Bool) : mismatch a x ≤ mismatch ![a, b] ![x, y] := by
    unfold mismatch
    split_ifs with h₁ h₂ <;> grind
  exact sum_le_sum (fun _ _ => pair_cost j _ _ _ h hle _ _ _ _)

private theorem pair_swap (j : ℕ) (f : X → X → Y) (A : Matrix Y Y F)
    (h : ∀ a b x y, A (f a b) (f x y) = if a = y ∧ b = x then 1 else 0)
    (a b x y : Tree j X) :
    action j A (liftPair j f a b) (liftPair j f x y) = if a = y ∧ b = x then 1 else 0 := by
  induction j generalizing X Y with
  | zero => exact h _ _ _ _
  | succ j ih =>
    let g (a b : Block X) : Block Y := fun i => f (a i) (b i)
    apply ih g (matPower (fun _ : Fin 100 => A)) _ a b x y
    intro a b x y
    simp only [matPower, g, h, Fintype.prod_ite_zero, prod_const_one, forall_and, ← funext_iff]
    split_ifs <;> rfl

theorem paired_swap (m j : ℕ) (x y : Word m j Bool × Word m j Bool) :
    run m j (exchange F Bool (1 : Fin 2)) (paired m j x) (paired m j y) =
      if x = (y.2, y.1) then 1 else 0 := by
  have h (a b x y : Bool) :
      exchange F Bool (1 : Fin 2) ![a, b] ![x, y] = if a = y ∧ b = x then 1 else 0 := by
    simp [exchange, swap, funext_iff, Fin.forall_fin_succ, eq_comm, and_comm]
  have he := pair_swap j (fun a b : Bool => ![a, b]) (exchange F Bool (1 : Fin 2))
    (by intro a b x y; rw [h]; split_ifs <;> rfl)
  simp only [run, matPower, paired, he, Fintype.prod_ite_zero, prod_const_one,
    forall_and, ← funext_iff, Prod.ext_iff]

theorem run_diagonal (m j : ℕ) (A : Matrix X X F) (h : ∀ x y, A x y ≠ 0 → x = y)
    (x y : Word m j X) (he : run m j A x y ≠ 0) : x = y := by
  induction j generalizing X with
  | zero =>
    change (∏ i, A (x i) (y i)) ≠ 0 at he
    exact funext fun i => h _ _ (prod_ne_zero_iff.mp he i (mem_univ _))
  | succ j ih =>
    apply ih (matPower (fun _ : Fin 100 => A)) _ x y he
    exact fun _ _ he => funext fun i => h _ _ (prod_ne_zero_iff.mp he i (mem_univ _))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion
open scoped Classical

variable {X F : Type} [Field F] [Fintype X]

theorem trim {A B : Matrix X X F} {b : ℝ} (h : Low (A - B) b) (S : Finset X) :
    ∃ C, Low (A - C) (b + 2 * S.card) ∧ ∀ x y, C x y ≠ 0 → x ∉ S ∧ y ∉ S ∧ B x y ≠ 0 := by
  let P := Matrix.diagonal (fun x : X => if x ∈ S then (1 : F) else 0)
  let Q := Matrix.diagonal (fun x : X => if x ∈ S then (0 : F) else 1)
  have hq : P = 1 - Q := by
    ext x y
    by_cases he : x = y
    · subst y; by_cases hx : x ∈ S <;> simp [P, Q, hx]
    · simp [P, Q, he]
  refine ⟨Q * B * Q, ?_, ?_⟩
  · have hp : Low P S.card := diag_low S
    rw [show A - Q * B * Q = (A - B) + (P * B + Q * B * P) by rw [hq, sub_mul, mul_sub, one_mul, mul_one]; abel,
      two_mul]
    exact h.add ((hp.right B).add (hp.left _))
  · intro x y hxy
    simpa [Q, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, ite_mul, and_comm, and_left_comm]
      using hxy

def Plan (j : ℕ) (o : Order X) (A : Matrix X X F) (K : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (t : ℝ), 0 < t →
    ∃ B : Matrix (Word m j X) (Word m j X) F,
      Low (run m j A - B) (C * Fintype.card (Word m j X) * Real.exp (-t ^ 2 * bits m j)) ∧
      ∀ x y, B x y ≠ 0 →
        (∀ i, (treeOrder j o).rel (x i) (y i)) ∧ edits m j X x y ≤ K * t * bits m j

variable {j : ℕ} {o p : Order X} {A B : Matrix X X F} {K L : ℝ}

theorem Plan.of_order (h : Plan j o A K) (hp : ∀ x y, o.rel x y → p.rel x y) :
    Plan j p A K := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun m t ht => ?_⟩
  obtain ⟨P, hP, hs⟩ := h m t ht
  refine ⟨P, hP, fun x y he => ?_⟩
  exact ⟨fun i => tree_mono _ hp _ _ ((hs x y he).1 i), (hs x y he).2⟩

theorem Plan.mul (h : Plan j o A K) (h' : Plan j o B L) : Plan j o (A * B) (K + L) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C + D, add_nonneg hC hD, fun m t ht => ?_⟩
  obtain ⟨P, hP, hs⟩ := h m t ht
  obtain ⟨Q, hQ, hs'⟩ := h' m t ht
  refine ⟨P * Q, ?_, fun x y he => ?_⟩
  · rw [run_mul, add_mul, add_mul]
    exact approx_mul hP hQ
  · obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero he
    obtain ⟨hr, hd⟩ := hs x z (left_ne_zero_of_mul hz)
    obtain ⟨hr', hd'⟩ := hs' z y (right_ne_zero_of_mul hz)
    refine ⟨fun i => (treeOrder j o).trans (hr i) (hr' i), ?_⟩
    rw [add_mul, add_mul]
    exact (edits_triangle _ _ _ x z y).trans (add_le_add hd hd')

theorem Focus.test (h : Focus o.grade K) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (t : ℝ), 0 < t →
      ∃ S : Finset (Word m j X), (S.card : ℝ) ≤
        C * Fintype.card (Word m j X) * Real.exp (-t ^ 2 * bits m j) ∧
      ∀ x ∉ S, ∀ y ∉ S, height (treeOrder j o).grade y - height (treeOrder j o).grade x ≤
        K * t * bits m j := by
  obtain ⟨C, hC, h⟩ := tree_focus j o h
  refine ⟨C, hC, fun m t ht => ?_⟩
  obtain ⟨S, hS, hs⟩ := h (Fin m) (10 ^ j * t) (by positivity)
  have hb : (bits m j : ℝ) = m * ((10 : ℝ) ^ j) ^ 2 := by
    rw [bits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  simp only [Fintype.card_fin] at hS hs
  refine ⟨S, ?_, fun x hx y hy => (hs x hx y hy).trans_eq ?_⟩
  · rw [hb, show -t ^ 2 * (m * ((10 : ℝ) ^ j) ^ 2) = -(10 ^ j * t) ^ 2 * m by ring]
    exact hS
  · rw [hb]; ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion
open scoped Classical

variable {X F : Type} [Field F] [Fintype X] {o : Order X} {A : Matrix X X F} {K L : ℝ}

private theorem base (h : o.Unitriangular A) (hk : Focus o.grade K) (hK : 0 ≤ K) :
    Plan 0 o A (4 * K) := by
  obtain ⟨C, hC, hF⟩ := hk.test 0
  refine ⟨2 * C, by positivity, fun m t ht => ?_⟩
  obtain ⟨S, hS, hs⟩ := hF m t ht
  have hp : Low (run m 0 A - run m 0 A) 0 := by rw [sub_self]; exact Low.zero
  obtain ⟨P, hP, hp⟩ := trim hp S
  refine ⟨P, hP.mono (by linarith only [hS]), fun x y he => ?_⟩
  obtain ⟨hx, hy, hxy⟩ := hp x y he
  change (∏ i, A (x i) (y i)) ≠ 0 at hxy
  have hr i : o.rel (x i) (y i) := h.2 _ _ (prod_ne_zero_iff.mp hxy i (mem_univ _))
  refine ⟨hr, ?_⟩
  have hd := sum_le_sum (s := univ) fun i _ => mismatch_grade o (hr i)
  rw [sum_sub_distrib] at hd
  exact (hd.trans (hs x hx y hy)).trans (by gcongr; linarith)

private theorem refine_plan {j : ℕ} (hk : Focus o.grade K) (hL : L ≤ 30 * K)
    (hp : Plan j o.block (matPower (fun _ : Fin 100 => A)) L) : Plan (j + 1) o A (4 * K) := by
  obtain ⟨C, hC, hF⟩ := hk.test (j + 1)
  obtain ⟨D, hD, hP⟩ := hp
  refine ⟨D + 2 * C, by positivity, fun m t ht => ?_⟩
  have hb : (bits m (j + 1) : ℝ) = 100 * (bits m j : ℝ) := by
    simp only [bits, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
  obtain ⟨S, hS, hs⟩ := hF m t ht
  obtain ⟨P, hP, hp⟩ := hP m (10 * t) (by positivity)
  have he : -(10 * t) ^ 2 * bits m j = -t ^ 2 * bits m (j + 1) := by rw [hb]; ring
  rw [he] at hP
  change Low (run m (j + 1) A - P)
    (D * Fintype.card (Word m (j + 1) X) * Real.exp (-t ^ 2 * bits m (j + 1))) at hP
  obtain ⟨Q, hQ, hq⟩ := trim hP S
  refine ⟨Q, hQ.mono (by linarith only [hS]), fun x y he => ?_⟩
  obtain ⟨hx, hy, hxy⟩ := hq x y he
  obtain ⟨hr, hd⟩ := hp x y hxy
  refine ⟨hr, ?_⟩
  have hu := sum_le_sum (s := univ) fun i _ => refine_fee j o (x i) (y i) (hr i)
  rw [sum_add_distrib, sum_sub_distrib] at hu
  have hg := hs x hx y hy
  have hcost : L * (10 * t) * bits m j ≤ 3 * K * t * bits m (j + 1) := by
    rw [hb]
    linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ t * bits m j)]
  exact (hu.trans (add_le_add (hd.trans hcost) hg)).trans_eq (by ring)

theorem elimination [Nonempty X] (j : ℕ) (h : o.Unitriangular A) (hk : Focus o.grade K)
    (hK : 4 ≤ K) : Plan j o A (4 * K) := by
  induction j generalizing X K with
  | zero => exact base h hk (by linarith)
  | succ j ih =>
    obtain ⟨P, Q, R, hP, hQ, hR, he⟩ := Order.factor (o.block_unit h)
    have hb (a : ℕ) : Focus (o.block.outer a).grade 4 :=
      binary_focus _ fun x => by unfold Order.outer; dsimp; split <;> omega
    have hm : Focus o.block.middle.grade ((10 * K + 4) / 2) := hk.block.half
    have h₁ : Plan j o.block P (4 * 4) := (ih hP (hb 1) le_rfl).of_order fun _ _ h => h.1
    have h₂ : Plan j o.block Q (4 * ((10 * K + 4) / 2)) :=
      (ih hQ hm (by linarith)).of_order fun _ _ h => h.1
    have h₃ : Plan j o.block R (4 * 4) := (ih hR (hb 0) le_rfl).of_order fun _ _ h => h.1
    exact refine_plan hk (by linarith) (he.symm ▸ (h₁.mul h₂).mul h₃)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Prices.Motion Finset
open scoped Classical

private def shearOrder (b : Bool) : Order (Col 1) where
  rel x y := x = y ∨ x 0 = b ∧ y 0 ≠ b
  grade x := if x 0 = b then 0 else 1
  refl _ := Or.inl rfl
  trans h k := by grind
  inc h he := by obtain ⟨hx, hy⟩ := h.resolve_left he; simp [hx, hy]

variable {F : Type} [Field F]

private theorem triangular (b : Bool) (v : F) :
    (shearOrder b).Unitriangular (shear (1 : Fin 2) b v) := by
  have h (x : Col 1) (hx : starts 1 b x) : swap 1 x 0 ≠ b := by simpa [swap] using hx.2
  constructor
  · intro x
    by_cases hx : starts 1 b x
    · have he : x ≠ swap 1 x := fun he => h x hx ((congrFun he.symm 0).trans hx.1)
      simp [shear, hx, he]
    · simp [shear, hx]
  · intro x y he
    by_cases hxy : x = y
    · exact Or.inl hxy
    have hh : starts 1 b x ∧ y = swap 1 x := by
      by_contra h'
      by_cases hx : starts 1 b x
      · have hy : y ≠ swap 1 x := fun e => h' ⟨hx, e⟩
        simp [shear, hx, hy, Ne.symm hxy] at he
      · simp [shear, hx, Ne.symm hxy] at he
    exact Or.inr ⟨hh.1.1, hh.2 ▸ h x hh.1⟩

private theorem shear_plan (j : ℕ) (b : Bool) (v : F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (t : ℝ), 0 < t →
      Within (edits m j (Col 1)) (run m j (shear (1 : Fin 2) b v))
        (C * Fintype.card (Word m j (Col 1)) * Real.exp (-t ^ 2 * bits m j)) (16 * t * bits m j) := by
  have hu : Focus (shearOrder b).grade 4 :=
    binary_focus _ fun x => by unfold shearOrder; dsimp; split <;> omega
  obtain ⟨C, hC, h⟩ := elimination j (triangular b v) hu le_rfl
  refine ⟨C, hC, fun m t ht => ?_⟩
  obtain ⟨B, hB, hp⟩ := h m t ht
  refine ⟨B, hB, fun x y h => ?_⟩
  simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using (hp x y h).2

theorem swap_bound (F : Type) [Field F] (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, SwapBound F (Word m j Bool) (edits m j Bool) (bits m j) C := by
  obtain ⟨C, hC, h⟩ := shear_plan j false (1 : F)
  obtain ⟨D, hD, h'⟩ := shear_plan j true (-1 : F)
  refine ⟨2 * C + D, by positivity, fun m t ht => ?_⟩
  have hd : Within (edits m j (Col 1)) (run m j (signs F (1 : Fin 2))) 0 0 := by
    apply Within.exact
    intro x y he
    have hh : x = y := run_diagonal m j _ (by
      intro u v hu
      by_contra hne
      simp [signs, hne] at hu) x y he
    rw [hh, edits_refl]
  have hs := h m t ht
  have hs' := h' m t ht
  have tri := edits_triangle m j (Col 1)
  have he := hs.mul (hs'.mul (hs.mul hd tri) tri) tri
  rw [← run_mul, ← run_mul, ← run_mul, ← exchange_shears] at he
  have hcard : (Fintype.card (Word m j (Col 1)) : ℝ) = (Fintype.card (Word m j Bool) : ℝ) ^ 2 := by
    rw [card_word, card_word]
    simp only [Col, Fintype.card_fun, Fintype.card_fin, Nat.reduceAdd, Nat.cast_pow]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hm : (run m j (exchange F Bool (1 : Fin 2))).submatrix (paired m j) (paired m j) =
      swapMatrix F (Word m j Bool) := by
    ext x y
    simp only [Matrix.submatrix_apply, paired_swap, swapMatrix]
    split_ifs <;> rfl
  obtain ⟨B, hB, hp⟩ := he.pull (paired m j)
  rw [hm, hcard] at hB
  refine ⟨B, hB.mono (by linarith), fun x y hxy => (paired_cost m j x y).trans ?_⟩
  linarith only [hp x y hxy]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion Interior Real
open scoped Classical

variable {F W : Type} [Field F] [Fintype W]

private theorem volume {n : ℕ} [NeZero n] (d : W → W → ℝ) {V p : ℝ}
    (hV : 1 ≤ V) (hm : ∀ x, ∑ y, exp (-100 * d x y) ≤ V)
    {M : Matrix (Fin n → W) (Fin n → W) F}
    (h : ∀ x y, M x y ≠ 0 → ∑ i ∈ univ.erase 0, d (x i) (y i) ≤ p) :
    Rows M (Fintype.card W * V ^ n * exp (100 * p)) := by
  intro x
  let S : Finset (Fin n → W) := {y | M x y ≠ 0}
  let f (i : Fin n) (z : W) := if i = 0 then 1 else exp (-100 * d (x i) z)
  have hf i z : 0 ≤ f i z := by unfold f; split <;> positivity
  have hl (y) (hy : y ∈ S) : exp (-(100 * p)) ≤ ∏ i, f i (y i) := by
    rw [← prod_erase_mul _ _ (mem_univ 0), show f 0 (y 0) = 1 by simp [f], mul_one]
    have he : ∏ i ∈ univ.erase 0, f i (y i) = exp (-100*∑ i ∈ univ.erase 0, d (x i) (y i)) := by
      rw [mul_sum, exp_sum]
      exact prod_congr rfl (fun i hi => ite_eq_right (mem_erase.mp hi).1)
    rw [he, exp_le_exp]
    linarith [h x y (mem_filter.mp hy).2]
  have hr : ∏ i ∈ univ.erase (0 : Fin n), (∑ y, f i y) ≤ V ^ n := by
    apply le_trans (b := ∏ _i ∈ univ.erase (0 : Fin n), V)
    · apply prod_le_prod₀ (fun i _ => sum_nonneg fun y _ => hf i y)
      intro i hi
      simpa only [f, ite_eq_right (mem_erase.mp hi).1] using hm (x i)
    · rw [prod_const]
      exact pow_le_pow_right₀ hV (by simp)
  have hh : (S.card : ℝ) * exp (-(100 * p)) ≤ Fintype.card W * V ^ n := calc
    _ = ∑ _y ∈ S, exp (-(100 * p)) := by simp
    _ ≤ ∑ y ∈ S, ∏ i, f i (y i) := sum_le_sum hl
    _ ≤ ∑ y : Fin n → W, ∏ i, f i (y i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => prod_nonneg (fun i _ => hf _ _))
    _ ≤ _ := by
      rw [← Fintype.prod_sum, ← mul_prod_erase _ _ (mem_univ 0)]
      rw [show ∑ y, f 0 y = (Fintype.card W : ℝ) by simp [f]]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
  rwa [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hh

def coefficient : ℝ := 100000 / log 2

theorem one_le_coefficient : 1 ≤ coefficient := by
  rw [coefficient, le_div_iff₀ (log_pos (by norm_num))]
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem binary_power (k : ℕ) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (h : ∀ m, SwapBound F (Word m k Bool) (edits m k Bool) (bits m k) C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (m : ℕ) (M : Matrix (Word m k Bool) (Word m k Bool) F), ∃ N,
      Low (matPower (fun _ : Fin (2 ^ k) => M) - N) (H * ((2 : ℝ) ^ bits m k) ^ ((2 : ℝ) ^ k - 2 * η ^ 2)) ∧
      Rows N (((2 : ℝ) ^ bits m k) ^ (2 + coefficient * η * Real.sqrt ((2 : ℝ) ^ k))) := by
  obtain ⟨H, hH, hf⟩ := fold k hC (mul_pos (by norm_num : (0 : ℝ) < 2) hη)
  refine ⟨H, hH, fun m M => ?_⟩
  let b := bits m k
  let R := (2 : ℝ) ^ b
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨N, hN, hcost⟩ := hf F _ _ b (edits_refl _ _ _) (edits_triangle _ _ _) (h m) M
  have hcard : (Fintype.card (Word m k Bool) : ℝ) = R := by rw [card_word]; simp [R, b]
  have hs := volume (edits m k Bool) (one_le_pow₀ (by norm_num)) (edits_mass _ _) hcost
  rw [hcard] at hN hs
  have he (x : ℝ) : R ^ x = exp (b * log 2 * x) := by rw [rpow_def_of_pos hR, show log R = b * log 2 from log_pow _ _]
  refine ⟨N, hN.mono ?_, hs.mono ?_⟩
  · change _ ≤ H * R ^ ((2 : ℝ) ^ k - 2 * η ^ 2)
    have hu : exp (-(2 * η) ^ 2 * b) ≤ R ^ (-(2 * η ^ 2)) := by
      rw [he, exp_le_exp]
      have hlog : log 2 ≤ 2 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ 2 * η ^ 2 * b by positivity)]
    rw [sub_eq_add_neg, rpow_add hR, show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by norm_cast, rpow_natCast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · change _ ≤ R ^ (2 + coefficient * η * Real.sqrt ((2 : ℝ) ^ k))
    have hn : ((2 : ℝ) ^ m) ^ (2 ^ k : ℕ) ≤ R := by
      rw [← pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left (by norm_num : 2 ≤ 100) _)
    rw [rpow_add hR, rpow_two, pow_two, he]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hn hR.le) _ (by positivity) (by positivity)
    apply le_of_eq
    congr 1
    unfold coefficient
    field_simp
    ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion Interior Filter
open scoped Classical

variable {F W : Type} [Field F] [Fintype W]

private theorem restrict_power (n d : ℕ) (hd : 0 < d) (hd' : d ≤ Fintype.card W)
    {r p : ℝ} (h : ∀ M : Matrix W W F, ∃ N, Low (matPower (fun _ : Fin n => M) - N) r ∧ Rows N p)
    (B : Matrix (Fin d) (Fin d) F) : ∃ A, Low (matPower (fun _ : Fin n => B) - A) r ∧ Rows A p := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let e : Fin d ↪ W := (Fin.castLEEmb hd').trans (Fintype.equivFin W).symm.toEmbedding
  let f (x : Fin n → Fin d) := e ∘ x
  have hf : Function.Injective f := fun _ _ he => funext fun i => e.injective (congrFun he i)
  let M := B.submatrix (Function.invFun e) (Function.invFun e)
  have he (x) := Function.leftInverse_invFun e.injective x
  obtain ⟨N, hr, hp⟩ := h M
  refine ⟨N.submatrix f f, ?_, fun x => ?_⟩
  · convert low_pull hr f using 1
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, M, f, matPower, Function.comp_apply, he]
  · apply le_trans _ (hp (f x))
    apply Nat.cast_le.mpr
    rw [← card_image_of_injective _ hf]
    apply card_le_card
    rintro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩

private theorem upper_size (k d : ℕ) (hd : 1 ≤ d) : ∃ m : ℕ, d ≤ Fintype.card (Word m k Bool) ∧
    (2 : ℝ) ^ bits m k ≤ (2 : ℝ) ^ (100 ^ k : ℕ) * d := by
  let b := (2 : ℝ) ^ (100 ^ k : ℕ)
  have hb : 1 < b := one_lt_pow₀ (by norm_num) (by positivity)
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near (by exact_mod_cast hd : 1 ≤ (d : ℝ)) hb
  have he (m : ℕ) : (2 : ℝ) ^ bits m k = b ^ m := by rw [bits, mul_comm, pow_mul]
  refine ⟨j + 1, ?_, ?_⟩
  · rw [card_word, Fintype.card_bool]
    rw [← he] at hhi
    exact_mod_cast hhi.le
  · rw [he, pow_succ']
    exact mul_le_mul_of_nonneg_left hlo (by positivity)

private theorem absorb (k : ℕ) {H a b : ℝ} (hH : 0 ≤ H) (ha : 0 ≤ a) (hb : a < b) :
    ∀ᶠ d : ℕ in atTop, ∀ R : ℝ, 0 ≤ R → R ≤ (2 : ℝ) ^ (100 ^ k : ℕ) * d → H * R ^ a ≤ (d : ℝ) ^ b := by
  let U := (2 : ℝ) ^ (100 ^ k : ℕ)
  have hg := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hg.eventually_ge_atTop (H * U ^ a)] with d hd hh R hR hR'
  calc
    _ ≤ H * (U * d) ^ a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR hR' ha) hH
    _ = (H * U ^ a) * (d : ℝ) ^ a := by rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    _ ≤ (d : ℝ) ^ (b - a) * (d : ℝ) ^ a := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

theorem of_swap (h : ∀ (F : Type) [Field F] (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ m : ℕ, SwapBound F (Word m k Bool) (edits m k Bool) (bits m k) C) : Folds coefficient := by
  intro F _ k η hη he
  obtain ⟨C, hC, hs⟩ := h F k
  obtain ⟨H, hH, hh⟩ := binary_power k hC hη hs
  let p := coefficient * η * Real.sqrt ((2 : ℝ) ^ k)
  have hp : 0 ≤ p := by have := one_le_coefficient; unfold p; positivity
  have hr := absorb k hH (show 0 ≤ (2 : ℝ) ^ k - 2 * η ^ 2 by linarith)
    (show (2 : ℝ) ^ k - 2 * η ^ 2 < (2 : ℝ) ^ k - η ^ 2 by nlinarith)
  have hm := absorb k zero_le_one (show 0 ≤ 2 + p by linarith) (show 2 + p < 3 + p by linarith)
  filter_upwards [eventually_ge_atTop 1, hr, hm] with d hd h₁ h₂ B
  obtain ⟨m, hlo, hhi⟩ := upper_size k d hd
  obtain ⟨A, ha, hb⟩ := restrict_power _ _ (by omega) hlo (hh m) B
  exact ⟨A, ha.mono (h₁ _ (by positivity) hhi), hb.mono (by simpa only [one_mul] using h₂ _ (by positivity) hhi)⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Upper Spectral

variable {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

private theorem restricts {A : (OAI.MatrixMultiplication.Foundation.Tensor) Coeff X Y Z} {B : (OAI.MatrixMultiplication.Foundation.Tensor) Coeff U V W}
    (h : CoefficientTensor.Restricts A B) : (triple A).Restricts (triple B) := by
  obtain ⟨a, b, c, rfl⟩ := h
  exact restricts_triple _ _ a b c fun _ _ _ => rfl

private def interp : TensorClass → Tensor Coeff Site :=
  Quotient.lift (fun A : TensorRep => Tensor.ofRaw (triple A.coeff))
    (fun _ _ h => Tensor.ofRaw_eq ⟨restricts h.1, restricts h.2⟩)

private theorem interp_tensor (T : (OAI.MatrixMultiplication.Foundation.Tensor) Coeff X Y Z) :
    interp (TensorClass.ofTensor T) = Tensor.ofRaw (triple T) :=
  Tensor.ofRaw_eq ⟨restricts (TensorRep.ofTensor_restricts T), restricts (TensorRep.restricts_ofTensor T)⟩

private theorem read_mul (A B : Raw Coeff Site) :
    read (A * B) = OAI.MatrixMultiplication.Foundation.Tensor.product (read A) (read B) := by
  funext x y z
  rw [read, Raw.coeff_mul]
  unfold OAI.MatrixMultiplication.Foundation.Tensor.product read
  congr 2 <;> funext s <;> rcases s with _ | (_ | _) <;> rfl

private theorem read_add (A B : Raw Coeff Site) :
    read (A + B) = CoefficientTensor.blockSum (read A) (read B) := by
  funext x y z
  rw [read_apply]
  change (∑ i : A.term ⊕ B.term, (A + B).factor i (some false) x *
    (A + B).factor i (some true) y * (A + B).factor i none z) = _
  have h₁ (l : A.term) s (u : A.leg s ⊕ B.leg s) :
      (A + B).factor (.inl l) s u = Sum.elim (A.factor l s) (fun _ => 0) u := rfl
  have h₂ (l : B.term) s (u : A.leg s ⊕ B.leg s) :
      (A + B).factor (.inr l) s u = Sum.elim (fun _ => 0) (B.factor l s) u := rfl
  rw [Fintype.sum_sum_type]
  change A.leg (some false) ⊕ B.leg (some false) at x
  change A.leg (some true) ⊕ B.leg (some true) at y
  change A.leg none ⊕ B.leg none at z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [h₁, h₂, CoefficientTensor.blockSum, read_apply]

def interpret : TensorClass →+* Tensor Coeff Site where
  toFun := interp
  map_zero' := by
    change interp (TensorClass.ofTensor TensorClass.emptyTensor) = 0
    rw [interp_tensor, Tensor.ofRaw_eq_zero]
    exact fun x => Empty.elim (x none)
  map_one' := by
    change interp (TensorClass.ofTensor TensorClass.unitTensor) = Tensor.ofRaw 1
    rw [interp_tensor, ← triple_read (1 : Raw Coeff Site)]
    have he : read (1 : Raw Coeff Site) = TensorClass.unitTensor := by
      funext x y z
      change (∑ _ : Unit, ∏ _ : Site, (1 : Coeff)) = 1
      simp
    rw [he]
  map_mul' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    change interp (TensorClass.ofTensor (OAI.MatrixMultiplication.Foundation.Tensor.product A.coeff B.coeff)) =
      Tensor.ofRaw (triple A.coeff * triple B.coeff)
    rw [interp_tensor, ← triple_read (triple A.coeff * triple B.coeff), read_mul,
      read_triple, read_triple]
    rfl
  map_add' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    change interp (TensorClass.ofTensor (CoefficientTensor.blockSum A.coeff B.coeff)) =
      Tensor.ofRaw (triple A.coeff + triple B.coeff)
    rw [interp_tensor, ← triple_read (triple A.coeff + triple B.coeff), read_add,
      read_triple, read_triple]
    rfl

theorem interpret_tensor (T : (OAI.MatrixMultiplication.Foundation.Tensor) Coeff X Y Z) :
    interpret (TensorClass.ofTensor T) = Tensor.ofRaw (triple T) := interp_tensor T

theorem interpret_mono : Monotone interpret :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => restricts h

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Upper Upper.TensorClass Spectral

private theorem interpret_dot :
    interpret (dotX 2) = Tensor.wire Coeff (some true) none 2 := by
  let W := Raw.wire Coeff (some true) none 2
  let T (x y z : Fin 2) : Coeff := if x = 0 ∧ y = z then 1 else 0
  have he : read W = T := by
    funext x y z
    change Fin 2 at x y z
    refine (read_apply W x y z).trans ?_
    change (∑ i : Fin 2, (if x = 0 then (1 : Coeff) else 0) *
      (if y = i then 1 else 0) * (if z = i then 1 else 0)) = T x y z
    by_cases he : x = 0 <;> simp [T, he, mul_ite]
  rw [dotX, interpret_tensor]
  change _ = Tensor.ofRaw W
  rw [← triple_read W, he]
  change Tensor.ofRaw (triple (CoefficientTensor.dotXCoeff 2)) = Tensor.ofRaw (triple T)
  let δ (x y : Fin 2) : Coeff := if x = y then 1 else 0
  apply Tensor.ofRaw_eq
  constructor
  · refine restricts_triple _ _ (fun x _ => δ x 0) δ δ fun x y z => ?_
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [δ, T, CoefficientTensor.dotXCoeff]
  · refine restricts_triple _ _ (fun _ x => δ x 0) δ δ fun x y z => ?_
    fin_cases y <;> fin_cases z <;> simp [δ, T, CoefficientTensor.dotXCoeff, Fin.sum_univ_two]

theorem coeff_binary : BinaryLaw Coeff := by
  intro f hf p hp he m
  let g : Character := ⟨f.comp interpret, hf.comp interpret_mono⟩
  have hg : g.pX = p := by
    apply (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp
    have hd := g.dotXValue_eq_rpow 2 (by decide)
    change (f (interpret (dotX 2)) : ℝ) = (2 : ℝ) ^ g.pX at hd
    rw [interpret_dot, he] at hd
    exact hd.symm
  have h := poly_row g (hg.symm ▸ hp) m
  rw [hg] at h
  change Row (fun n => (f (interpret (ofTensor (polynomialTensor (m + 1) (n + 1)))) : ℝ) ^ (1 / p))
    (fun n => (f (interpret (swapYZ (ofTensor (polynomialTensor (m + 1) (n + 1))))) : ℝ) ^ (1 / p)) m at h
  simp only [swapYZ_ofTensor, interpret_tensor] at h
  exact h

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

theorem small_field (F : Type*) [Field F] : ∃ (K : Type) (_ : Field K), Nonempty (Algebra K F) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    exact ⟨ZMod p, inferInstance, ⟨ZMod.algebra F p⟩⟩
  · let : CharZero F := CharP.charP_to_charZero F
    exact ⟨ℚ, inferInstance, ⟨inferInstance⟩⟩

theorem closed_fulfills (K : Type) [Field K] [IsAlgClosed K] : Fulfills K :=
  closed_laws {
    discrete := coeff_discrete character_bound
    density := coeff_density
    cells := coeff_cells
    binary := Profile.coeff_binary
    degrees := Sparse.coeff_degrees
  } K

theorem discrete_bound (F : Type*) [Field F] : DiscreteBound F := by
  obtain ⟨K, _, ⟨alg⟩⟩ := small_field F
  intro A B C hA hB hC
  have h₁ : 0 ≤ (A : ℝ) * B := by positivity
  have h₂ : 0 ≤ (A : ℝ) * C := by positivity
  have h₃ : 0 ≤ (B : ℝ) * C := by positivity
  rw [exponent_extension K F h₁ h₂ h₃, ← exponent_extension K (AlgebraicClosure K) h₁ h₂ h₃]
  exact (closed_fulfills _).discrete A B C hA hB hC

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem upper_bound (F : Type*) [Field F] : omega F ≤ 9 / 4 := by
  have h := Rectangle.discrete_bound F 1 1 1 (by decide) (by decide) (by decide)
  norm_num [Rectangle.square] at h
  exact h

theorem arithmetic_bound (F : Type*) [Field F] : Admissible F (9 / 4) := by
  intro ε hε
  have h : omega F < 9 / 4 + ε := lt_add_of_le_of_pos (upper_bound F) hε
  obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt ⟨3, admissible_three F⟩ h
  obtain ⟨C, hC, hprog⟩ := hs (9 / 4 + ε - s) (sub_pos.mpr hlt)
  refine ⟨C, hC, ?_⟩
  simpa only [show s + (9 / 4 + ε - s) = 9 / 4 + ε by ring] using hprog

end OAI.LinearAlgebra.MatrixExponent
end

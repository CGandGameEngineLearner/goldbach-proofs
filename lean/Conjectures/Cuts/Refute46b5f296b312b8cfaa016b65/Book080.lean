import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book072
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book073
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book079
import Mathlib.Algebra.Order.Ring.Pow
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass

private def finSuccFunctions (n : ℕ) (X : Type*) :
    (Fin (n + 1) → X) ≃ X × (Fin n → X) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨x, f⟩
    rfl

theorem ofTensor_power {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (n : ℕ) :
    ofTensor (Tensor.power T n) = (ofTensor T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ofTensor (Tensor.power T 0) = ofTensor unitTensor
    have heq : Tensor.pullback (Equiv.ofUnique (Fin 0 → X) PUnit)
        (Equiv.ofUnique (Fin 0 → Y) PUnit) (Equiv.ofUnique (Fin 0 → Z) PUnit)
        unitTensor = Tensor.power T 0 := by
      funext x y z
      simp [Tensor.pullback, Tensor.power, unitTensor]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _
  | succ n ih =>
    rw [pow_succ', ← ih, ofTensor_mul]
    have heq : Tensor.pullback (finSuccFunctions n X) (finSuccFunctions n Y)
        (finSuccFunctions n Z) (Tensor.product T (Tensor.power T n)) =
        Tensor.power T (n + 1) := by
      funext x y z
      simp [Tensor.pullback, Tensor.product, Tensor.power, finSuccFunctions,
        Fin.prod_univ_succ]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

theorem ofTensor_directSum_const {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (n : ℕ) :
    ofTensor (Tensor.directSum (fun _ : Fin n => T)) =
      (n : TensorClass) * ofTensor T := by
  rw [natCast_eq_ofTensor_natTensor, ofTensor_mul]
  congr 1
  funext x y z
  simp only [Tensor.directSum, Tensor.product, CoefficientTensor.natTensor]
  split_ifs <;> simp

theorem Character.map_power_tensor (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor Coeff X Y Z) (n : ℕ) :
    f (ofTensor (Tensor.power T n)) = (f (ofTensor T)) ^ n := by
  rw [ofTensor_power]
  exact f.toHom.map_pow _ _

theorem Character.map_directSum_const (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor Coeff X Y Z) (n : ℕ) :
    f (ofTensor (Tensor.directSum (fun _ : Fin n => T))) =
      (n : ℝ≥0) * f (ofTensor T) := by
  rw [ofTensor_directSum_const, Character.map_mul, Character.map_natCast]

end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass

@[simp] theorem flatteningRank_natCast (n : ℕ) : flatteningRank (n : TensorClass) = n := by
  rw [natCast_eq_ofTensor_natTensor, flatteningRank_ofTensor,
    CoefficientTensor.flatteningRank_natTensor]

@[simp] theorem flatteningRank_zero : flatteningRank (0 : TensorClass) = 0 :=
  flatteningRank_natCast 0

@[simp] theorem flatteningRank_one : flatteningRank (1 : TensorClass) = 1 := by
  simpa only [Nat.cast_one] using flatteningRank_natCast 1

theorem flatteningRank_add (A B : TensorClass) :
    flatteningRank (A + B) = flatteningRank A + flatteningRank B := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change flatteningRank (ofRep a + ofRep b) =
        flatteningRank (ofRep a) + flatteningRank (ofRep b)
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_add]
      simp only [flatteningRank_ofTensor, CoefficientTensor.flatteningRank_blockSum]

@[simp] theorem rank_natCast (n : ℕ) : rank (n : TensorClass) = n := by
  apply Nat.le_antisymm
  · rw [natCast_eq_ofTensor_natTensor, rank_ofTensor]
    exact (CoefficientTensor.rank_le_iff _ _).mpr
      (CoefficientTensor.rankAtMost_natTensor n)
  · simpa only [flatteningRank_natCast] using
      flatteningRank_le_rank (n : TensorClass)

theorem natCast_le_natCast_iff (m n : ℕ) :
    (m : TensorClass) ≤ (n : TensorClass) ↔ m ≤ n := by
  constructor
  · intro h
    simpa only [rank_natCast] using rank_mono h
  · intro h
    rw [natCast_eq_ofTensor_natTensor, natCast_eq_ofTensor_natTensor]
    exact ofTensor_le (CoefficientTensor.natTensor_restricts_of_le h)

instance : Nontrivial TensorClass := ⟨⟨0, 1, by
  intro h
  have hr := congrArg flatteningRank h
  simp only [flatteningRank_zero, flatteningRank_one] at hr
  exact Nat.zero_ne_one hr⟩⟩

theorem not_add_positive_natCast_le (D : TensorClass) {m : ℕ} (hm : 0 < m) :
    ¬ D + (m : TensorClass) ≤ D := by
  intro h
  have hf := flatteningRank_mono h
  rw [flatteningRank_add, flatteningRank_natCast] at hf
  exact (Nat.not_lt_of_ge hf) (Nat.lt_add_of_pos_right hm)

end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TagTensorWords

variable {X Y Z : Type*}

def sharedLabels {ι : Type*} [DecidableEq ι] (A : ι → Tensor Coeff X Y Z) :
    Tensor Coeff X (ι × Y) (ι × Z) :=
  fun x y z => if y.1 = z.1 then A y.1 x y.2 z.2 else 0

def tensorWord {N : ℕ} (B : Fin N → Tensor Coeff X Y Z) :
    Tensor Coeff (Fin N → X) (Fin N → Y) (Fin N → Z) :=
  fun x y z => ∏ j, B j (x j) (y j) (z j)

def wordBranch {s N : ℕ} (A : Fin s → Tensor Coeff X Y Z)
    (w : TagWords.Word s N) :
    Tensor Coeff (Fin N → X) (Fin N → Y) (Fin N → Z) :=
  tensorWord (fun j => A (w j))

def joinCoordinates (N : ℕ) (ι U : Type*) :
    ((Fin N → ι) × (Fin N → U)) ≃ (Fin N → ι × U) where
  toFun p j := (p.1 j, p.2 j)
  invFun f := (fun j => (f j).1, fun j => (f j).2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    rfl
  right_inv f := by
    funext j
    exact Prod.eta (f j)

theorem power_shared_pullback {s N : ℕ} (A : Fin s → Tensor Coeff X Y Z) :
    Tensor.pullback (Equiv.refl (Fin N → X))
      (joinCoordinates N (Fin s) Y) (joinCoordinates N (Fin s) Z)
      (Tensor.power (Separation.shared A) N) = sharedLabels (wordBranch A) := by
  classical
  funext x y z
  by_cases h : y.1 = z.1
  · simp only [Tensor.pullback, Equiv.refl_apply, Tensor.power,
      sharedLabels, ite_eq_left h, wordBranch, tensorWord]
    apply Finset.prod_congr rfl
    intro j hj
    simp [Separation.shared, joinCoordinates, congrFun h j]
  · have hex : ∃ j, y.1 j ≠ z.1 j := by
      by_contra hnone
      apply h
      funext j
      by_contra hj
      exact hnone ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hex
    simp only [Tensor.pullback, Equiv.refl_apply, Tensor.power,
      sharedLabels, ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [Separation.shared, joinCoordinates, hj]

section Restriction

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem restricts_power_shared_words {s N : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) :
    CoefficientTensor.Restricts (Tensor.power (Separation.shared A) N)
      (sharedLabels (wordBranch (N := N) A)) := by
  rw [← power_shared_pullback]
  exact CoefficientTensor.Restricts.pullback _ _ _ _

theorem ofTensor_shared_words {s N : ℕ} (A : Fin s → Tensor Coeff X Y Z) :
    TensorClass.ofTensor (sharedLabels (wordBranch (N := N) A)) =
      TensorClass.ofTensor (Separation.shared A) ^ N := by
  rw [← power_shared_pullback, TensorClass.ofTensor_pullback_equiv,
    TensorClass.ofTensor_power]

omit [Fintype X] [Fintype Y] [Fintype Z] in

theorem shared_injective_pullback {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ]
    (A : ι → Tensor Coeff X Y Z) (e : κ → ι) (he : Function.Injective e) :
    Tensor.pullback id (fun y : κ × Y => (e y.1, y.2))
      (fun z : κ × Z => (e z.1, z.2)) (sharedLabels A) =
      sharedLabels (fun i => A (e i)) := by
  funext x y z
  by_cases h : y.1 = z.1
  · simp [Tensor.pullback, sharedLabels, h]
  · have h' : e y.1 ≠ e z.1 := fun h' => h (he h')
    simp [Tensor.pullback, sharedLabels, h, h']

theorem restricts_shared_injective {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (A : ι → Tensor Coeff X Y Z) (e : κ → ι) (he : Function.Injective e) :
    CoefficientTensor.Restricts (sharedLabels A) (sharedLabels (fun i => A (e i))) := by
  rw [← shared_injective_pullback A e he]
  exact CoefficientTensor.Restricts.pullback _ _ _ _

theorem restricts_power_shared_selected {s N M : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) (e : Fin M → TagWords.Word s N)
    (he : Function.Injective e) :
    CoefficientTensor.Restricts (Tensor.power (Separation.shared A) N)
      (Separation.shared (fun i => wordBranch A (e i))) := by
  have h := (restricts_power_shared_words A).trans
    (restricts_shared_injective (wordBranch A) e he)
  have heq : sharedLabels (fun i => wordBranch A (e i)) =
      Separation.shared (fun i => wordBranch A (e i)) := by
    funext x y z
    by_cases hlabel : y.1 = z.1 <;>
      simp [sharedLabels, Separation.shared, hlabel]
  rw [← heq]
  exact h

theorem restricts_power_shared_fiber {s N : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) (c : TagWords.CountVector s N) :
    CoefficientTensor.Restricts (Tensor.power (Separation.shared A) N)
      (sharedLabels (fun w : {w // w ∈ TagWords.fiber c} => wordBranch A w.val)) := by
  exact (restricts_power_shared_words A).trans
    (restricts_shared_injective (wordBranch A) Subtype.val Subtype.val_injective)

theorem restricts_power_shared_fiber_enumeration {s N M : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) (c : TagWords.CountVector s N)
    (e : Fin M ≃ {w // w ∈ TagWords.fiber c}) :
    CoefficientTensor.Restricts (Tensor.power (Separation.shared A) N)
      (Separation.shared (fun i => wordBranch A (e i).val)) := by
  exact restricts_power_shared_selected A (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)

end Restriction

def headTailCoordinates (N : ℕ) (U : Type*) :
    (Fin (N + 1) → U) ≃ U × (Fin N → U) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  right_inv p := by
    rcases p with ⟨u, f⟩
    rfl

section Character

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem ofTensor_tensorWord {N : ℕ} (B : Fin N → Tensor Coeff X Y Z) :
    TensorClass.ofTensor (tensorWord B) = ∏ j, TensorClass.ofTensor (B j) := by
  induction N with
  | zero =>
    rw [show (∏ j : Fin 0, TensorClass.ofTensor (B j)) = 1 by simp]
    change TensorClass.ofTensor (tensorWord B) =
      TensorClass.ofTensor TensorClass.unitTensor
    have heq : Tensor.pullback (Equiv.ofUnique (Fin 0 → X) PUnit)
        (Equiv.ofUnique (Fin 0 → Y) PUnit) (Equiv.ofUnique (Fin 0 → Z) PUnit)
        TensorClass.unitTensor = tensorWord B := by
      funext x y z
      simp [Tensor.pullback, tensorWord, TensorClass.unitTensor]
    rw [← heq]
    exact TensorClass.ofTensor_pullback_equiv _ _ _ _
  | succ N ih =>
    rw [Fin.prod_univ_succ, ← ih (fun j => B j.succ), TensorClass.ofTensor_mul]
    have heq : Tensor.pullback (headTailCoordinates N X)
        (headTailCoordinates N Y) (headTailCoordinates N Z)
        (Tensor.product (B 0) (tensorWord (fun j => B j.succ))) = tensorWord B := by
      funext x y z
      simp [Tensor.pullback, Tensor.product, tensorWord, headTailCoordinates,
        Fin.prod_univ_succ]
    rw [← heq]
    exact TensorClass.ofTensor_pullback_equiv _ _ _ _

theorem map_wordBranch (f : TensorClass.Character) {s N : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) (w : TagWords.Word s N) :
    f (TensorClass.ofTensor (wordBranch A w)) =
      TagWords.wordWeight (fun i => f (TensorClass.ofTensor (A i))) w := by
  unfold wordBranch TagWords.wordWeight
  rw [ofTensor_tensorWord]
  exact map_prod f.toHom _ _

theorem map_wordBranch_of_mem_fiber (f : TensorClass.Character) {s N : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) {c : TagWords.CountVector s N}
    {w : TagWords.Word s N} (hw : w ∈ TagWords.fiber c) :
    f (TensorClass.ofTensor (wordBranch A w)) =
      TagWords.countWeight (fun i => f (TensorClass.ofTensor (A i))) c := by
  rw [map_wordBranch]
  exact TagWords.wordWeight_eq_of_mem_fiber _ hw

end Character

end OAI.LinearAlgebra.MatrixExponent.Upper.TagTensorWords
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper

theorem le_of_pow_le_linear_mul_pow (a b K : ℝ)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hK : 0 ≤ K)
    (h : ∀ n : ℕ, b ^ n ≤ (K * (n : ℝ) + 1) * a ^ n) : b ≤ a := by
  by_contra hba
  have hab : a < b := lt_of_not_ge hba
  have ha' : 0 < a := by
    by_contra hapos
    have haz : a = 0 := le_antisymm (le_of_not_gt hapos) ha
    have hh := h 1
    simp only [pow_one, Nat.cast_one, mul_one, haz, mul_zero] at hh
    linarith
  let r := b / a
  have hr : 1 < r := (lt_div_iff₀ ha').mpr (by simpa using hab)
  have hrpow : ∀ n : ℕ, r ^ n ≤ K * (n : ℝ) + 1 := by
    intro n
    dsimp [r]
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos ha' n)).mpr (h n)
  have hdelta : 0 < (r - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((2 * K + 1) / (r - 1) ^ 2))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hngap : 2 * K + 1 < (n : ℝ) * (r - 1) ^ 2 :=
    (div_lt_iff₀ hdelta).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ r) n
  have hsmall : 0 ≤ (n : ℝ) * (r - 1) := mul_nonneg hn0.le (sub_pos.mpr hr).le
  have hsq : ((n : ℝ) * (r - 1)) ^ 2 ≤ (r ^ n) ^ 2 := by
    have hrn : 0 ≤ r ^ n := pow_nonneg (by linarith) n
    nlinarith
  have hupper := hrpow (n * 2)
  rw [pow_mul] at hupper
  push_cast at hupper
  have hstrict := mul_lt_mul_of_pos_left hngap hn0
  nlinarith

namespace TensorClass

theorem Character.polynomial_constant_le (f : Character)
    {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (D : Tensor Coeff U V W)
    (P : Tensor (Polynomial Coeff) U V W) (K : ℕ)
    (hconstant : ∀ u v w, (P u v w).coeff 0 = D u v w)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (heval : ∀ t : Coeff, t ≠ 0 →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T) :
    f (ofTensor D) ≤ f (ofTensor T) := by
  have hpower : ∀ j : ℕ,
      (f (ofTensor D)) ^ j ≤ (K * j + 1 : ℝ≥0) * (f (ofTensor T)) ^ j := by
    intro j
    have hr := Separation.polynomial_power_mem_restrictionOrbit
      T D P K hconstant hdegree heval j
    have hmono := f.monotone' (ofTensor_le hr)
    simpa only [Character.map_directSum_const, Character.map_power_tensor,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hmono
  have hreal := le_of_pow_le_linear_mul_pow
    (f (ofTensor T) : ℝ) (f (ofTensor D) : ℝ) (K : ℝ)
    (f (ofTensor T)).coe_nonneg (f (ofTensor D)).coe_nonneg (Nat.cast_nonneg K)
    (fun j => by exact_mod_cast hpower j)
  exact_mod_cast hreal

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

private def headTailProduct (n : ℕ) (X : Type*) :
    (Fin (n + 1) × X) ≃ X ⊕ (Fin n × X) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  invFun
    | .inl x => (0, x)
    | .inr p => (p.1.succ, p.2)
  left_inv p := by
    rcases p with ⟨i, x⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with x | ⟨i, x⟩ <;> rfl

theorem ofTensor_directSum_fin {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ)
    (A : Fin n → Tensor Coeff X Y Z) :
    ofTensor (Tensor.directSum A) = ∑ i, ofTensor (A i) := by
  classical
  induction n with
  | zero =>
    have hzero : Tensor.directSum A = 0 := by
      funext x
      exact Fin.elim0 x.1
    rw [hzero, ofTensor_zero]
    simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => A i.succ), ofTensor_add]
    have heq : Tensor.pullback (headTailProduct n X) (headTailProduct n Y)
        (headTailProduct n Z)
        (CoefficientTensor.blockSum (A 0) (Tensor.directSum (fun i => A i.succ))) =
        Tensor.directSum A := by
      funext x y z
      rcases x with ⟨i, x⟩
      rcases y with ⟨j, y⟩
      rcases z with ⟨k, z⟩
      refine Fin.cases ?_ (fun i => ?_) i <;>
        refine Fin.cases ?_ (fun j => ?_) j <;>
        refine Fin.cases ?_ (fun k => ?_) k <;>
        simp [Tensor.pullback, headTailProduct, CoefficientTensor.blockSum,
          Tensor.directSum, eq_comm]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

theorem Character.map_directSum_fin (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ)
    (A : Fin n → Tensor Coeff X Y Z) :
    f (ofTensor (Tensor.directSum A)) = ∑ i, f (ofTensor (A i)) := by
  rw [ofTensor_directSum_fin]
  exact map_sum f.toHom _ _

end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass

theorem Character.charged_separation (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Tensor Coeff X Y Z) :
    (∑ h, f (ofTensor (A h))) *
        f (ofTensor (Separation.dotPairingX (Fin M))) ≤
      (5 * M : ℝ≥0) * f (ofTensor (Separation.shared A)) := by
  obtain ⟨P, hconstant, hdegree, heval⟩ := Separation.finite_charged_separation hM A
  have h := f.polynomial_constant_le
    (Tensor.directSum (fun _ : Fin (5 * M) => Separation.shared A))
    (Separation.separated A) P ((M - 1) ^ 2) hconstant hdegree heval
  rw [Character.map_directSum_const] at h
  have houtput : f (ofTensor (Separation.separated A)) =
      (∑ h, f (ofTensor (A h))) *
        f (ofTensor (Separation.dotPairingX (Fin M))) := by
    unfold Separation.separated
    rw [Character.map_directSum_fin]
    simp only [← ofTensor_mul, Character.map_mul, Finset.sum_mul]
  rw [houtput] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

theorem Character.charged_separation_equal (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Tensor Coeff X Y Z)
    (c : ℝ≥0) (hvalue : ∀ h, f (ofTensor (A h)) = c) :
    c * f (ofTensor (Separation.dotPairingX (Fin M))) ≤
      5 * f (ofTensor (Separation.shared A)) := by
  have h := f.charged_separation hM A
  simp only [hvalue, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hM' : (0 : ℝ≥0) < M := by exact_mod_cast hM
  apply (mul_le_mul_iff_right₀ hM').mp
  calc
    (M : ℝ≥0) * (c * f (ofTensor (Separation.dotPairingX (Fin M)))) =
        ((M : ℝ≥0) * c) * f (ofTensor (Separation.dotPairingX (Fin M))) :=
      (mul_assoc _ _ _).symm
    _ ≤ (5 * M : ℝ≥0) * f (ofTensor (Separation.shared A)) := h
    _ = (M : ℝ≥0) * (5 * f (ofTensor (Separation.shared A))) := by ring

end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry

open Packing Finset Rounds
open scoped Classical
variable {F : Type} {x y : Wire} (G : Diagram F x y)

def extLoad (v : G.V) := Fintype.card {i // portEnd G i = v}

theorem extLoad_eq (v : G.V) : extLoad G v = exterior G id v := by
  simp only [extLoad, exterior, Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_sum_type]
  rfl

theorem extLoad_le (v : G.V) : (extLoad G v : ℝ) ≤ G.arity v := by
  have h := site_arity G id v
  simp only [push, id_eq, sum_ite_eq', mem_univ, ite_true] at h
  rw [extLoad_eq, h]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private theorem square_sum :
    (∑ v, (extLoad G v : ℝ) ^ 2) = ∑ i, (extLoad G (portEnd G i) : ℝ) := by
  have h (v : G.V) : (extLoad G v : ℝ) ^ 2 =
      ∑ i, if portEnd G i = v then (extLoad G v : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, pow_two, extLoad, Fintype.card_subtype]
  simp_rw [h]
  rw [sum_comm]
  simp

variable {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W) (Q : Diagram F x y)
    (he : ∀ i j, portEnd Q i = portEnd Q j ↔ portEnd P.diagram i = portEnd P.diagram j)

include he

private theorem load_at (i : slots x ⊕ slots y) :
    extLoad Q (portEnd Q i) = extLoad P.diagram (portEnd P.diagram i) :=
  Fintype.card_congr (Equiv.subtypeEquivRight (fun j => he j i))

theorem extLoad_max (v : Q.V) : (extLoad Q v : ℝ) ≤ 100 * D * T := by
  by_cases hz : extLoad Q v = 0
  · rw [hz, Nat.cast_zero]; positivity
  obtain ⟨⟨j, hj⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hz)
  rw [← hj, load_at P Q he]
  let i := portEnd P.diagram j
  refine (extLoad_le _ i).trans (le_trans ?_ (P.mass (P.place i)))
  unfold push
  simpa using single_le_sum (s := univ)
    (f := fun w => if P.place w = P.place i then (P.diagram.arity w : ℝ) else 0)
    (fun _ _ => by positivity) (mem_univ i)

theorem extLoad_squares : (∑ v, (extLoad Q v : ℝ) ^ 2) ≤ W * T := by
  rw [square_sum]
  simp_rw [load_at P Q he]
  rw [← square_sum]
  exact (sum_le_sum (fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (extLoad_le _ i) 2)).trans P.squares

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring Finset Packing
open scoped Classical

namespace Sphere.Geometry
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
    {S : Scheme F} {x : S.format.obj}

theorem extLoad_spans (p : S.Presentation x G) (v : G.V) :
    extLoad G v = ∑ i, S.borderLen x (p.vertex v, i) := by
  simp_rw [border_sum]
  rw [sum_comm, ← Equiv.sum_comp p.boundary]
  simp only [extLoad, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro j _
  have he : (p.boundary j).val.1 = (p.vertex (portEnd G j), (p.boundary j).val.1.2) :=
    Prod.ext (Payload.owner p j) rfl
  rw [he]
  simp only [Prod.mk.injEq, p.vertex.injective.eq_iff]
  by_cases h : portEnd G j = v <;> simp [h]

end Sphere.Geometry

namespace Sphere.Print.Printer
variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj) (A : U.Matrix S) (hv : U.Valid S x y A)

private theorem partition_width (v : U.Actors S) :
    (∑ i : B U.spanBits, ((Template.scheme (U.revised S))).width (Prod.fst (U.overlay S x y A)) (v, i)) =
      (U.localAt S A v).links * u + ∑ i : B U.spanBits, ((Template.scheme (U.revised S))).borderLen (Prod.fst (U.overlay S x y A)) (v, i) := by
  have he (i : B U.spanBits) : ((Template.scheme (U.revised S))).width (Prod.fst (U.overlay S x y A)) (v, i) =
      (if ((U.localAt S A v).peer i).isSome then u else 0) + ((Template.scheme (U.revised S))).borderLen (Prod.fst (U.overlay S x y A)) (v, i) := by
    rw [Scheme.borderLen, U.peer_overlay S x y A v i, U.width_overlay S x y A v i]
    cases h : (U.localAt S A v).peer i <;> simp [Geometry.Outline.width, h]
    exact fun h => (h rfl).elim
  simp_rw [he]
  rw [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul]
  rfl

variable {V : Type} [Fintype V] (H : U.Graph S y V) {a b : Wire}
  (R : (U.revised S).scheme.Realization (U.overlay S x y A).1 a b)
  (ha : ∀ v, R.active v ↔ (U.localAt S A v).live = true)

include hv H ha in
private theorem arity_partition (v : R.V) :
    R.diagram.arity v = (U.localAt S A v.val).links * u + Geometry.extLoad R.diagram v := by
  have he := ((U.board S x y A hv H R ha)).arity v
  have hl := Geometry.extLoad_spans R.pres v
  change R.diagram.arity v = ∑ i : B U.spanBits, ((Template.scheme (U.revised S))).width (Prod.fst (U.overlay S x y A)) (v.val, i) at he
  change Geometry.extLoad R.diagram v = ∑ i : B U.spanBits, ((Template.scheme (U.revised S))).borderLen (Prod.fst (U.overlay S x y A)) (v.val, i) at hl
  rw [U.partition_width S x y A, ←hl] at he
  exact he

theorem board_charge (v : R.V) :
    ((U.board S x y A hv H R ha)).term.charge v = ((U.localAt S A v.val).toll : ℝ) * u + Geometry.extLoad R.diagram v := by
  have he := U.arity_partition S x y A hv H R ha v
  change (R.diagram.arity v : ℝ) + (u : ℝ) = ((U.localAt S A v.val).toll : ℝ) * u + Geometry.extLoad R.diagram v
  rw [he, Geometry.Outline.toll, ite_eq_left ((ha _).mp v.property)]
  push_cast
  ring

def board_support {I : Type} (loc : I ↪ B S.m × B S.h)
    (occupied : ∀ v : U.Actors S, (U.localAt S A v).live = true → ((U.split v.1).1, v.2.1) ∈ Set.range loc)
    (fixed : B U.childBits → Bool)
    (hf : ∀ v : U.Actors S, (U.localAt S A v).live = true → U.template.frozen y v.1 = fixed (U.split v.1).2) :
    Geometry.Support I (fun i => A (loc i).1 (loc i).2) (fun _ => fixed) ((U.board S x y A hv H R ha)).term := by
  have live (v : R.V) := (ha _).mp v.property
  choose cell hc using fun v : R.V => occupied v.val (live v)
  let f (v : R.V) := (cell v, (U.split v.val.1).2)
  have inj : Function.Injective f := by
    intro v w eq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
    have he := (hc v).symm.trans ((congrArg loc h₁).trans (hc w))
    obtain ⟨hp, hb⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext (U.split.injective (Prod.ext hp h₂))
      (Prod.ext hb ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
  have view (v : R.V) : A (loc (f v).1).1 (loc (f v).1).2 (f v).2 = U.localAt S A v.val := by
    simp only [f, hc]
    rfl
  refine ⟨⟨f, inj⟩, ?_, ?_, ?_⟩
  · intro v
    exact (congrArg Geometry.Outline.live (view v)).trans (live v)
  · intro v
    change ((U.board S x y A hv H R ha)).frozen (((U.board S x y A hv H R ha)).owner v) ↔ _
    rw [← ((U.board S x y A hv H R ha)).fixed, ((U.board S x y A hv H R ha)).owns]
    change U.template.frozen y v.val.1 = true ↔ fixed (U.split v.val.1).2 = true
    rw [hf _ (live v)]
  · intro v
    change ((U.board S x y A hv H R ha)).term.charge v = ((A (loc (f v).1).1 (loc (f v).1).2 (f v).2).toll : ℝ) * u +
      Geometry.extLoad R.diagram v
    rw [view]
    exact U.board_charge S x y A hv H R ha v

end Sphere.Print.Printer
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

variable (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)

theorem presentAt (v : U.engine.scheme.Vtx) :
    (U.read ((((B.record p)).1 v.1).2 v.2.1)).isSome = true ↔ v ∈ Set.range (B.vertex p) := by
  by_cases he : v ∈ Set.range (B.vertex p)
  · obtain ⟨t, rfl⟩ := he
    simp only [B.read_active, Option.isSome_some, true_iff]
    exact ⟨_, rfl⟩
  · simp [B.read_inactive p v he, he]

include hw in
theorem flagged (v : U.engine.scheme.Vtx) (site t : Coloring.B U.spanBits)
    (i : Coloring.B U.engine.d)
    (h : (((U.template)).scheme.pattern ((B.record p)).1 v).peer 0 site = some (i, 0, t)) :
    (((U.template)).flags (B.record p) v.1 i).1 = true := by
  let w : U.engine.scheme.Vtx := (((U.template)).nav (B.record p) v.1 i, v.2.1, 0)
  have he : ((U.template)).scheme.peer ((B.record p)).1 (v, site) = some (w, t) := by
    unfold Scheme.peer
    rw [Fin.eq_zero v.2.2]
    exact congrArg _ h
  let frame := B.frame p hw
  obtain ⟨b, l, j', hj, hx, hy⟩ := frame.peer_spec _ _ he
  let x := ((G.layout U.dyadic U.large p j)).place (side (((G.layout U.dyadic U.large p j)).pad u).route.net b l)
  let y := ((G.layout U.dyadic U.large p j)).place (side (((G.layout U.dyadic U.large p j)).pad u).route.net (!b) l)
  have hv : v.1 = B.host x.1 := congrArg (fun s => s.1.1) hx
  have hi : i = B.idx x.1 y.1 := by
    have ht := frame.unit_local b l j' hj
    have hh := congrArg (fun z : U.engine.scheme.Span =>
      (U.engine.scheme.pattern ((B.record p)).1 z.1).peer 0 z.2) hx
    exact congrArg Prod.fst (Option.some.inj (h.symm.trans (hh.trans ht)))
  have hp : y.1 ∈ (((G.tree U.dyadic U.large))).adj x.1 := by
    have hl := (((G.layout U.dyadic U.large p j)).pad u).edges l
    have eq (i : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) : (((G.layout U.dyadic U.large p j)).pad u).place i = ((G.layout U.dyadic U.large p j)).place i := by cases i <;> rfl
    simp only [Layout.Fanout.linked, eq] at hl
    unfold x y
    cases b
    · exact hl.2
    · exact (((G.tree U.dyadic U.large))).adj_symm hl.2
  have ht := (Children.used_column U.slot U.dyadic U.large U.chunks U.degree G B.parents B.steer _ _ hp).2
  rw [← B.record_header p] at ht
  rw [hv, hi]
  exact congrArg Prod.fst ht

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Packing Finset
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj) (A : U.Matrix S)
    (ok : U.registered S x y A) {a b : Wire} {G : Diagram F a b}
    (p : S.Presentation x G) (hd : p.Directed)

abbrev holder (v : G.V) := U.destination S A (p.vertex v)

include ok in
theorem destination_name (v : S.Vtx) (hv : held S ((x v.1).2 v.2.1) v.2.2 = true) :
    (U.localAt S A (U.destination S A v)).name = some v.2.2 := by
  have reg := ok v.1 v.2.1
  obtain ⟨i, hi, _⟩ := reg.cover _ hv
  rw [destination, local_center, reg.find hi]
  exact hi

include hd in
private theorem eligible (i : slots a ⊕ slots b) :
    let v := p.vertex (portEnd G i)
    held S ((x v.1).2 v.2.1) v.2.2 = true := by
  intro v
  apply decide_eq_true
  exact ⟨i.isRight, (p.extWidth_ne_zero hd v _).mpr ⟨i, Payload.owner p i, rfl⟩⟩

include ok hd in
theorem holder_name (i : slots a ⊕ slots b) :
    (U.localAt S A (U.holder S x A p (portEnd G i))).name = some (p.vertex (portEnd G i)).2.2 :=
  U.destination_name S x y A ok _ (eligible S x p hd i)

theorem holder_coords (i : G.V) :
    (U.split (U.holder S x A p i).1).1 = (p.vertex i).1 ∧
      (U.holder S x A p i).2.1 = (p.vertex i).2.1 := by
  constructor
  · simp only [holder, destination, centerAt, Equiv.apply_symm_apply]
  · rfl

include ok hd in
theorem holder_separate : Geometry.Separate G (U.revised S).scheme (U.holder S x A p) := by
  intro i l h
  have hm := U.holder_name S x y A ok p hd i
  have hc := U.holder_coords S x A p (portEnd G i)
  rw [h, U.holder_name S x y A ok p hd l] at hm
  rw [h] at hc
  obtain ⟨h₁, h₂⟩ := U.holder_coords S x A p (portEnd G l)
  exact p.vertex.injective (Prod.ext (hc.1.symm.trans h₁)
    (Prod.ext (hc.2.symm.trans h₂) (Option.some.inj hm.symm)))

include ok hd in
theorem named_holder (v : U.Actors S) {i : B S.k} (hv : (U.localAt S A v).name = some i) :
    ∃ e, U.holder S x A p (portEnd G e) = v := by
  let w : S.Vtx := ((U.split v.1).1, v.2.1, i)
  have reg := ok (U.split v.1).1 v.2.1
  have eligible : held S ((x w.1).2 w.2.1) w.2.2 = true := (reg.named _ _ hv).1
  obtain ⟨side, hside⟩ := of_decide_eq_true eligible
  obtain ⟨e, he, _⟩ := (p.extWidth_ne_zero hd w side).mp hside
  rw [Payload.owner] at he
  refine ⟨e, ?_⟩
  rw [holder, he, destination]
  dsimp only [w]
  rw [reg.find hv]
  exact Prod.ext (U.split.symm_apply_apply _) (Prod.ext rfl (Fin.eq_zero _).symm)

include ok hd in
theorem holder_width (v : U.Actors S) (side : Bool) :
    S.extWidth (U.originalAt S x v) (U.localAt S A v).name side =
      ∑ i : G.V, if U.holder S x A p i = v then cond side (G.extRight i).length (G.extLeft i).length else 0 := by
  have support (i : G.V) (hi : cond side (G.extRight i).length (G.extLeft i).length ≠ 0) :
      ∃ e, portEnd G e = i := by
    rw [p.exterior_width hd] at hi
    obtain ⟨e, he, _⟩ := (p.extWidth_ne_zero hd (p.vertex i) side).mp hi
    rw [Payload.owner] at he
    exact ⟨e, p.vertex.injective he⟩
  by_cases h : ∃ e, U.holder S x A p (portEnd G e) = v
  · obtain ⟨e, rfl⟩ := h
    rw [sum_eq_single (portEnd G e), ite_eq_left rfl, U.holder_name S x y A ok p hd, holder, destination, original_center]
    · exact (p.exterior_width hd _ side).symm
    · intro i _ hi
      split_ifs with he
      · by_contra hn
        obtain ⟨l, rfl⟩ := support i hn
        exact hi (U.holder_separate S x y A ok p hd l e he)
      · rfl
    · simp
  · have hn : (U.localAt S A v).name = none := by
      cases he : (U.localAt S A v).name with
      | none => rfl
      | some i => exact (h (U.named_holder S x y A ok p hd v he)).elim
    rw [hn]
    symm
    apply sum_eq_zero
    intro i _
    split_ifs with he
    · by_contra hi
      obtain ⟨e, rfl⟩ := support i hi
      exact h ⟨e, he⟩
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Packing
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj) (A : U.Matrix S)
    {a b : Wire} {G : Diagram F a b}

section
variable (ok : U.registered S x y A) (p : S.Presentation x G) (hd : p.Directed)
include ok

private theorem vacant_overlay (v : U.Actors S) (hv : ¬ (U.localAt S A v).live = true) :
    (∀ i, ((Template.scheme (U.revised S))).width (Prod.fst (U.overlay S x y A)) (v, i) = 0) ∧ ∀ t, ((Template.scheme (U.revised S))).table (Prod.fst (U.overlay S x y A)) v t = 1 := by
  have empty : U.localAt S A v = Geometry.Outline.empty :=
    (ok _ _).vacant _ (Bool.eq_false_iff.mpr hv)
  constructor
  · intro i
    rw [U.width_overlay S x y A v i, empty]
    simp [Geometry.Outline.width, Geometry.Outline.empty, Scheme.extWidth]
  · have value : ∀ j t, (((Template.scheme (U.revised S))).pattern (Prod.fst (U.overlay S x y A)) v).value j t = 1 := by
      rw [pattern_overlay]
      simp [decodeTicket, atTicket, Geometry.Outline.revise, hv]
    exact fun _ => value _ _

private theorem border_overlay (v : ((Template.scheme (U.revised S))).Vtx) (i : B ((Template.scheme (U.revised S))).e) :
    ((Template.scheme (U.revised S))).borderLen (Prod.fst (U.overlay S x y A)) (v, i) =
      if i = U.outer false then S.extWidth (U.originalAt S x v) (U.localAt S A v).name false else
      if i = U.outer true then S.extWidth (U.originalAt S x v) (U.localAt S A v).name true else 0 := by
  have eq : ((Template.scheme (U.revised S))).peer (Prod.fst (U.overlay S x y A)) (v, i) = none ↔ (U.localAt S A v).peer i = none := by
    rw [U.peer_overlay S x y A v i]
    exact Option.map_eq_none_iff
  rw [Scheme.borderLen, U.width_overlay S x y A v i]
  by_cases free : (U.localAt S A v).peer i = none
  · rw [ite_eq_left (eq.mpr free)]
    unfold Geometry.Outline.width
    rw [free]
    rfl
  rw [ite_eq_right (mt eq.mp free)]
  cases he : (U.localAt S A v).name with
  | none => simp [Scheme.extWidth]
  | some w =>
    have hn : (U.localAt S A v).name.isSome := by rw [he]; rfl
    have ne (b) : i ≠ U.outer b := by
      intro eq
      apply free
      rw [eq]
      exact ((ok _ _).outer _ hn b).1
    simp [ne]

include hd

theorem overlay_widths : Geometry.Widths G (Template.scheme (U.revised S)) (Prod.fst (U.overlay S x y A)) (U.holder S x A p) U.outer := by
  intro v i
  rw [U.border_overlay S x y A ok v i]
  by_cases l : i = U.outer false
  · simp only [l, ite_true]
    exact U.holder_width S x y A ok p hd v false
  simp only [l, ite_false]
  by_cases r : i = U.outer true
  · simp only [r, ite_true]
    exact U.holder_width S x y A ok p hd v true
  simp only [r, ite_false, ite_self, Finset.sum_const_zero]

end

variable (ok : U.Valid S x y A) (p : S.Presentation x G) (hd : p.Directed)

def materialize : ((Template.scheme (U.revised S))).Realization (Prod.fst (U.overlay S x y A)) a b where
  proper := U.overlay_proper S x y A ok.2
  active v := (U.localAt S A v).live = true
  vacant := U.vacant_overlay S x y A ok.1
  boundary := Geometry.boundary (U.overlay_widths S x y A (And.left ok) p hd) (U.holder_separate S x y A (And.left ok) p hd)
  side i := by
    rw [Geometry.boundary_span, U.direction_overlay S x y A (U.holder S x A p (portEnd G i)) (U.outer i.isRight)]
    have hn : (U.localAt S A (U.holder S x A p (portEnd G i))).name.isSome := by
      rw [U.holder_name S x y A ok.1 p hd]; rfl
    exact ((ok.1 _ _).outer _ hn _).2

private theorem materialize_boundary : ((U.materialize S x y A ok p hd)).pres.boundary = Geometry.boundary (U.overlay_widths S x y A (And.left ok) p hd) (U.holder_separate S x y A (And.left ok) p hd) :=
  ((U.materialize S x y A ok p hd)).boundary_eq

theorem materialize_address (i : slots a ⊕ slots b) :
    (((U.materialize S x y A ok p hd)).pres.boundary i).val.1.1 = U.destination S A (p.boundary i).val.1.1 := by
  rw [materialize_boundary, Geometry.boundary_span, Payload.owner]

theorem materialize_fibers (i j : slots a ⊕ slots b) :
    portEnd ((U.materialize S x y A ok p hd)).diagram i = portEnd ((U.materialize S x y A ok p hd)).diagram j ↔ portEnd G i = portEnd G j := by
  have addr (i : slots a ⊕ slots b) : ((U.materialize S x y A ok p hd)).pres.vertex (portEnd ((U.materialize S x y A ok p hd)).diagram i) =
      U.holder S x A p (portEnd G i) :=
    (Payload.owner ((U.materialize S x y A ok p hd)).pres i).symm.trans ((U.materialize_address S x y A ok p hd i).trans
      (congrArg (U.destination S A) (Payload.owner p i)))
  rw [← ((U.materialize S x y A ok p hd)).pres.vertex.injective.eq_iff, addr, addr]
  exact ⟨((U.holder_separate S x y A (And.left ok) p hd)) i j, congrArg _⟩

theorem materialize_retains : Payload.Retains p ((U.materialize S x y A ok p hd)).pres U.split U.outer := by
  intro e
  let v := portEnd G e
  let w := U.holder S x A p v
  have live : (U.localAt S A w).live = true :=
    ((ok.1 _ _).named _ _ (U.holder_name S x y A ok.1 p hd e)).2.2
  have coords := U.holder_coords S x A p v
  refine ⟨⟨w, live⟩, coords.1, congrArg Fin.val coords.2, Fin.eq_zero _, ?_, ?_⟩
  · intro i
    rw [materialize_boundary]
    exact Geometry.boundary_left (U.overlay_widths S x y A (And.left ok) p hd) (U.holder_separate S x y A (And.left ok) p hd) v i
  · intro i
    rw [materialize_boundary]
    exact Geometry.boundary_right (U.overlay_widths S x y A (And.left ok) p hd) (U.holder_separate S x y A (And.left ok) p hd) v i

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Packing
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj) (A : U.Matrix S) (hv : U.Valid S x y A)
    {V : Type} [Fintype V] (H : U.Graph S y V)
    {a b : Wire} {G : Diagram F a b} (p : S.Presentation x G) (hd : p.Directed)

abbrev admitted : Geometry.Board (U.revised S) (U.overlay S x y A) a b u :=
  U.board S x y A hv H (U.materialize S x y A hv p hd) (fun _ => Iff.rfl)

theorem admitted_address (i : slots a ⊕ slots b) :
    (((U.admitted S x y A hv H p hd)).shows.pres.boundary i).val.1.1 = U.destination S A (p.boundary i).val.1.1 :=
  U.materialize_address S x y A hv p hd i

theorem admitted_retains : Payload.Retains p ((U.admitted S x y A hv H p hd)).shows.pres U.split U.outer :=
  U.materialize_retains S x y A hv p hd

theorem admitted_fibers (i j : slots a ⊕ slots b) :
    portEnd ((U.admitted S x y A hv H p hd)).term.diagram i = portEnd ((U.admitted S x y A hv H p hd)).term.diagram j ↔ portEnd G i = portEnd G j :=
  U.materialize_fibers S x y A hv p hd i j

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly Rounds
open scoped Classical

variable {F K : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F}
  {d ℓ M r t q D k n u j z T R g m : ℕ} {W : ℝ} {P : Input F x y S.h D T R g W}
  {tape : S.format.obj} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
  (pres : S.Presentation tape P.diagram) (data : U.rows.obj) (status : (Children.Header S.m d).obj)
  (f : Val x → Val y → F) (σ : ℕ) (loc : P.Occupied ↪ B S.m × B S.h)
  (credit : P.Occupied → Geometry.Credits g σ D m)

def fixedChild (i : B U.childBits) : Bool := decide (Children.frozen U.slot i)

structure Checked (rows : U.template.format.obj) (Q : LocalTerm F x y S.h u)
    (p : U.template.Shows rows Q) : Prop where
  valid : U.Valid S tape rows (U.canonical S tape rows)
  exactPattern : ∀ v : U.Actors S, U.template.scheme.pattern rows.1 v =
    (U.revised S).scheme.pattern (U.overlay S tape rows (U.canonical S tape rows)).1 v
  destination : ∀ i, (p.pres.boundary i).val.1.1 =
    U.destination S (U.canonical S tape rows) (pres.boundary i).val.1.1
  away : ∀ i b, (i, b) ∉ Set.range loc → U.canonical S tape rows i b = fun _ => Geometry.Outline.empty
  quota : ∀ v, Geometry.Quota (Input.terminalExponent g σ) n (T / u) U.fixedChild
    (U.canonical S tape rows (loc v).1 (loc v).2) (credit v)

structure MeasuredRelease extends U.NamedRelease pres data status f σ where
  checked : ∀ i, U.Checked pres σ loc credit (U.advance data status (select.write i)) (term i) (shows i)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {S : Scheme F} {x : S.format.obj}

private theorem same_offset {T T' : Scheme F} {t : T.format.obj} {t' : T'.format.obj}
    {G L L' : Diagram F a b} {p : S.Presentation x G} {q : T.Presentation t L}
    {q' : T'.Presentation t' L'} {z : ℕ} {c : B T.m ≃ B S.m × B z}
    {c' : B T'.m ≃ B S.m × B z} {o : Bool ↪ B T.e} {o' : Bool ↪ B T'.e}
    {v : G.V} {w : L.V} {w' : L'.V} (h : Payload.Carrier p q c o v w)
    (h' : Payload.Carrier p q' c' o' v w') (i : slots a ⊕ slots b) (hi : portEnd G i = v) :
    (q.boundary i).val.2.val = (q'.boundary i).val.2.val := by
  cases i with
  | inl i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((G.mem_extLeft v i).mpr hi)
    exact (h.left j).2.trans (h'.left j).2.symm
  | inr i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((G.mem_extRight v i).mpr hi)
    exact (h.right j).2.trans (h'.right j).2.symm

variable {K : Type} [Finite K] {d ℓ M r t q D k n u j z T R g m : ℕ} {W : ℝ}
    {P : Input F a b S.h D T R g W} {U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z}
    {p : S.Presentation x P.diagram} {σ : ℕ} {loc : P.Occupied ↪ B S.m × B S.h}
    {credit : P.Occupied → Geometry.Credits g σ D m} {y : U.template.format.obj}
    {Q : LocalTerm F a b S.h u} {shows : U.template.Shows y Q}

private theorem Checked.of_retains (c : U.Checked p σ loc credit y Q shows)
    (L : Geometry.Board (U.revised S) (U.overlay S x y (U.canonical S x y)) a b u)
    (hr' : Payload.Retains p L.shows.pres U.split U.outer)
    (had : ∀ i, (L.shows.pres.boundary i).val.1.1 = U.destination S (U.canonical S x y) (p.boundary i).val.1.1)
    (hr : Payload.Retains p shows.pres U.split U.outer) :
    Q.diagram.eval = L.term.diagram.eval := by
  let A := U.canonical S x y
  apply U.eval_overlay S x y A shows.pres L.shows.pres c.exactPattern
  · intro i
    refine Prod.ext ((c.destination i).trans (had i).symm) ?_
    obtain ⟨w, h⟩ := hr i
    obtain ⟨w', h'⟩ := hr' i
    exact (congrArg Prod.snd (h.owns i rfl)).trans (congrArg Prod.snd (h'.owns i rfl)).symm
  · intro i
    obtain ⟨w, h⟩ := hr i
    obtain ⟨w', h'⟩ := hr' i
    exact same_offset h h' i rfl

theorem Checked.eval (c : U.Checked p σ loc credit y Q shows)
    {V : Type} [Fintype V] (H : U.Graph S y V) (hd : p.Directed)
    (hr : Payload.Retains p shows.pres U.split U.outer) :
    Q.diagram.eval = (U.admitted S x y (U.canonical S x y) c.valid H p hd).term.diagram.eval :=
  c.of_retains (U.admitted S x y _ c.valid H p hd)
    (U.admitted_retains S x y _ c.valid H p hd)
    (U.admitted_address S x y _ c.valid H p hd) hr

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Packing Rounds
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (data : U.rows.obj) (status : (Children.Header S.m d).obj)
    (choice : U.selectors.obj)

variable {Y : U.template.format.obj}

private theorem name_at (hy : Y = U.advance data status choice) (i l c) :
    (((U.canonical S x Y)) i l c).name = U.nameOf S ((x i).2 l) ((data i).2 l) c := by
  subst Y
  let h : B (S.m + U.childBits) := U.split.symm (i, c)
  have eq : Match.rowIndex U.window.width U.childBits
      (U.printedAt S (U.advance data status choice) (U.centerAt S i l c)) =
      (Surface.Local.Design.number U.window (((U.around data choice) i).2 l), c) := by
    change Match.rowIndex _ _ (Children.label _ (U.update data status choice) h l) = _
    rw [Children.label_at (U.update data status choice) h l]
    change (((U.update data status choice).1 (U.split h).1).2 l, (U.split h).2) = _
    rw [show U.split h = (i, c) from U.split.apply_symm_apply _]
    rfl
  simp only [canonical, original, Geometry.Outline.read, centerLabel, eq, Equiv.symm_apply_apply]
  simp only [around, Fmt.around, Fmt.expand, Fmt.zip, Neighborhood.origin]

variable {a b : Wire} {G : Diagram F a b} {Q : LocalTerm F a b U.template.scheme.h u}
    (p : S.Presentation x G) (P : U.template.Shows Y Q)

structure Origin : Prop where
  output : Y = U.advance data status choice
  directed : p.Directed
  retains : Payload.Retains p P.pres U.split U.outer
  named : ∀ e, let v := (p.boundary e).val.1.1
    (U.split (P.pres.boundary e).val.1.1.1).2 = U.childFor ((data v.1).2 v.2.1) v.2.2
  inj : ∀ i l, Set.InjOn (U.childFor ((data i).2 l)) {v | held S ((x i).2 l) v = true}
  exactSlots : ∀ v, (U.read (U.printedAt S Y v)).isSome = true ↔ v ∈ Set.range P.pres.vertex

namespace Origin
variable {S U x data status choice p P} (f : U.Origin S x data status choice p P)
include f

theorem name_iff (i l c w) : (((U.canonical S x Y)) i l c).name = some w ↔
    held S ((x i).2 l) w = true ∧ U.childFor ((data i).2 l) w = c := by
  rw [U.name_at S x data status choice f.output, nameOf]
  split_ifs with h
  · constructor
    · intro he; rw [← Option.some.inj he]; exact h.choose_spec
    · intro he
      exact congrArg some (f.inj i l h.choose_spec.1 he.1 (h.choose_spec.2.trans he.2.symm))
  · exact iff_of_false (by simp) (fun he => h ⟨w, he⟩)

theorem placed (e : slots a ⊕ slots b) :
    let v := (p.boundary e).val.1.1
    (P.pres.boundary e).val.1.1 = U.centerAt S v.1 v.2.1 (U.childFor ((data v.1).2 v.2.1) v.2.2) := by
  intro v
  apply Prod.ext
  · exact U.split.eq_symm_apply.mpr (Prod.ext (f.retains.parent e) (f.named e))
  · obtain ⟨w, c⟩ := f.retains e
    rw [c.owns e rfl]
    have he : v = p.vertex (portEnd G e) := Payload.owner p e
    exact Prod.ext (Fin.ext (c.block.trans (congrArg (fun v : S.Vtx => v.2.1.val) he.symm))) c.seat

private theorem receipt (i l c w) (he : (((U.canonical S x Y)) i l c).name = some w) :
    ∃ e, (P.pres.boundary e).val.1.1 = U.centerAt S i l c := by
  obtain ⟨hh, hc⟩ := (f.name_iff _ _ _ _).mp he
  obtain ⟨side, hs⟩ := of_decide_eq_true hh
  obtain ⟨e, hw, _⟩ := (p.extWidth_ne_zero f.directed (i, l, w) side).mp hs
  refine ⟨e, ?_⟩
  have hp := f.placed e
  dsimp only at hp
  rw [hw, hc] at hp
  exact hp

private theorem occupied (i l c w) (he : (((U.canonical S x Y)) i l c).name = some w) :
    U.childFixed S Y i c = true ∧ (((U.canonical S x Y)) i l c).live = true := by
  obtain ⟨e, hh⟩ := f.receipt i l c w he
  rw [Payload.owner] at hh
  constructor
  · change U.template.frozen Y (U.centerAt S i l c).1 = true
    rw [← hh, P.vertex]
    exact (P.frozen _).mpr ((Q.frame.keep _).mpr (Q.freeze.exterior e))
  · exact (f.exactSlots _).mpr ⟨_, hh⟩

theorem registered : U.registered S x Y (U.canonical S x Y) := by
  intro i l
  constructor
  · intro c hc
    obtain ⟨w, hw⟩ := (f.exactSlots (U.centerAt S i l c)).mp hc
    change U.template.live Y (U.centerAt S i l c).1 = true
    rw [← hw, P.vertex]
    exact (P.live _).mpr ⟨_, rfl⟩
  · intro c hc
    have hn : (((U.canonical S x Y)) i l c).name = none := by
      cases he : (((U.canonical S x Y)) i l c).name with
      | none => rfl
      | some w => exact Bool.noConfusion (hc.symm.trans (f.occupied i l c w he).2)
    let key := U.printedAt S Y (U.centerAt S i l c)
    have hk : U.read key = none := by
      change (U.read key).isSome = false at hc
      cases hk : U.read key <;> simp [hk] at *
    change Geometry.Outline.read (U.read key).isSome (((U.canonical S x Y)) i l c).name (U.engine.decode key) = _
    rw [hn]
    simp [engine, hk, Geometry.Outline.read, Geometry.Outline.empty, Star.vacant]
  · intro w hw
    refine ⟨_, (f.name_iff i l _ w).mpr ⟨hw, rfl⟩, ?_⟩
    exact fun c hc => ((f.name_iff _ _ _ _).mp hc).2.symm
  · intro c w hw
    exact ⟨((f.name_iff _ _ _ _).mp hw).1, f.occupied i l c w hw⟩
  · intro c hc side
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hc
    let key := U.printedAt S Y (U.centerAt S i l c)
    have hk : (U.read key).isSome = true := (f.occupied i l c w hw).2
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hk
    change (U.engine.decode key).peer 0 (U.ix (side, none)) = none ∧
      (U.engine.decode key).direction 0 (U.ix (side, none)) = side
    simp [engine, ha, Star.pattern, Star.desc_ext]

theorem address (e : slots a ⊕ slots b) :
    (P.pres.boundary e).val.1.1 = U.destination S (U.canonical S x Y) (p.boundary e).val.1.1 := by
  let v := (p.boundary e).val.1.1
  have hv : held S ((x v.1).2 v.2.1) v.2.2 = true := by
    apply decide_eq_true
    exact ⟨e.isRight, (p.extWidth_ne_zero f.directed v _).mpr ⟨e, rfl, rfl⟩⟩
  have he := (f.name_iff v.1 v.2.1 _ v.2.2).mpr ⟨hv, rfl⟩
  change _ = U.destination S (U.canonical S x Y) v
  rw [destination, (f.registered v.1 v.2.1).find he]
  exact f.placed e

end Origin
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly
open scoped Classical
variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj)

theorem canonical_linked (hp : ((U.template)).scheme.Proper y.1)
    (hf : ∀ (v : (U.Actors S)) s t i, (((U.template)).scheme.pattern y.1 v).peer 0 s = some (i, 0, t) →
      (((U.template)).flags y v.1 i).1 = true) : U.linked S y (U.canonical S x y) := by
  intro v b i w s t he
  have hu (v : (U.Actors S)) s (h : (((U.template)).scheme.pattern y.1 v).peer 0 s ≠ none) :
      (U.localAt S (U.canonical S x y) v).live = true := by
    rw [U.local_canonical]
    change (U.read (U.printedAt S y v)).isSome = true
    apply Option.isSome_iff_ne_none.mpr
    intro hn
    change (U.engine.decode (U.printedAt S y v)).peer 0 s ≠ none at h
    simp [engine, hn, Star.vacant] at h
  have step (v : (U.Actors S)) : (U.localAt S (U.canonical S x y) v).peer = (((U.template)).scheme.pattern y.1 v).peer 0 :=
    congrArg Geometry.Outline.peer (U.local_canonical S x y v)
  have dir (v : (U.Actors S)) : (U.localAt S (U.canonical S x y) v).direction = (((U.template)).scheme.pattern y.1 v).direction 0 :=
    congrArg Geometry.Outline.direction (U.local_canonical S x y v)
  rw [step] at he
  have ht : ((U.template)).scheme.peer y.1 ((v, b, 0), s) = some ((w, b, 0), t) := by
    unfold Scheme.peer
    rw [he]
    rfl
  obtain ⟨hr, _, hd⟩ := hp _ _ ht
  unfold Scheme.peer at hr
  obtain ⟨⟨i', o, l⟩, hl, hi⟩ := Option.map_eq_some_iff.mp hr
  have hv : ((U.template)).nav y w i' = v := congrArg (fun x => x.1.1) hi
  have hs : l = s := congrArg Prod.snd hi
  subst l
  rw [Fin.eq_zero o] at hl
  refine ⟨hf _ _ _ _ he, hu _ s (by rw [he]; exact Option.some_ne_none _), hu _ t (by rw [hl]; exact Option.some_ne_none _), ?_, i', ?_, ?_⟩
  · rw [dir, dir]; exact hd
  · exact decide_eq_true hv
  · rw [step]; exact hl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Physical
open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place Sharing item)
open scoped Classical

variable {F K X Z J I : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F} {d ℓ M r t q D k n u j z : ℕ}
  {T b c g w σ r₀ t₀ : ℕ} {W : ℝ} {P : Input F x y S.h D T (c * b) g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} {left : Order.Exterior Q.left} {right : Order.Exterior Q.right}
  {U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z}
  {a : Atlas P.Occupied P.grid.Seam S.m d S.h} {π : Palette a w q}
  {β : P.Occupied ⊕ ℕ → K} {R₀ : Reference J I (B S.k) P.Occupied P.grid.Seam Z X}
  {G : Record F (M * r) (M * t) P.Occupied P.grid.Seam K (B S.k)}
  {hm : Matches R₀.world β s G} {index : ∀ v, Y.state v ↪ ℕ} {size : P.Occupied → ℕ}
  {ext : P.Occupied → Option (B S.k) → Bool → ℕ} {old : P.V ↪ B S.m}
  {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  {tape : S.format.obj} {pres : S.Presentation tape P.diagram}
  {G₀ : (Key.share s Q).Geo P k} (B : U.Physical G₀ π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

theorem displayed : B.Displayed p (U.canonical S tape (B.record p)) where
  live i := by
    change (U.localAt S (U.canonical S tape (B.record p)) i).live = true ↔ _
    rw [U.local_canonical]
    exact B.presentAt p i
  peer i := congrArg Geometry.Outline.peer (U.local_canonical S tape (B.record p) i)

theorem away (hv : U.registered S tape (B.record p) (U.canonical S tape (B.record p)))
    (i t) (hi : (i, t) ∉ Set.range a.coord) : ((U.canonical S tape (B.record p))) i t = fun _ => Geometry.Outline.empty := by
  funext c
  apply (hv i t).vacant
  apply Bool.eq_false_iff.mpr
  intro h
  let v := U.centerAt S i t c
  have ho : (U.localAt S (U.canonical S tape (B.record p)) v).live = true := by rw [U.local_center]; exact h
  obtain ⟨l, hl⟩ := ((B.displayed p (tape := tape)).live v).mp ho
  obtain ⟨h₁, h₂⟩ := B.address p l
  rw [hl] at h₁ h₂
  have ee := congrArg Prod.fst h₁
  change (U.split (U.split.symm (i, c))).1 = _ at ee
  rw [U.split.apply_symm_apply] at ee
  exact hi ⟨_, Prod.ext ee.symm h₂.symm⟩

theorem linked (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap) :
    U.linked S (B.record p) (U.canonical S tape (B.record p)) :=
  U.canonical_linked S tape (B.record p) (B.frame p hw).proper (B.flagged p hw)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Physical
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Rounds Packing Coloring Finset
open scoped Classical
variable {F V : Type} [Fintype V] {x y : Wire} {w d e k h T D u g R C ℓ n f : ℕ} {W : ℝ}
  {P : Input F x y h D T R g W} {Q : LocalTerm F x y h u}
  {a : V → Blueprint w d e k} {fixed : V → B w → Bool} (H : Support V a fixed Q)
  (he : ∀ i j, portEnd Q.diagram i = portEnd Q.diagram j ↔ portEnd P.diagram i = portEnd P.diagram j)

omit [Fintype V] in
theorem Support.amount (v : Q.diagram.V) :
    Q.charge v = (H.cellTag v).toll * u + (extLoad Q.diagram v : ℝ) := H.charge v

omit [Fintype V] in
theorem Support.core (v : Q.freeze.Core) : Q.charge v.val = ((H.cellTag v.val).toll : ℝ) * u := by
  have h : extLoad Q.diagram v.val = 0 := by
    unfold extLoad
    let : IsEmpty {i // portEnd Q.diagram i = v.val} :=
      ⟨fun i => v.property (i.property ▸ Q.freeze.exterior i.val)⟩
    exact Fintype.card_eq_zero
  rw [H.amount, h, Nat.cast_zero, add_zero]

def overhead (g C : ℕ) := 103 + 8 * C + 2 * squareConstant g

include H he in
theorem Support.concentrated (hD : 0 < D)
    (hc : Fintype.card Q.V ≤ D ^ C * Fintype.card P.V)
    (hd : ∀ i, (Q.frame.C i).card ≤ 3) (hf : ∀ i, (Q.frame.N i).card ≤ D ^ C)
    (hl : Totals a fixed D T u C n g W) {credits : V → Credits g ℓ D f}
    (hq : ∀ v, Quota C n (T / u) (fixed v) (a v) (credits v)) :
    Concentrated P Q (overhead g C) n ℓ := by
  let E := overhead g C
  have hW : 0 ≤ W := le_trans (by positivity) P.occupied
  have hpow : D ^ C ≤ D ^ E := Nat.pow_le_pow_right hD (by unfold E overhead; omega)
  have hc₀ : (3 : ℝ) ≤ E := by exact_mod_cast (show 3 ≤ E by unfold E overhead; omega)
  have hc₁ : (100 : ℝ) + 2 * C ≤ E := by exact_mod_cast (show 100 + 2 * C ≤ E by unfold E overhead; omega)
  have hc₂ : (2 : ℝ) * (squareConstant g + 1) ≤ E := by
    exact_mod_cast (show 2 * (squareConstant g + 1) ≤ E by unfold E overhead; omega)
  have hc₃ : (8 : ℝ) * C ≤ E := by exact_mod_cast (show 8 * C ≤ E by unfold E overhead; omega)
  refine ⟨hc.trans (Nat.mul_le_mul_right _ hpow), fun i => (hd i).trans (by exact_mod_cast hc₀),
    fun i => (hf i).trans hpow, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (hl.count.trans (mul_le_mul_of_nonneg_right hc₀ hW))
    gcongr
    exact H.count
  · intro v
    have hv := (hq (H.addr v.val).1).large _ ((H.frozen _).mp v.property)
    have aux (k : ℕ) : k * (T / u) * u ≤ k * T := by rw [mul_assoc]; gcongr; exact Nat.div_mul_le_self ..
    have ha : ((H.cellTag v.val).toll : ℝ) * u ≤ 2 * C * D * T := by
      exact_mod_cast (Nat.mul_le_mul_right u hv).trans (aux _)
    rw [H.amount]
    calc
      _ ≤ (2 : ℝ) * C * D * T + (100 : ℝ) * D * T := add_le_add ha (extLoad_max P Q.diagram he v.val)
      _ = (100 + 2 * (C : ℝ)) * D * T := by ring
      _ ≤ _ := by gcongr
  · have s : (∑ i : Q.freeze.Fixed, ((H.cellTag i.val).toll : ℝ) ^ 2) * (u : ℝ) ^ 2 ≤ squareConstant g * W * T :=
      (mul_le_mul_of_nonneg_right H.square (sq_nonneg _)).trans hl.square
    have r := (Support.partial_square (Q := Q) (fun i => (extLoad Q.diagram i : ℝ))).trans
      (extLoad_squares P Q.diagram he)
    have aux (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith only [sq_nonneg (x - y)]
    calc
      _ ≤ ∑ i : Q.freeze.Fixed, 2 * ((((H.cellTag i.val).toll : ℝ) * u) ^ 2 + (extLoad Q.diagram i.val : ℝ) ^ 2) := by
        apply sum_le_sum
        intro i _
        rw [H.amount]
        exact aux ..
      _ ≤ 2 * ((squareConstant g : ℝ) * W * T + W * T) := by
        simp only [←mul_sum, sum_add_distrib, mul_pow, ←sum_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add s r) (by norm_num)
      _ = 2 * ((squareConstant g : ℝ) + 1) * W * T := by ring
      _ ≤ _ := by gcongr
  · intro v
    have hm := (hq (H.addr v.val).1).small _ (Bool.eq_false_iff.mpr (mt (H.frozen _).mpr v.property))
    have ht := (Nat.mul_le_mul_right u hm).trans (Nat.div_mul_le_self T u)
    rw [H.core v, mul_right_comm]
    exact_mod_cast ht
  · simp only [H.core, ←sum_mul]
    exact ((mul_le_mul_of_nonneg_right H.mobile (Nat.cast_nonneg _)).trans hl.mobile).trans (by gcongr)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Geometry Rounds
open scoped Classical
variable {F Z V : Type} [Field F] [Finite Z] (S : Scheme F)
    {d e M r t q D k n u j z : ℕ} (U : Printer F Z (B S.k) S.m d S.h e M r t q D k n u j z)
    (loc : V ↪ B S.m × B S.h)

def complete (a : V → U.Blueprint S) : U.Matrix S :=
  fun i b => Function.extend loc a (fun _ _ => Geometry.Outline.empty) (i, b)

omit [Field F] [Finite Z] in
theorem complete_here (a : V → U.Blueprint S) (i : V) :
    U.complete S loc a (loc i).1 (loc i).2 = a i := loc.injective.extend_apply _ _ _

omit [Field F] [Finite Z] in
theorem complete_vacant (a : V → U.Blueprint S) {i b} (h : (i, b) ∉ Set.range loc) :
    U.complete S loc a i b = fun _ => Geometry.Outline.empty := Function.extend_apply' _ _ _ h

omit [Field F] [Finite Z] in
theorem complete_of_vacant (a : U.Matrix S)
    (h : ∀ i b, (i, b) ∉ Set.range loc → a i b = fun _ => Geometry.Outline.empty) :
    U.complete S loc (fun i => a (loc i).1 (loc i).2) = a := by
  let r := fun i => a (loc i).1 (loc i).2
  have he (v : B S.m × B S.h) : U.complete S loc r v.1 v.2 = a v.1 v.2 := by
    by_cases hv : v ∈ Set.range loc
    · obtain ⟨w, rfl⟩ := hv
      exact U.complete_here S loc r w
    · rw [U.complete_vacant S loc _ hv, h _ _ hv]
  exact funext fun i => funext fun t => he (i, t)

theorem complete_support (a : V → U.Blueprint S) (v : U.Actors S)
    (h : (U.localAt S (U.complete S loc a) v).live = true) :
    ((U.split v.1).1, v.2.1) ∈ Set.range loc := by
  by_contra he
  unfold localAt at h
  rw [U.complete_vacant S loc _ he] at h
  cases h

abbrev Tag (g σ p : ℕ) := U.Blueprint S × Credits g σ D p

variable {g σ p : ℕ} [Fintype V]

def passes (part : Fin p → V → V) (E H : V → ℕ) (K : ℕ)
    (x : S.format.obj) (y : U.template.format.obj) (a : V → U.Tag S g σ p) : Prop :=
  U.Valid S x y (U.complete S loc (fun i => (a i).1)) ∧
    Credits.Check part (fun i => (a i).2) E H ∧
    ∀ i, Quota (Input.terminalExponent g σ) n K U.fixedChild (a i).1 (a i).2

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Design
open Assembly Coloring
variable (a : Design) {F N A : Type} {e k : ℕ}

def previous (x : B (a.nextWidth e k)) : B e :=
  ((number (a.observed e k)).symm x 0 0).1

theorem previous_update (p : (a.port e).obj) (c : (a.selectors k).obj) (v : B a.m × B a.h) :
    a.previous (((a.update p c) v.1).2 v.2) = (p v.1).2 v.2 := by
  simp only [previous, update, Fmt.update, Equiv.symm_apply_apply, around, Fmt.around, Fmt.expand,
    Fmt.zip, Neighborhood.origin]

variable [Field F] [Fintype F] [ExpChar F a.p] (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (menu : a.Menu F N A e) (k : ℕ)

def historyRow : (i : ℕ) → i ≤ a.waves → B (a.widthAt e k i) → Fin (i + 1) → a.row F N
  | 0, _, x => fun _ => (menu x).2
  | i + 1, hi, x => Fin.snoc (historyRow i (Nat.le_of_succ_le hi) (a.previous x))
      (a.menuAt hF menu k (i + 1) hi x).2

theorem historyRow_last {i : ℕ} (hi : i ≤ a.waves) (x : B (a.widthAt e k i)) :
    a.historyRow hF menu k i hi x (Fin.last i) = (a.menuAt hF menu k i hi x).2 := by
  cases i with
  | zero => rfl
  | succ i => exact Fin.snoc_last ..

theorem historyRow_path (p : (a.port e).obj) {i : ℕ} (hi : i ≤ a.waves)
    (c : Fin i → (a.selectors k).obj) (v : B a.m × B a.h) (j : Fin (i + 1)) :
    a.historyRow hF menu k i hi ((a.path p i c v.1).2 v.2) j =
      (a.menuAt hF menu k j.val ((Nat.le_of_lt_succ j.isLt).trans hi)
        ((a.path p j.val (c ∘ Fin.castLE (Nat.le_of_lt_succ j.isLt)) v.1).2 v.2)).2 := by
  induction i with
  | zero => rw [Fin.eq_zero j]; rfl
  | succ i ih =>
    induction j using Fin.lastCases with
    | last => exact a.historyRow_last hF menu k hi _
    | cast j =>
      simp only [historyRow, Fin.snoc_castSucc, path, previous_update]
      exact ih (Nat.le_of_succ_le hi) (Fin.init c) j

def credits (g ℓ D : ℕ) (raw : B (a.widthAt e k a.waves)) : Geometry.Credits g ℓ D a.waves :=
  let row := a.historyRow hF menu k a.waves le_rfl raw
  Geometry.Credits.issue g ℓ D a.waves (a.chart * a.H)
    (fun i => Metadata.energyCre (row i) a.chart a.H a.g)
    (fun i => Metadata.timeCre (row i) a.chart a.H a.U)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Design
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Coloring

abbrev indexWidth (X : Type) := Nat.clog 2 (Nat.card X)

def labelCode (X : Type) [Fintype X] : X ↪ (Fin (indexWidth X) → Bool) :=
  Layout.binaryCode X _ (by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.le_pow_clog (by decide) _)

abbrev Pin (k : ℕ) (A I W : Type) := B k ⊕ Fin (indexWidth A) ⊕ (I × W)

variable {k : ℕ} {A I T W : Type} [Fintype A] (tcode : T ↪ (W → Bool))

def encode (e : B k → Bool) (a : A) (t : I → T) : Pin k A I W → Bool
  | .inl i => e i
  | .inr (.inl j) => labelCode A a j
  | .inr (.inr (i, j)) => tcode (t i) j

theorem exists_formula [Fintype I] [Fintype W] (pred : (B k → Bool) → A → (I → T) → Prop)
    {n : ℕ} (hn : Fintype.card (Pin k A I W) ≤ n) :
    ∃ p : BitFormula (Pin k A I W), p.cost ≤ (3 * n + 2) * 2 ^ n + 1 ∧
      ∀ e a t, p.eval (encode tcode e a t) = true ↔ pred e a t := by
  classical
  obtain ⟨p, hp, hc⟩ := bool_formula fun x =>
    decide (∃ e a t, encode tcode e a t = x ∧ pred e a t)
  refine ⟨p, hc.trans (by gcongr), fun e a t => ?_⟩
  simp only [hp, decide_eq_true_eq]
  refine ⟨?_, fun h => ⟨e, a, t, rfl, h⟩⟩
  rintro ⟨e', a', t', h, h'⟩
  have he : e' = e := funext fun i => congrFun h (.inl i)
  have ha : a' = a := (labelCode A).injective (funext fun j => congrFun h (.inr (.inl j)))
  have ht : t' = t := funext fun i =>
    tcode.injective (funext fun j => congrFun h (.inr (.inr (i, j))))
  simpa only [he, ha, ht] using h'

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Geometry
variable {F Z : Type} (S : Scheme F)
  {d e M r t q D k n u j z : ℕ} (U : Printer F Z (B S.k) S.m d S.h e M r t q D k n u j z)

abbrev bluePins := B U.childBits × slots (word (U.planBits S))

def blueCode : U.Blueprint S ↪ (U.bluePins S → Bool) where
  toFun a i := (Format.addr (U.planBits S)).code (indexCode (U.Outline S) (a i.1)) i.2
  inj' _ _ h := funext fun c => (indexCode (U.Outline S)).injective
    ((Format.addr (U.planBits S)).code.injective (funext fun i => congrFun h (c, i)))

variable (g σ p : ℕ)

abbrev tagPins := U.bluePins S ⊕ Fin (indexWidth (Credits g σ D p))

def tagWidth := 2 ^ U.childBits * U.planBits S + indexWidth (Credits g σ D p)

theorem tagSize : Fintype.card (U.tagPins S g σ p) = U.tagWidth S g σ p := by
  simp only [tagPins, bluePins, tagWidth, B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]

def tagCode : U.Tag S g σ p ↪ (U.tagPins S g σ p → Bool) where
  toFun a := Sum.elim (U.blueCode S a.1) (labelCode _ a.2)
  inj' _ _ h := Prod.ext
    ((U.blueCode S).injective (funext fun i => congrFun h (.inl i)))
    ((labelCode _).injective (funext fun i => congrFun h (.inr i)))

theorem tagCode_blue (a : U.Tag S g σ p) :
    U.tagCode S g σ p a ∘ Sum.inl = U.blueCode S a.1 := rfl

theorem valid_formula :
    let b := U.tagWidth S g σ p
    ∃ f : BitFormula (U.tagPins S g σ p), f.cost ≤ (3 * b + 2) * 2 ^ b + 1 ∧
      ∀ t, f.eval t = true ↔ ∃ u, U.tagCode S g σ p u = t := by
  classical
  obtain ⟨f, hf, hc⟩ := bool_formula fun t => decide (∃ u, U.tagCode S g σ p u = t)
  rw [tagSize] at hc
  exact ⟨f, hc, fun t => by simp only [hf, decide_eq_true_eq]⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Geometry
open scoped Classical
variable {F Z V : Type} [Field F] [Finite Z] (S : Scheme F)
  {d e M r t q D k n u j z : ℕ} (U : Printer F Z (B S.k) S.m d S.h e M r t q D k n u j z)
  (loc : V ↪ B S.m × B S.h) (y : U.template.format.obj)

abbrev Contacts := B U.childBits × B U.template.scheme.d

def targetCell (v : V) (i : U.Contacts S) : B S.m × B S.h :=
  ((U.split (U.template.nav y (U.split.symm ((loc v).1, i.1)) i.2)).1, (loc v).2)

def linksAt (v : V) (a : U.Blueprint S) (next : U.Contacts S → U.Blueprint S) : Prop :=
  ∀ c j,
    let v' := U.split.symm ((loc v).1, c)
    let w := U.template.nav y v' j
    Geometry.Outline.Contact (a c) (next (c, j) (U.split w).2) j (U.template.flags y v' j).1
      (fun k => decide (U.template.nav y w k = v'))

def validAt (v : V) (eligible : B S.k → Bool) (a : U.Blueprint S)
    (next : U.Contacts S → U.Blueprint S) : Prop :=
  Geometry.Blueprint.Register a U.outer eligible (U.childLive S y (loc v).1) (U.childFixed S y (loc v).1) ∧
  U.linksAt S loc y v a next

def vacantHeld (x : S.format.obj) : Prop :=
  ∀ i b, (i, b) ∉ Set.range loc → ∀ l, held S ((x i).2 b) l = false

theorem valid_complete (x : S.format.obj) (hv : vacantHeld S loc x) (a : V → U.Blueprint S) :
    U.Valid S x y (U.complete S loc a) ↔ ∀ v,
      U.validAt S loc y v (held S ((x (loc v).1).2 (loc v).2)) (a v)
        (fun i => let w := U.targetCell S loc y v i; U.complete S loc a w.1 w.2) := by
  let A := U.complete S loc a
  have here (v : V) (c : B U.childBits) :
      U.localAt S A (U.split.symm ((loc v).1, c), (loc v).2, 0) = a v c := by
    rw [localAt, Equiv.apply_symm_apply]
    exact congrFun (U.complete_here S loc a v) c
  constructor
  · intro h v
    have hr := h.1 (loc v).1 (loc v).2
    rw [U.complete_here] at hr
    refine ⟨hr, fun c i => ?_⟩
    have hj := h.2 (U.split.symm ((loc v).1, c)) (loc v).2 i
    rw [← here v c]
    exact hj
  · intro h
    constructor
    · intro i b
      by_cases he : (i, b) ∈ Set.range loc
      · obtain ⟨v, he⟩ := he
        have hr := (h v).1
        rw [← U.complete_here S loc a v, he] at hr
        exact hr
      rw [U.complete_vacant S loc _ he]
      constructor <;> simp [Geometry.Outline.empty, hv i b he]
    · intro p b i
      by_cases he : ((U.split p).1, b) ∈ Set.range loc
      · obtain ⟨v, he⟩ := he
        let c := (U.split p).2
        have hj := (h v).2 c i
        rw [← here v c] at hj
        simp only [targetCell, he, c, Prod.mk.eta, Equiv.symm_apply_apply] at hj
        exact hj
      change Geometry.Outline.Contact (U.complete S loc a (U.split p).1 b (U.split p).2) _ _ _ _
      rw [U.complete_vacant S loc _ he]
      simp [Geometry.Outline.Contact, Geometry.Outline.empty]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry.Credits
open Rounds.Input
variable {g σ D p : ℕ}

abbrev Caps (g σ D p : ℕ) := Fin (energyLimit g D p + 1) × Fin (timeLimit g σ D + 1)

def caps (g σ D p E H : ℕ) : Caps g σ D p :=
  (⟨min E _, Nat.lt_succ_of_le (min_le_right E _)⟩,
   ⟨min H _, Nat.lt_succ_of_le (min_le_right H _)⟩)

theorem le_caps (z : Credits g σ D p) (E H : ℕ) :
    (z.power 0 ≤ (caps g σ D p E H).1.val ∧ z.time 0 ≤ (caps g σ D p E H).2.val) ↔
      z.power 0 ≤ E ∧ z.time 0 ≤ H := by
  have he := Nat.le_of_lt_succ (z 0).1.isLt
  have ht := Nat.le_of_lt_succ (z 0).2.isLt
  simp only [caps, power, time, le_min_iff, he, ht, and_true]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry.Credits

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Geometry Surface.Local Rounds
open scoped Classical
variable {F Z N A : Type} [Field F] [Finite Z] (S : Scheme F)
    {d e M r t q D k n u j z g σ : ℕ} (U : Printer F Z (B S.k) S.m d S.h e M r t q D k n u j z)
    {cfg : Design} {x₀ y₀ : Wire} (w : Scenario F N A cfg x₀ y₀)
    (loc : w.V ↪ B S.m × B S.h) (y : U.template.format.obj)

abbrev Queries (v : w.V) := Unit ⊕ U.Contacts S ⊕ w.Ball v

def query (v : w.V) : U.Queries S w v → Option w.V
  | .inl _ => some v
  | .inr (.inl i) => Function.extend loc some (fun _ => none) (U.targetCell S loc y v i)
  | .inr (.inr i) => some i.val

abbrev blankTag (g σ p : ℕ) : U.Tag S g σ p := (fun _ => Outline.empty, fun _ => (0, 0))

def samples (a : w.V → U.Tag S g σ cfg.waves) (v : w.V) (i : U.Queries S w v) :=
  (U.query S w loc y v i).elim (U.blankTag S g σ cfg.waves) a

private theorem sample_next (a : w.V → U.Tag S g σ cfg.waves) (v : w.V) (i : U.Contacts S) :
    (U.samples S w loc y a v (.inr (.inl i))).1 =
      let x := U.targetCell S loc y v i
      U.complete S loc (fun j => (a j).1) x.1 x.2 := by
  simp only [samples, query]
  generalize U.targetCell S loc y v i = x
  by_cases hx : x ∈ Set.range loc
  · obtain ⟨j, rfl⟩ := hx
    rw [loc.injective.extend_apply, U.complete_here]
    rfl
  · rw [Function.extend_apply' _ _ _ hx, U.complete_vacant S loc _ hx]
    rfl

def examine (K : ℕ) (v : w.V) (eligible : B S.k → Bool) (c : Credits.Caps g σ D cfg.waves)
    (a : U.Queries S w v → U.Tag S g σ cfg.waves) : Prop :=
  U.validAt S loc y v eligible (a (.inl ())).1 (fun i => (a (.inr (.inl i))).1) ∧
  w.checkAt v (fun i => (a (.inr (.inr i))).2) c.1.val c.2.val ∧
  Quota (Input.terminalExponent g σ) n K U.fixedChild (a (.inl ())).1 (a (.inl ())).2

theorem passes_iff (K : ℕ) (E H : w.V → ℕ) (x : S.format.obj) (hv : vacantHeld S loc x)
    (a : w.V → U.Tag S g σ cfg.waves) :
    U.passes S loc w.loc E H K x y a ↔ ∀ v, U.examine S w loc y K v
      (held S ((x (loc v).1).2 (loc v).2)) (Credits.caps g σ D cfg.waves (E v) (H v))
      (U.samples S w loc y a v) := by
  unfold passes
  rw [U.valid_complete S loc y x hv, w.check_iff]
  simp only [examine, sample_next]
  simp only [samples, query, Option.elim_some, Scenario.checkAt, Credits.localCheck, Credits.le_caps,
    forall_and]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Geometry SphereScale Finset
open scoped Classical

abbrev CapSeat (ℓ D : ℕ) := Fin (probes ℓ D + 1) × Bool
abbrev CapData (ℓ D : ℕ) := Fin (100 * D) → CapSeat ℓ D
abbrev CapPins (ℓ D : ℕ) := Fin (100 * D) × Fin (indexWidth (CapSeat ℓ D))

def capCode {ℓ D : ℕ} : CapData ℓ D ↪ (CapPins ℓ D → Bool) where
  toFun s i := labelCode _ (s i.1) i.2
  inj' _ _ h := funext fun i => (labelCode _).injective (funext fun j => congrFun h (i, j))

private def pad {α : Type} {n k : ℕ} (z : α) (s : Fin n → α) (i : Fin k) :=
  if h : i.val < n then s ⟨i.val, h⟩ else z

private theorem sum_pad {α : Type} {n k : ℕ} (h : n ≤ k) (z : α) (s : Fin n → α)
    (f : α → ℕ) (hf : f z = 0) : ∑ i : Fin k, f (pad z s i) = ∑ i, f (s i) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp [pad, hf]

variable {F : Type} {x y : Wire} {h D T b d g ℓ m : ℕ} {W : ℝ}
    (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d)

private def seatData (v : P.Occupied) (i : Fin (P.grid.stations v).card) : CapSeat ℓ D :=
  let u := P.grid.label v i
  (⟨(P.grid.uses u).card, Nat.lt_succ_of_le (P.maxPackets sc u)⟩, decide (¬ P.mobile u))

def capData (v : P.Occupied) : CapData ℓ D := pad (0, false) (P.seatData sc v)

def capEnergy (g m b d waves : ℕ) (z : CapData ℓ D) : ℕ :=
  let H := SphereScale.energy ℓ D (d * b)
  let packets := ∑ i, (d * b) * (8 * (z i).1.val ^ 2)
  clip waves (m * H) ((1 + 4 * g) * (reserve D b d (probes ℓ D) m H + m * packets))

def capTime (g : ℕ) (z : CapData ℓ D) : ℕ :=
  D ^ 5 * (1 + ∑ i, if (z i).2 then 1 else 0) + budget g * D ^ 2

theorem cap_energy (v : P.Occupied) (waves : ℕ) :
    capEnergy g m b d waves (P.capData sc v) = P.initialEnergyTokens ℓ m waves v := by
  let f (s : CapSeat ℓ D) := (d * b) * (8 * s.1.val ^ 2)
  have he : (∑ i, f (P.capData sc v i)) =
      ∑ i : Fin (P.grid.stations v).card, (d * b) * (8 * (P.grid.width v (Fin.castAdd _ i)) ^ 2) := by
    unfold capData
    rw [sum_pad (P.stations_bound v) _ _ _ (by simp [f])]
    simp only [f, seatData, Grid.width, Grid.mark_label]
  exact congrArg (fun e => clip waves (m * SphereScale.energy ℓ D (d * b))
    ((1 + 4 * g) * (reserve D b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b)) + m * e))) he

theorem cap_time (v : P.Occupied) :
    capTime g (P.capData sc v) = P.initialTimeTokens v := by
  let f (s : CapSeat ℓ D) := if s.2 then 1 else 0
  have he : (∑ i, f (P.capData sc v i)) = ∑ u ∈ P.grid.stations v, if ¬ P.mobile u then 1 else 0 := by
    unfold capData
    rw [sum_pad (P.stations_bound v) _ _ _ (by simp [f]), ← sum_coe_sort (P.grid.stations v),
      ← (Grid.number P.grid.stationRank (P.grid.stations v)).sum_comp]
    apply sum_congr rfl
    intro i _
    change (if decide (¬P.mobile (P.grid.label v i)) then 1 else 0) =
      (if ¬P.mobile (P.grid.label v i) then 1 else 0)
    by_cases hi : P.mobile (P.grid.label v i) <;> simp [hi]
  exact congrArg (fun t => D ^ 5 * (1 + t) + budget g * D ^ 2) he

def capCost (g ℓ D waves : ℕ) : ℕ :=
  indexWidth (Credits.Caps g ℓ D waves) *
    ((3 * Fintype.card (CapPins ℓ D) + 2) * Fintype.card (CapData ℓ D) + 1)

theorem cap_formulas (g ℓ D m b d waves : ℕ) :
    ∃ f : Fin (indexWidth (Credits.Caps g ℓ D waves)) → BitFormula (CapPins ℓ D),
      (∑ i, (f i).cost) ≤ capCost g ℓ D waves ∧
      ∀ {F : Type} {x y : Wire} {h T : ℕ} {W : ℝ}
        (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d) (v : P.Occupied) i,
        (f i).eval (capCode (P.capData sc v)) = labelCode _ (Credits.caps g ℓ D waves
          (P.initialEnergyTokens ℓ m waves v) (P.initialTimeTokens v)) i := by
  let out (z : CapData ℓ D) := labelCode _ (Credits.caps g ℓ D waves (capEnergy g m b d waves z) (capTime g z))
  choose f hf hc using fun i => finite_formula capCode (fun z => out z i)
  refine ⟨f, ?_, fun P sc v i => ?_⟩
  · simpa only [capCost, sum_const, card_fin, Nat.nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => hc i)
  · rw [hf]
    unfold out
    rw [cap_energy, cap_time]

theorem local_caps (waves : ℕ) :
    ∃ f : Fin (indexWidth (Credits.Caps g ℓ D waves)) → BitFormula (CapPins ℓ D),
      (∑ i, (f i).cost) ≤ capCost g ℓ D waves ∧
      ∀ (v : P.Occupied) i, (f i).eval (capCode (P.capData sc v)) =
        labelCode _ (Credits.caps g ℓ D waves (P.initialEnergyTokens ℓ m waves v) (P.initialTimeTokens v)) i := by
  obtain ⟨f, hf, h⟩ := cap_formulas g ℓ D m b d waves
  exact ⟨f, hf, h P sc⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Geometry Surface.Local
open scoped Classical
variable {F Z N A : Type} [Field F] [Finite Z] (S : Scheme F)
  {d e M r t q D k n u j z : ℕ} (U : Printer F Z (B S.k) S.m d S.h e M r t q D k n u j z)

def checkWidth (g σ : ℕ) (cfg : Design) :=
  2 ^ S.k + indexWidth (Credits.Caps g σ D cfg.waves) +
    (1 + 2 ^ U.childBits * 2 ^ U.template.scheme.d + 2 ^ ((cfg.d + 1) * (cfg.U + 1))) * U.tagWidth S g σ cfg.waves

variable {cfg : Design} {x₀ y₀ : Wire} (w : Scenario F N A cfg x₀ y₀) (g σ : ℕ)

abbrev checkPins (v : w.V) :=
  Geometry.Pin S.k (Credits.Caps g σ D cfg.waves) (U.Queries S w v) (U.tagPins S g σ cfg.waves)

theorem check_size (v : w.V) : Fintype.card (U.checkPins S w g σ v) ≤ U.checkWidth S g σ cfg := by
  rw [checkWidth, ← U.tagSize]
  simp only [checkPins, Geometry.Pin, Queries, Contacts, B, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, Fintype.card_fin, add_assoc]
  gcongr
  exact w.card_ball v

variable {g σ} (loc : w.V ↪ B S.m × B S.h) (y : U.template.format.obj)

def checkInputs (E H : w.V → ℕ) (x : S.format.obj) (a : w.V → U.Tag S g σ cfg.waves)
    (v : w.V) : U.checkPins S w g σ v → Bool :=
  Geometry.encode (U.tagCode S g σ cfg.waves) (held S ((x (loc v).1).2 (loc v).2)) (Credits.caps g σ D cfg.waves (E v) (H v))
    (U.samples S w loc y a v)

theorem passes_binary (K : ℕ) :
    let b := U.checkWidth S g σ cfg
    ∃ f : ∀ v, BitFormula (U.checkPins S w g σ v),
      (∀ v, (f v).cost ≤ (3 * b + 2) * 2 ^ b + 1) ∧
      ∀ (E H : w.V → ℕ) (x : S.format.obj), vacantHeld S loc x → ∀ a : w.V → U.Tag S g σ cfg.waves,
        U.passes S loc w.loc E H K x y a ↔ ∀ v, (f v).eval (U.checkInputs S w loc y E H x a v) = true := by
  choose f hf he using fun v => Geometry.exists_formula (U.tagCode S g σ cfg.waves)
    (U.examine S w loc y K v) (U.check_size S w g σ v)
  refine ⟨f, hf, fun E H x hv a => ?_⟩
  rw [U.passes_iff S w loc y K E H x hv]
  exact forall_congr' fun v => (he v _ _ _).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring
variable {F Z V : Type} [Field F] [Finite Z] (S : Scheme F)
  {d e M r t q D k n u j z : ℕ} (U : Printer F Z (B S.k) S.m d S.h e M r t q D k n u j z)

theorem passes_advance [Fintype V] (loc : V ↪ B S.m × B S.h) {g σ p : ℕ}
    (part : Fin p → V → V) (E H : V → ℕ) (K : ℕ) (x : S.format.obj)
    (a : V → U.Tag S g σ p) {data data' : U.rows.obj}
    (status : (Children.Header S.m d).obj) (c c' : U.selectors.obj)
    (h : ∀ i, (data i).1 = (data' i).1) :
    U.passes S loc part E H K x (U.advance data status c) a ↔
      U.passes S loc part E H K x (U.advance data' status c') a := by
  have he : Children.tape (U.update data status c) = Children.tape (U.update data' status c') :=
    Prod.ext (funext h) rfl
  unfold advance Children.write
  erw [he]
  rfl

theorem nav_reach (data : U.rows.obj) (status : (Children.Header S.m d).obj)
    (c : U.selectors.obj) (v : B U.template.scheme.m) (i : B U.template.scheme.d) :
    Neighborhood.Reach (fun j => (data j).1) 1 (U.split v).1
      (U.split (U.template.nav (U.advance data status c) v i)).1 := by
  let r := Children.entries U.slot U.dyadic U.large U.chunks U.degree
    (Children.tape (U.update data status c))
  let p := ((r.2 v).2 i).2
  change Neighborhood.Reach _ 1 _ (U.split (U.split.symm
    (History.Reset.Child.follow r.1 (U.split v).1 p.1, p.2))).1
  rw [Equiv.apply_symm_apply]
  unfold History.Reset.Child.follow
  split
  · exact Neighborhood.mem.mp ⟨_, rfl⟩
  · exact Neighborhood.Reach.refl ..

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] {N t t' : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  {g : b.Ports t} {g' : c.Ports t'} {z : b.Request A → ℕ} {z' : c.Request A → ℕ}

def Match.Stocks (r : Match A b c s v) (z : b.Request A → ℕ) (z' : c.Request A → ℕ) : Prop :=
  ∀ (j : Near b s) (x : (b.code j.1).Req A) (x' : (c.code (r.near j).1).Req A),
    HEq x x' → z (b.request A j.1 x) = z' (c.request A (r.near j).1 x')

def assigned (g : b.Ports t) (z : b.Request A → ℕ) (j : Near b s) (x : (b.code j.1).Req A) :=
  if (b.depot A g (b.request A j.1 x)).1 = j.1 then z (b.request A j.1 x) else 0

abbrev SupplyUnit (g : b.Ports t) (z : b.Request A → ℕ) (s : I) :=
  Σ j : Near b s, Σ x : (b.code j.1).Req A, Fin (assigned g z j x)

namespace SupplyUnit

variable (u : SupplyUnit g z s)

def req := b.request A u.1.1 u.2.1

theorem depot : b.depot A g u.req = ⟨u.1.1, u.2.1⟩ := by
  have ha := u.2.2.pos
  unfold assigned at ha
  split at ha
  · rename_i he
    have hh := (b.depot_spec A g u.req).1
    change (b.depot A g u.req).1 = _ at he
    generalize b.depot A g u.req = w at *
    rcases w with ⟨i, x⟩
    change i = _ at he
    subst i
    have h : b.assign A _ (.inl x) = b.assign A _ (.inl u.2.1) := congrArg Sum.inl hh
    rw [Sum.inl.inj (b.assign_injective A _ h)]
  · exact (Nat.lt_irrefl _ ha).elim

def copy : Fin (z u.req) :=
  Fin.cast (ite_eq_left (congrArg Sigma.fst (depot u))) u.2.2

def unit : Units A b z := ⟨u.req, u.copy⟩

theorem injective : Function.Injective (unit : SupplyUnit g z s → Units A b z) := by
  rintro ⟨⟨i, a⟩, x, k⟩ ⟨⟨i', a'⟩, x', k'⟩ h
  have he := congrArg (fun p : Units A b z => b.depot A g p.1) h
  simp only [unit, depot] at he
  have hi : i = i' := congrArg Sigma.fst he
  subst i'
  have ha : a = a' := Subtype.ext ((b.name i).injective (a.property.trans a'.property.symm))
  subst a'
  have hx : x = x' := eq_of_heq (Sigma.mk.inj he).2
  subst x'
  have hk : k = k' := Fin.ext (congrArg (fun p : Units A b z => p.2.val) h)
  rw [hk]

theorem exists_unit (w : Units A b z) (h : ∃ i, b.name (b.depot A g w.1).1 i = s) :
    ∃ u : SupplyUnit g z s, u.unit = w := by
  have he := (b.depot_spec A g w.1).1
  generalize hd : b.depot A g w.1 = j at h he
  rcases j with ⟨j, x⟩
  rcases w with ⟨w, k⟩
  change b.request A j x = w at he
  subst w
  obtain ⟨i, hi⟩ := h
  let l : Near b s := ⟨j, ⟨i, hi⟩⟩
  have hk : assigned g z l x = z (b.request A j x) := ite_eq_left (congrArg Sigma.fst hd)
  exact ⟨⟨l, x, Fin.cast hk.symm k⟩, rfl⟩

theorem prod_units {P : Type} [CommMonoid P] (f : Units A b z → P)
    (hf : ∀ w, (∀ i, b.name (b.depot A g w.1).1 i ≠ s) → f w = 1) :
    ∏ w, f w = ∏ u : SupplyUnit g z s, f u.unit := by
  let e : SupplyUnit g z s ↪ Units A b z := ⟨unit, injective⟩
  change _ = ∏ u, f (e u)
  rw [← prod_map]
  symm
  refine prod_subset (subset_univ _) fun w _ hw => hf w fun i hi => ?_
  obtain ⟨u, rfl⟩ := exists_unit w ⟨i, hi⟩
  exact hw (mem_map_of_mem e (mem_univ u))

theorem sum_units {P : Type} [AddCommMonoid P] (f : Units A b z → P)
    (hf : ∀ w, (∀ i, b.name (b.depot A g w.1).1 i ≠ s) → f w = 0) :
    ∑ w, f w = ∑ u : SupplyUnit g z s, f u.unit := by
  let e : SupplyUnit g z s ↪ Units A b z := ⟨unit, injective⟩
  change _ = ∑ u, f (e u)
  rw [← sum_map]
  symm
  refine sum_subset (subset_univ _) fun w _ hw => hf w fun i hi => ?_
  obtain ⟨u, rfl⟩ := exists_unit w ⟨i, hi⟩
  exact hw (mem_map_of_mem e (mem_univ u))

end SupplyUnit

variable (r : Match A b c s v) (hd : r.depots g g') (hz : r.Stocks z z')

include hd hz in
theorem Match.assigned_eq (j : Near b s)
    (x : (b.code j.1).Req A) (x' : (c.code (r.near j).1).Req A) (he : HEq x x') :
    assigned g z j x = assigned g' z' (r.near j) x' := by
  simp only [assigned, hd j x x' he, hz j x x' he]

include hd hz in
def Match.supplyUnits : SupplyUnit g z s ≃ SupplyUnit g' z' v :=
  Equiv.sigmaCongr r.near fun j =>
    Equiv.sigmaCongr (Equiv.cast (congrArg (fun i : Shape N => i.Req A) (r.same j))) fun x =>
      finCongr (r.assigned_eq hd hz j x _ (cast_heq _ _).symm)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] {N t t' : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  {g : b.Ports t} {g' : c.Ports t'} {z : b.Request A → ℕ} {z' : c.Request A → ℕ}

abbrev SourceSpot (A : Finset (Tensor K S)) (N : ℕ) := Σ j : Spot N, j.1.Req A

def SupplyUnit.spot (u : SupplyUnit g z s) : SourceSpot A N := ⟨Protocol.spot u.1, u.2.1⟩

variable (r : Match A b c s v) (hd : r.depots g g') (hz : r.Stocks z z')
  (d M : ℕ)

theorem Match.supply_spot (u : SupplyUnit g z s) :
    u.spot = (r.supplyUnits hd hz u).spot :=
  Sigma.ext (r.spot_eq u.1) (cast_heq _ _).symm

private def indexSpot (a : SourceSpot A N) := (Fintype.equivFin (a.1.1.Req A) a.2).val

private theorem SupplyUnit.key_eq (u : SupplyUnit g z s) :
    supplyKey A b g z u.unit = Encodable.encode (indexSpot u.spot, u.copy.val) := by
  unfold supplyKey SupplyUnit.unit
  rw [u.depot]
  rfl

theorem Match.key_supply (u : SupplyUnit g z s) :
    supplyKey A b g z u.unit = supplyKey A c g' z' (r.supplyUnits hd hz u).unit := by
  rw [SupplyUnit.key_eq, SupplyUnit.key_eq, r.supply_spot hd hz u]
  rfl

abbrev Spot.edgePins (p : Spot N) (K : Type) [Field K] := Pin (localEdge K p.1) p.2

theorem SupplyUnit.tally_at (u : SupplyUnit g z s) (x : (Protocol.spot u.1).edgePins K) :
    b.tally A d M g u.req (placeEdge K u.1 x).1 = (b.code u.1.1).route A d M u.2.1 x.1 := by
  unfold Market.tally
  rw [u.depot]
  let i := u.1.1
  let f (v : (b.shape i).edges) : b.Edge := ⟨i, v⟩
  exact Stock.collect_inj (g := f) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    ((b.code i).route A d M u.2.1) x.1

theorem SupplyUnit.tally_away (u : SupplyUnit g z s) (j : Near b s)
    (hne : u.1 ≠ j) (x : (Protocol.spot j).edgePins K) :
    b.tally A d M g u.req (placeEdge K j x).1 = 0 := by
  by_contra h
  have e := tally_origin A d M b g u.req _ h
  rw [u.depot] at e
  change u.1.1 = j.1 at e
  rcases u with ⟨⟨i, p⟩, u⟩
  rcases j with ⟨j, q⟩
  change i = j at e
  subst j
  exact hne (congrArg (Sigma.mk i) (Subtype.ext ((b.name i).injective (p.property.trans q.property.symm))))

theorem Match.tally_unit (u : SupplyUnit g z s) :
    Pin.Same r.core (b.tally A d M g u.req) (c.tally A d M g' (r.supplyUnits hd hz u).req) := by
  intro p
  have hex : ∃ (j : Near b s) (x : (spot j).edgePins K), placeEdge K j x = p := by
    obtain ⟨a, l, h⟩ := placeEdge_surj p p.1.1 p.1.2 rfl
    exact ⟨⟨p.1.1, a⟩, ⟨p.1.2, l⟩, h⟩
  obtain ⟨j, x, rfl⟩ := hex
  let y := cast (congrArg (fun i : Spot N => i.edgePins K) (r.spot_eq j)) x
  rw [r.core_eq j x y (cast_heq _ _).symm]
  by_cases h : u.1 = j
  · subst j
    let w := r.supplyUnits hd hz u
    have he : (⟨u.spot, x⟩ : Σ p : SourceSpot A N, p.1.edgePins K) = ⟨w.spot, y⟩ :=
      Sigma.ext (r.supply_spot hd hz u) (cast_heq _ _).symm
    exact (u.tally_at d M x).trans ((congrArg (fun p : Σ a : SourceSpot A N, a.1.edgePins K =>
      p.1.1.1.route A d M p.1.2 p.2.1) he).trans (w.tally_at d M y).symm)
  · exact (u.tally_away d M j h x).trans ((r.supplyUnits hd hz u).tally_away d M (r.near j)
      (r.near.injective.ne h) y).symm

theorem tally_absent (u : Units A b z) (h : ∀ i, b.name (b.depot A g u.1).1 i ≠ s)
    (p : Pin (edge K b) s) : b.tally A d M g u.1 p.1 = 0 := by
  by_contra hn
  have he := tally_origin A d M b g _ _ hn
  obtain ⟨i, _, _⟩ := placeEdge_surj p p.1.1 p.1.2 rfl
  rw [he] at h
  exact h i i.property

theorem Match.count_supply (p : Pin (edge K b) s) (P : ℕ → Prop) [DecidablePred P]
    (hd : r.depots g g') (hz : r.Stocks z z') :
    (∑ i : Units A b z, if P (supplyKey A b g z i) then b.tally A d M g i.1 p.1 else 0) =
      ∑ i : Units A c z', if P (supplyKey A c g' z' i) then c.tally A d M g' i.1 (r.core p).1 else 0 := by
  rw [SupplyUnit.sum_units (g := g) (s := s) _ (by
    intro i hi; rw [tally_absent d M i hi p, ite_self]),
    SupplyUnit.sum_units (g := g') (s := v) _ (by
    intro i hi; rw [tally_absent d M i hi (r.core p), ite_self]),
    ← (r.supplyUnits hd hz).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [r.key_supply hd hz]
  exact congrArg (fun n => if P _ then n else 0) (r.tally_unit hd hz d M i p)

theorem Match.total_supply (hd : r.depots g g') (hz : r.Stocks z z') :
    Pin.Same r.core (fun e => ∑ i, b.tally A d M g i e * z i)
      (fun e => ∑ i, c.tally A d M g' i e * z' i) := by
  intro p
  have h := r.count_supply d M p (fun _ => True) hd hz
  simp only [ite_true, Units, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (h.trans (sum_congr rfl (fun _ _ => mul_comm _ _)))

theorem Match.offset_supply (u : SupplyUnit g z s) (p : Pin (edge K b) s) :
    offset (fun i => b.tally A d M g i.1 p.1) (supplyKey A b g z) u.unit =
      offset (fun i => c.tally A d M g' i.1 (r.core p).1) (supplyKey A c g' z')
        (r.supplyUnits hd hz u).unit := by
  simp only [offset, sum_filter, ← r.key_supply hd hz u]
  exact r.count_supply d M p (· < supplyKey A b g z u.unit) hd hz

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical Board

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N t : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {s : I}
  {g : b.Ports t} {z : b.Request A → ℕ} (d M : ℕ)

abbrev totalTally (g : b.Ports t) (z : b.Request A → ℕ) (e : b.Edge) :=
  ∑ i, b.tally A d M g i e * z i

private theorem tally_sum (g : b.Ports t) (z : b.Request A → ℕ) :
    (fun e => ∑ j : Units A b z, b.tally A d M g j.1 e) = totalTally d M g z := by
  funext e
  simp [Units, totalTally, Fintype.sum_sigma, mul_comm]

def supplyPort (g : b.Ports t) (w : Units A b z) (s : I) :
    (orders (edge K b) (b.tally A d M g w.1)).localPort s →
      (orders (edge K b) (totalTally d M g z)).localPort s :=
  (orders_eq (edge K b) (tally_sum d M g z)).local s ∘
    Pin.assign (edge K b) (fun e => (pack _ _ (supplyOrdered A d M b g z e)).symm) w s

def supplyNumber (g : b.Ports t) (w : Units A b z) (e : b.Edge)
    (j : Fin (b.tally A d M g w.1 e)) : Fin (totalTally d M g z e) :=
  Fin.cast (congrFun (tally_sum d M g z) e) ((pack _ _ (supplyOrdered A d M b g z e)) ⟨w, j⟩)

theorem supplyPort_copy (g : b.Ports t) (w : Units A b z) (i : Pin (edge K b) s)
    (j : Fin (b.tally A d M g w.1 i.1)) :
    supplyPort d M g w s (Pin.atCopy i j) = Pin.atCopy i (supplyNumber d M g w i.1 j) := by
  unfold supplyPort
  rw [Function.comp_apply, Pin.assign_atCopy]
  rfl

variable (hr : b.ready A d) (hc : UniformCap N A M)

theorem supply_absent (x : b.Request A) (h : ∀ i, b.name (b.depot A g x).1 i ≠ s) :
    (supplyAt A d M b g hr hc x).kernel () s = fun _ _ _ => 1 := by
  simp only [supplyAt, supplyFrom, Expansion.rename, Expansion.absent _ _ h ()]
  rfl

def supplyFactor (g : b.Ports t) (w : Units A b z) (s : I) :
    Frame K ((orders (request b A) z).localPort s)
      ((orders (edge K b) (totalTally d M g z)).localPort s) :=
  Frame.pull ((supplyAt A d M b g hr hc w.1).kernel () s)
    (fun j => Pin.atCopy ⟨w.1, j⟩ w.2) (supplyPort d M g w s)

theorem terminal_factors (g : b.Ports t) (z : b.Request A → ℕ) (s : I) :
    (terminal A d M b g z hr hc).kernel () s =
      Frame.product (fun u : SupplyUnit g z s => supplyFactor d M hr hc g u.unit s) := by
  funext h x y
  apply SupplyUnit.prod_units (g := g) (s := s) (fun w => supplyFactor d M hr hc g w s h x y)
  intro w hw
  rw [supplyFactor, supply_absent d M hr hc _ hw]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical Board

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N t : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {s : I}
  {g : b.Ports t} {z : b.Request A → ℕ} (d M : ℕ)

abbrev Spot.reqPins (p : Spot N) (A : Finset (Tensor K S)) := Pin (localRequest p.1 A) p.2

def SourceSpot.run (p : SourceSpot A N) (h : ℕ)
    (X : Lines h (p.1.reqPins A)) (Y : Lines h (p.1.edgePins K × ℕ)) : K :=
  if he : p.1.1.2.Direct K (p.1.1.2.tensor A (.inl p.2)) (p.1.1.priceCap A d M p.2) then
    (localSupply A d M p.1.1 p.2 he).kernel () p.1.2 h (fun i => X ⟨p.2, i⟩)
      (fun o => Y (⟨o.1.1.1, ⟨o.1.2, o.2⟩⟩, o.1.1.2.val))
  else 0

variable (hr : b.ready A d) (hc : UniformCap N A M) (u : SupplyUnit g z s)

theorem SupplyUnit.local_value (h : ℕ) (X : Lines h (Pin (request b A) s))
    (Y : Lines h (Pin (edge K b) s × ℕ)) :
    (supplyAt A d M b g hr hc u.req).kernel () s h (fun i => X ⟨u.req, i⟩)
        (fun o => Y (⟨o.1.1.1, ⟨o.1.2, o.2⟩⟩, o.1.1.2.val)) =
      u.spot.run d M h (fun l => X (placeReq A u.1 l))
        (fun p => Y (placeEdge K u.1 p.1, p.2)) := by
  let F (w : b.Source A) (hw : b.request A w.1 w.2 = u.req) :=
    (supplyFrom A d M b hr hc u.req w hw).kernel () s h (fun i => X ⟨u.req, i⟩)
      (fun o => Y (⟨o.1.1.1, ⟨o.1.2, o.2⟩⟩, o.1.1.2.val))
  change F (b.depot A g u.req) (b.depot_spec A g u.req).1 = _
  have key : F (b.depot A g u.req) (b.depot_spec A g u.req).1 = F ⟨u.1.1, u.2.1⟩ rfl := by
    simp only [u.depot]
  rw [key]
  let v := localSupply A d M (b.code u.1.1) u.2.1 (b.local_route A d M hr hc _ _)
  have he : u.spot.1.1.2.Direct K (u.spot.1.1.2.tensor A (.inl u.spot.2))
      (u.spot.1.1.priceCap A d M u.spot.2) := b.local_route A d M hr hc _ _
  rw [SourceSpot.run, dite_eq_left he]
  unfold F supplyFrom Expansion.rename
  dsimp only
  rw [v.placed (b.name u.1.1) u.1.2 ()]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical Board

namespace Pin

variable {K S S' I I' : Type} [Field K] [Fintype I] [Fintype I']
  {T : I → Board K S} {T' : I' → Board K S'} {s : S} {s' : S'}
  {z : I → ℕ} {z' : I' → ℕ} {h : ℕ}

def read (x : Lines h ((orders T z).localPort s)) (p : Pin T s) (k : ℕ) : Fin (2 ^ h) → Bool :=
  if hk : k < z p.1 then x (atCopy p ⟨k, hk⟩) else fun _ => false

theorem read_copy (x : Lines h ((orders T z).localPort s)) (p : Pin T s) (k : Fin (z p.1)) :
    read x p k = x (atCopy p k) := dite_eq_left k.isLt

theorem read_lift (e : Pin T s ≃ Pin T' s') (hz : Same e z z')
    (x : Lines h ((orders T' z').localPort s')) (p : Pin T s) (k : ℕ) :
    read (x ∘ lift e hz) p k = read x (e p) k := by
  by_cases hk : k < z p.1
  · rw [read, read, dite_eq_left hk, dite_eq_left (lt_of_lt_of_eq hk (hz p))]
    rfl
  · have hk' : ¬ k < z' (e p).1 := by rw [← hz p]; exact hk
    rw [read, read, dite_eq_right hk, dite_eq_right hk']

end Pin

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] {N t t' : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  {g : b.Ports t} {g' : c.Ports t'} {z : b.Request A → ℕ} {z' : c.Request A → ℕ}
  (d M : ℕ)

private def baseOffset (u : SupplyUnit g z s) (p : Pin (edge K b) s) :=
  offset (fun i => b.tally A d M g i.1 p.1) (supplyKey A b g z) u.unit

private theorem packed_factor (hr : b.ready A d) (hc : UniformCap N A M)
    (u : SupplyUnit g z s) (h : ℕ) (x : Lines h ((orders (request b A) z).localPort s))
    (y : Lines h ((orders (edge K b) (totalTally d M g z)).localPort s)) :
    supplyFactor d M hr hc g u.unit s h x y =
      u.spot.run d M h (fun p => Pin.read x (placeReq A u.1 p) u.copy.val)
        (fun q => let p := placeEdge K u.1 q.1; Pin.read y p (baseOffset d M u p + q.2)) := by
  let X := fun p => Pin.read x p u.copy.val
  let Y := fun q : Pin (edge K b) s × ℕ => Pin.read y q.1 (baseOffset d M u q.1 + q.2)
  refine Eq.trans ?_ (u.local_value d M hr hc h X Y)
  apply congrArg₂ ((supplyAt A d M b g hr hc u.req).kernel () s h)
  · exact funext fun j => (Pin.read_copy x ⟨u.req, j⟩ u.copy).symm
  · funext o
    obtain ⟨p, l, rfl⟩ := Pin.exists_atCopy o
    change y (supplyPort d M g u.unit s (Pin.atCopy p l)) = _
    rw [supplyPort_copy]
    exact (Pin.read_copy y p (supplyNumber d M g u.unit p.1 l)).symm

private theorem SourceSpot.run_eq {p q : SourceSpot A N} (he : p = q) (h : ℕ)
    {x : Lines h (p.1.reqPins A)} {x' : Lines h (q.1.reqPins A)}
    {y : Lines h (p.1.edgePins K × ℕ)} {y' : Lines h (q.1.edgePins K × ℕ)}
    (hx : ∀ i j, HEq i j → x i = x' j) (hy : ∀ i j k, HEq i j → y (i, k) = y' (j, k)) :
    p.run d M h x y = q.run d M h x' y' := by
  subst q
  exact congrArg₂ (p.run d M h) (funext fun i => hx i i .rfl)
    (funext fun i => hy i.1 i.1 i.2 .rfl)

theorem Match.terminal_rel (r : Match A b c s v) (hd : r.depots g g') (hz : r.Stocks z z')
    (d M : ℕ) (hr : b.ready A d) (hr' : c.ready A d) (hc : UniformCap N A M) :
    ∃ hw : Pin.Same r.core (totalTally d M g z) (totalTally d M g' z'),
      ∀ he : Pin.Same r.req z z', Frame.Rel (Pin.lift r.req he) (Pin.lift r.core hw)
        ((terminal A d M b g z hr hc).kernel () s) ((terminal A d M c g' z' hr' hc).kernel () v) := by
  refine ⟨r.total_supply d M hd hz, fun he => ?_⟩
  rw [terminal_factors, terminal_factors]
  apply Frame.Rel.product (r.supplyUnits hd hz)
  intro u h x y
  rw [packed_factor, packed_factor]
  apply SourceSpot.run_eq d M (r.supply_spot hd hz u)
  · intro i j hij
    rw [Pin.read_lift, r.req_eq u.1 i j hij]
    rfl
  · intro i j k hij
    dsimp only
    rw [Pin.read_lift]
    unfold baseOffset
    rw [r.offset_supply hd hz d M u (placeEdge K u.1 i), r.core_eq u.1 i j hij]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Match
open Routing Spectral
open scoped Classical

variable {K S I I' : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N}
  {s : I} {t : I'} (f : Match A b c s t) (a : Atlas N A M ρ) (μ d m : ℕ)

def Replay : (k : ℕ) → (z : b.Request A → ℕ) → (y : c.Request A → ℕ) →
    b.Path a μ d m k z → c.Path a μ d m k y → Prop
  | 0, z, y, _, _ => f.Stocks z y
  | k + 1, z, y, u, v =>
    f.Stocks z y ∧
    (∀ j : Near b s, HEq (b.record a (b.stockPrice (M := M) μ d z) m u.1 j.1)
      (c.record a (c.stockPrice (M := M) μ d y) m v.1 (f.near j).1)) ∧
    Replay k (b.after a μ d m z u.1) (c.after a μ d m y v.1) u.2 v.2

end OAI.LinearAlgebra.MatrixExponent.Protocol.Match
end
end

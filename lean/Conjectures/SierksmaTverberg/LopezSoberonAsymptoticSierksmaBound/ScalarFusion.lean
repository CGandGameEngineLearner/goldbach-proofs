import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.BlockDecomposition
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.WordQuotient

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### TensorNewton -/
section PortTensorNewton
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Matrix of a size-n unipotent Jordan block, in descending-shift convention. -/
def jordanActionMatrix (F : Type*) [Field F] (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  (shiftBy F n 1 + 1).toMatrix'

/-- Newton coordinates intertwine ordinary translation and the unipotent
Jordan action, before taking tensor powers. -/
theorem newton_matrix_intertwines (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) :
    (newtonBasis p n hn).equivFun.toLinearMap.toMatrix' *
      (shiftCoeffs n (1 : ZMod p)).toMatrix' =
    jordanActionMatrix (ZMod p) n *
      (newtonBasis p n hn).equivFun.toLinearMap.toMatrix' := by
  have h := shiftCoeffs_jordan p n hn
  let E := (newtonBasis p n hn).equivFun.toLinearMap
  have he : E * shiftCoeffs n (1 : ZMod p) = (shiftBy (ZMod p) n 1 + 1) * E := by
    change E * (shiftCoeffs n (1 : ZMod p) - 1) = shiftBy (ZMod p) n 1 * E at h
    calc
      _ = E * (shiftCoeffs n (1 : ZMod p) - 1) + E := by rw [mul_sub, mul_one, sub_add_cancel]
      _ = shiftBy (ZMod p) n 1 * E + E := by rw [h]
      _ = _ := by rw [add_mul, one_mul]
  simpa only [LinearMap.toMatrix'_mul, jordanActionMatrix] using
    congrArg (LinearMap.toMatrix') he

/-- The actual tensor Jordan action on the same exponent indexing as the
polynomial word space. -/
def tensorJordanActionMatrix (p k : ℕ) [Fact p.Prime] :
    Matrix (WordExponent p k) (WordExponent p k) (ZMod p) :=
  tensorMatrix (ι := Fin k × Fin 2) (jordanActionMatrix (ZMod p) ((p-1)/2))

/-- The tensor Newton change of coordinates. -/
def tensorNewtonEquiv (p k : ℕ) [Fact p.Prime] :
    WordSpace p k ≃ₗ[ZMod p] WordSpace p k :=
  let e := (newtonBasis p ((p-1)/2) (by omega)).equivFun
  let E := tensorMatrix (ι := Fin k × Fin 2) e.toLinearMap.toMatrix'
  let F := tensorMatrix (ι := Fin k × Fin 2) e.symm.toLinearMap.toMatrix'
  Matrix.toLin'OfInv (M := F) (M' := E)
    (by
      rw [← tensorMatrix_mul, ← LinearMap.toMatrix'_mul]
      have h : e.symm.toLinearMap * e.toLinearMap = 1 := by ext x; simp
      rw [h, LinearMap.toMatrix'_one, tensorMatrix_one])
    (by
      rw [← tensorMatrix_mul, ← LinearMap.toMatrix'_mul]
      have h : e.toLinearMap * e.symm.toLinearMap = 1 := by ext x; simp
      rw [h, LinearMap.toMatrix'_one, tensorMatrix_one])

/-- The full polynomial action is similar to the actual tensor power of
the size-(p−1)/2 unipotent Jordan action. -/
theorem tensorNewton_intertwines (p k : ℕ) [Fact p.Prime] :
    (tensorNewtonEquiv p k).toLinearMap.comp
      ((wordTranslationMatrix p k 1).toLin' - 1) =
    ((tensorJordanActionMatrix p k).toLin' - 1).comp
      (tensorNewtonEquiv p k).toLinearMap := by
  let e := (newtonBasis p ((p-1)/2) (by omega)).equivFun
  let E := tensorMatrix (ι := Fin k × Fin 2) e.toLinearMap.toMatrix'
  have hm : E * wordTranslationMatrix p k 1 = tensorJordanActionMatrix p k * E := by
    simp only [E, wordTranslationMatrix, tensorJordanActionMatrix, ← tensorMatrix_mul]
    rw [newton_matrix_intertwines]
  have hd : E * (wordTranslationMatrix p k 1 - 1) =
      (tensorJordanActionMatrix p k - 1) * E := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hm, Matrix.mul_one, Matrix.one_mul]
  have hlin := congrArg (Matrix.toLin') hd
  change E.toLin'.comp ((wordTranslationMatrix p k 1).toLin' - 1) =
    ((tensorJordanActionMatrix p k).toLin' - 1).comp E.toLin'
  simpa only [map_sub, Matrix.toLin'_mul, Matrix.toLin'_one, Module.End.one_eq_id] using hlin

/-- Nilpotence identifies the exact quotient dimension with its kernel-minus-image formula. -/
theorem cyclicCompressionDimension_eq (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    cyclicCompressionDimension p k =
      compressionDimension ((p-1)/2) ((wordTranslationMatrix p k 1).toLin' - 1) := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have ha : p = 2*((p-1)/2)+1 := by omega
  have hn := cyclic_difference_pow_eq_zero (Fact.out : p.Prime)
    (wordAction p k 1) (wordAction_pow_prime p k)
  have hn' : ((wordAction p k 1).toLinearMap - 1)^(2*((p-1)/2)+1) = 0 := by
    simpa only [← ha] using hn
  have he := compressionDimension_eq_quotient ((p-1)/2)
    ((wordTranslationMatrix p k 1).toLin' - 1) hn'
  have hpma : p - (p-1)/2 = (p-1)/2 + 1 := by omega
  dsimp only [cyclicCompressionDimension, MatrixCompressionSpace, Subquotient]
  rw [hpma]
  exact he.symm

/-- A precise reduction of the quantitative target to tensor Jordan blocks. -/
theorem cyclicCompressionDimension_tensorJordan (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    cyclicCompressionDimension p k =
      compressionDimension ((p-1)/2) ((tensorJordanActionMatrix p k).toLin' - 1) := by
  rw [cyclicCompressionDimension_eq p k hp]
  exact compressionDimension_similarity ((p-1)/2) (tensorNewtonEquiv p k)
    _ _ (tensorNewton_intertwines p k)

end AsymptoticSierksma
end
end PortTensorNewton

/-! ### TensorDifference -/
section PortTensorDifference
namespace AsymptoticSierksma
open scoped TensorProduct
variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N]
/-- Nilpotent difference of the tensor product of two unipotent operators. -/
def tensorDifference (A : Module.End F M) (B : Module.End F N) : Module.End F (M ⊗[F] N) :=
  TensorProduct.map (1+A) (1+B) - 1
end AsymptoticSierksma
end PortTensorDifference

/-! ### TensorPowerRecurrence -/
section PortTensorPowerRecurrence
/-! The tensor product of one coefficient space and a tensor-power coefficient
space is the next tensor power, with the actual product matrix action. -/


noncomputable section
open scoped BigOperators TensorProduct
open Matrix

namespace AsymptoticSierksma

/-- Tensor-product coordinates followed by concatenation of the first index. -/
def tensorPowerSuccEquiv (F α : Type*) [Field F] [Fintype α] [DecidableEq α]
    (b : ℕ) :
    (α → F) ⊗[F] ((Fin b → α) → F) ≃ₗ[F] ((Fin (b+1) → α) → F) :=
  ((Pi.basisFun F α).tensorProduct (Pi.basisFun F (Fin b → α))).equivFun.trans
    (LinearEquiv.funCongrLeft F F (Fin.consEquiv (fun _ : Fin (b+1) => α)).symm)

theorem tensorPowerSuccEquiv_tmul (F α : Type*) [Field F] [Fintype α] [DecidableEq α]
    (b : ℕ) (u : α → F) (v : (Fin b → α) → F) (f : Fin (b+1) → α) :
    tensorPowerSuccEquiv F α b (u ⊗ₜ[F] v) f = u (f 0) * v (Fin.tail f) := by
  simp [tensorPowerSuccEquiv, Module.Basis.equivFun_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

/-- Multiplication by the product matrix splits into the first coordinate
and the remaining tensor factors. -/
theorem tensorMatrix_succ_mulVec {F α : Type*} [Field F] [Fintype α] [DecidableEq α]
    (b : ℕ) (A : Matrix α α F) (u : α → F) (v : (Fin b → α) → F)
    (f : Fin (b+1) → α) :
    (tensorMatrix (ι := Fin (b+1)) A *ᵥ (fun g => u (g 0) * v (Fin.tail g))) f =
      (A *ᵥ u) (f 0) * (tensorMatrix (ι := Fin b) A *ᵥ v) (Fin.tail f) := by
  simp only [Matrix.mulVec, dotProduct, tensorMatrix]
  rw [← (Fin.consEquiv (fun _ : Fin (b+1) => α)).sum_comp
    (fun g => (∏ i, A (f i) (g i)) * (u (g 0) * v (Fin.tail g)))]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro g hg
  change (A (f 0) i * ∏ j, A (f j.succ) (g j)) * (u i * v g) =
    A (f 0) i * u i * ((∏ j, A (f j.succ) (g j)) * v g)
  ring

/-- The coordinate equivalence intertwines the actual tensor-product action
and the matrix of the next tensor power. -/
theorem tensorPowerSuccEquiv_intertwines {F α : Type*} [Field F]
    [Fintype α] [DecidableEq α] (b : ℕ) (A : Matrix α α F) :
    (tensorPowerSuccEquiv F α b).toLinearMap.comp
        (TensorProduct.map A.toLin' (tensorMatrix (ι := Fin b) A).toLin') =
      (tensorMatrix (ι := Fin (b+1)) A).toLin'.comp
        (tensorPowerSuccEquiv F α b).toLinearMap := by
  apply TensorProduct.ext'
  intro u v
  funext f
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    tensorPowerSuccEquiv_tmul, Matrix.toLin'_apply]
  rw [show tensorPowerSuccEquiv F α b (u ⊗ₜ[F] v) =
    (fun g => u (g 0) * v (Fin.tail g)) from funext (tensorPowerSuccEquiv_tmul F α b u v)]
  exact (tensorMatrix_succ_mulVec b A u v f).symm

/-- Subtracting the identity transports the actual nilpotent difference. -/
theorem tensorPowerSuccEquiv_difference {F α : Type*} [Field F]
    [Fintype α] [DecidableEq α] (b : ℕ) (A : Matrix α α F) :
    (tensorPowerSuccEquiv F α b).toLinearMap.comp
        (TensorProduct.map A.toLin' (tensorMatrix (ι := Fin b) A).toLin' - 1) =
      ((tensorMatrix (ι := Fin (b+1)) A).toLin' - 1).comp
        (tensorPowerSuccEquiv F α b).toLinearMap := by
  rw [LinearMap.comp_sub, LinearMap.sub_comp, tensorPowerSuccEquiv_intertwines]
  simp [Module.End.one_eq_id]

/-- The two-factor Jordan difference in the block estimate is similar to
the actual next tensor-power matrix difference. -/
theorem tensorPowerSuccEquiv_jordanDifference (F : Type*) [Field F] (a b : ℕ) :
    (tensorPowerSuccEquiv F (Fin a) b).toLinearMap.comp
        (tensorDifference (shiftBy F a 1)
          ((tensorMatrix (ι := Fin b) (jordanActionMatrix F a)).toLin' - 1)) =
      ((tensorMatrix (ι := Fin (b+1)) (jordanActionMatrix F a)).toLin' - 1).comp
        (tensorPowerSuccEquiv F (Fin a) b).toLinearMap := by
  have hA : 1 + shiftBy F a 1 = (jordanActionMatrix F a).toLin' := by
    rw [jordanActionMatrix, Matrix.toLin'_toMatrix']
    exact add_comm _ _
  have hB : 1 + ((tensorMatrix (ι := Fin b) (jordanActionMatrix F a)).toLin' - 1) =
      (tensorMatrix (ι := Fin b) (jordanActionMatrix F a)).toLin' := by abel
  rw [tensorDifference, hA, hB]
  exact tensorPowerSuccEquiv_difference b (jordanActionMatrix F a)

/-- Exact numerical bridge for iterating the block-by-block lower bound. -/
theorem tensorPower_compressionDimension_succ (F : Type*) [Field F] (a b : ℕ) :
    compressionDimension a
        (tensorDifference (shiftBy F a 1)
          ((tensorMatrix (ι := Fin b) (jordanActionMatrix F a)).toLin' - 1)) =
      compressionDimension a
        ((tensorMatrix (ι := Fin (b+1)) (jordanActionMatrix F a)).toLin' - 1) :=
  compressionDimension_similarity a (tensorPowerSuccEquiv F (Fin a) b) _ _
    (tensorPowerSuccEquiv_jordanDifference F a b)

end AsymptoticSierksma
end
end PortTensorPowerRecurrence

/-! ### TensorJordanTwo -/
section PortTensorJordanTwo
/-!
# Explicit two-by-block cyclic tensor decomposition

The action of `(1+N₂) ⊗ (1+N_s)` is identified with two rows, then conjugated
by an invertible row scaling to the additive two-chain shift. Explicit long
and short chains give the non-projective decomposition; a triangular shear
gives the projective case. No Jordan classification or tensor-product rule
is assumed. This implements shortcut 3 of the companion note read at commit
6ba4d702 of PR 133 and supplies a building block for the full tensor rank bound.
-/


namespace AsymptoticSierksma
open Module
variable {F : Type*} [Field F]

/-- Extend a coordinate vector by zero. -/
def padVec {n : ℕ} (v : Fin n → F) (i : ℕ) : F :=
  if h : i < n then v ⟨i,h⟩ else 0
@[simp] lemma padVec_lt {n i : ℕ} (v : Fin n → F) (h : i < n) :
    padVec v i = v ⟨i,h⟩ := by simp [padVec,h]
@[simp] lemma padVec_ge {n i : ℕ} (v : Fin n → F) (h : n ≤ i) :
    padVec v i = 0 := by simp [padVec,show ¬i<n by omega]
@[simp] lemma padVec_zero (n i : ℕ) : padVec (0 : Fin n → F) i = 0 := by
  simp [padVec]
lemma padVec_add {n : ℕ} (v w : Fin n → F) (i : ℕ) :
    padVec (v+w) i = padVec v i + padVec w i := by
  simp only [padVec]; split_ifs <;> simp
lemma padVec_smul {n : ℕ} (c : F) (v : Fin n → F) (i : ℕ) :
    padVec (c • v) i = c * padVec v i := by
  simp only [padVec]; split_ifs <;> simp
lemma padVec_shift {n : ℕ} (v : Fin n → F) (i : ℕ) :
    padVec ((shiftBy F n 1) v) i = padVec v (i+1) := by
  unfold padVec
  by_cases hi : i < n
  · simp only [hi, dite_true, shiftBy, LinearMap.coe_mk, AddHom.coe_mk]
  · have hi1 : ¬i+1<n := by omega
    simp [hi,hi1]

/-- Candidate long/short chains for the additive two-row Jordan operator.
The source blocks have sizes `n+2` and `n`, and both target rows have size `n+1`. -/
def jordanTwoChains (n : ℕ) :
    ((Fin (n+2) → F) × (Fin n → F)) →ₗ[F]
      ((Fin (n+1) → F) × (Fin (n+1) → F)) where
  toFun uv :=
    (fun i => (((n+1 : ℕ) : F) - i.val) * padVec uv.1 i.val -
       (i.val : F) * padVec uv.2 (i.val-1),
     fun i => padVec uv.1 (i.val+1) + padVec uv.2 i.val)
  map_add' uv wz := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, padVec_add, Pi.add_apply] <;> ring
  map_smul' c uv := by
    ext i <;> dsimp <;> simp only [padVec_smul] <;> ring

lemma jordanTwoChains_injective (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    Function.Injective (jordanTwoChains (F:=F) n) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨u,v⟩ h
  have hf (i : Fin (n+1)) :
      (((n+1 : ℕ) : F) - i.val) * padVec u i.val -
        (i.val : F) * padVec v (i.val-1) = 0 :=
    congrFun (congrArg Prod.fst h) i
  have hg (i : Fin (n+1)) : padVec u (i.val+1) + padVec v i.val = 0 :=
    congrFun (congrArg Prod.snd h) i
  have hv : v = 0 := by
    funext i
    have h1 := hf i.succ
    have h2 := hg i.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel,
      padVec_lt _ i.isLt, padVec_lt _ (show i.val+1<n+2 by omega)] at h1 h2
    change v i = 0
    apply (mul_eq_zero.mp (show ((n+1:ℕ):F) * v i = 0 by linear_combination -h1 + (((n+1:ℕ):F) - (i.val+1:ℕ)) * h2)).resolve_left hn
  have hu : u = 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := hf ⟨0,by omega⟩
      simp only [Nat.cast_zero, sub_zero, zero_mul, sub_zero,
        padVec_lt _ (show 0<n+2 by omega)] at h0
      exact (mul_eq_zero.mp h0).resolve_left hn
    · change u j.succ = 0
      have hj := hg j
      rw [hv, padVec_zero, add_zero] at hj
      rw [padVec_lt _ (show j.val+1<n+2 by omega)] at hj
      have hidx : (⟨j.val+1, (by omega : j.val+1<n+2)⟩ : Fin (n+2)) = j.succ := Fin.ext (by simp)
      simpa only [hidx] using hj
  simp [hu,hv]

lemma pad_jordanTwoChains_fst (n j : ℕ)
    (uv : (Fin (n+2) → F) × (Fin n → F)) :
    padVec ((jordanTwoChains n uv).1) j =
      (((n+1:ℕ):F) - j) * padVec uv.1 j - (j:F) * padVec uv.2 (j-1) := by
  by_cases hj : j < n+1
  · rw [padVec_lt _ hj]; rfl
  · rw [padVec_ge _ (by omega)]
    by_cases he : j = n+1
    · subst j
      simp
    · rw [padVec_ge _ (show n+2 ≤ j by omega),
          padVec_ge _ (show n ≤ j-1 by omega)]
      simp

lemma pad_jordanTwoChains_snd (n j : ℕ)
    (uv : (Fin (n+2) → F) × (Fin n → F)) :
    padVec ((jordanTwoChains n uv).2) j = padVec uv.1 (j+1) + padVec uv.2 j := by
  by_cases hj : j < n+1
  · rw [padVec_lt _ hj]; rfl
  · rw [padVec_ge _ (by omega), padVec_ge _ (show n+2 ≤ j+1 by omega),
        padVec_ge _ (show n ≤ j by omega)]
    simp

/-- Additive two-row Jordan operator, in actual tensor coordinates. -/
def additiveJordanTwo (n : ℕ) : Module.End F ((Fin n → F) × (Fin n → F)) :=
  (((shiftBy F n 1).comp (LinearMap.fst F _ _)) + LinearMap.snd F _ _).prod
    ((shiftBy F n 1).comp (LinearMap.snd F _ _))

/-- Direct sum of the long and short nilpotent Jordan blocks. -/
def splitJordanTwo (n : ℕ) : Module.End F ((Fin (n+2) → F) × (Fin n → F)) :=
  (shiftBy F (n+2) 1).prodMap (shiftBy F n 1)

lemma jordanTwoChains_intertwines (n : ℕ)
    (uv : (Fin (n+2) → F) × (Fin n → F)) :
    jordanTwoChains n (splitJordanTwo n uv) =
      additiveJordanTwo (n+1) (jordanTwoChains n uv) := by
  apply Prod.ext
  · funext i
    change (((n+1:ℕ):F)-i.val) * padVec ((shiftBy F (n+2) 1) uv.1) i.val -
        (i.val:F)*padVec ((shiftBy F n 1) uv.2) (i.val-1) =
      padVec ((jordanTwoChains n uv).1) (i.val+1) +
        (padVec uv.1 (i.val+1) + padVec uv.2 i.val)
    rw [pad_jordanTwoChains_fst, padVec_shift, padVec_shift]
    by_cases hi : i.val = 0
    · simp only [hi, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
      push_cast
      ring
  · funext i
    change padVec ((shiftBy F (n+2) 1) uv.1) (i.val+1) +
        padVec ((shiftBy F n 1) uv.2) i.val =
      padVec ((jordanTwoChains n uv).2) (i.val+1)
    rw [padVec_shift, padVec_shift, pad_jordanTwoChains_snd]

/-- Explicit Clebsch-Gordan isomorphism for a size-two block and a size-`n+1`
block, provided `n+1` is nonzero in the coefficient field. -/
noncomputable def jordanTwoEquiv (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    ((Fin (n+2) → F) × (Fin n → F)) ≃ₗ[F]
      ((Fin (n+1) → F) × (Fin (n+1) → F)) :=
  (jordanTwoChains n).linearEquivOfInjective (jordanTwoChains_injective n hn) (by
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega)

@[simp] lemma jordanTwoEquiv_apply (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0)
    (uv : (Fin (n+2) → F) × (Fin n → F)) :
    jordanTwoEquiv n hn uv = jordanTwoChains n uv := rfl

/-- A unipotent shift, constructed from the proved nilpotence of the shift. -/
noncomputable def unipotentShiftEquiv (s : ℕ) : (Fin s → F) ≃ₗ[F] (Fin s → F) :=
  LinearEquiv.ofBijective (1 + shiftBy F s 1)
    ((Module.End.isUnit_iff _).mp
      (IsNilpotent.isUnit_one_add ⟨s, shift_nilpotent F s s le_rfl⟩))

@[simp] lemma unipotentShiftEquiv_apply (s : ℕ) (v : Fin s → F) :
    unipotentShiftEquiv s v = v + shiftBy F s 1 v := rfl

/-- Change of tensor coordinates replacing the second row by `(1+N)` times it. -/
noncomputable def jordanTwoScale (s : ℕ) :
    ((Fin s → F) × (Fin s → F)) ≃ₗ[F] ((Fin s → F) × (Fin s → F)) :=
  (LinearEquiv.refl F (Fin s → F)).prodCongr (unipotentShiftEquiv s)

/-- Difference from the identity of the cyclic tensor generator
`(1+N₂) ⊗ (1+N_s)`, written in the two coordinate rows. -/
def cyclicJordanTwo (s : ℕ) : Module.End F ((Fin s → F) × (Fin s → F)) :=
  (((shiftBy F s 1).comp (LinearMap.fst F _ _)) +
    (1 + shiftBy F s 1).comp (LinearMap.snd F _ _)).prod
    ((shiftBy F s 1).comp (LinearMap.snd F _ _))

lemma jordanTwoScale_intertwines (s : ℕ) (v : (Fin s → F) × (Fin s → F)) :
    jordanTwoScale s (cyclicJordanTwo s v) =
      additiveJordanTwo s (jordanTwoScale s v) := by
  apply Prod.ext
  · rfl
  · change (shiftBy F s 1) v.2 + (shiftBy F s 1) ((shiftBy F s 1) v.2) =
      (shiftBy F s 1) (v.2 + (shiftBy F s 1) v.2)
    rw [map_add]

/-- Explicit decomposition of the cyclic tensor difference into Jordan blocks
of sizes `n+2` and `n`; valid whenever the intervening size `n+1` is nonzero. -/
noncomputable def cyclicJordanTwoEquiv (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    ((Fin (n+2) → F) × (Fin n → F)) ≃ₗ[F]
      ((Fin (n+1) → F) × (Fin (n+1) → F)) :=
  (jordanTwoEquiv n hn).trans (jordanTwoScale (n+1)).symm

/-- Actual two-by-block decomposition, including the intertwining relation.
This is the non-projective `J₂ ⊗ J_s = J_(s+1) ⊕ J_(s−1)` recurrence. -/
theorem cyclicJordanTwoEquiv_intertwines (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0)
    (v : (Fin (n+2) → F) × (Fin n → F)) :
    cyclicJordanTwoEquiv n hn (splitJordanTwo n v) =
      cyclicJordanTwo (n+1) (cyclicJordanTwoEquiv n hn v) := by
  apply (jordanTwoScale (n+1)).injective
  rw [jordanTwoScale_intertwines]
  simp only [cyclicJordanTwoEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, jordanTwoEquiv_apply]
  exact jordanTwoChains_intertwines n v

/-- Triangular change of coordinates for the projective two-by-block case. -/
def jordanTwoProjectiveChains (s : ℕ) :
    ((Fin s → F) × (Fin s → F)) ≃ₗ[F] ((Fin s → F) × (Fin s → F)) where
  toFun uv := (fun i => uv.1 i - (i.val:F) * padVec uv.2 (i.val-1), uv.2)
  invFun fg := (fun i => fg.1 i + (i.val:F) * padVec fg.2 (i.val-1), fg.2)
  left_inv uv := by ext i <;> dsimp <;> ring
  right_inv uv := by ext i <;> dsimp <;> ring
  map_add' uv fg := by ext i <;> dsimp <;> rw [padVec_add] <;> ring
  map_smul' c uv := by ext i <;> dsimp <;> rw [padVec_smul] <;> ring

lemma pad_jordanTwoProjectiveChains_fst (s j : ℕ) (hs : (s:F)=0)
    (uv : (Fin s → F) × (Fin s → F)) :
    padVec ((jordanTwoProjectiveChains s uv).1) j =
      padVec uv.1 j - (j:F) * padVec uv.2 (j-1) := by
  by_cases hj : j < s
  · rw [padVec_lt _ hj, padVec_lt _ hj]; rfl
  · rw [padVec_ge _ (by omega),padVec_ge _ (by omega)]
    by_cases he : j=s
    · subst j; rw [hs]; simp
    · rw [padVec_ge _ (show s ≤ j-1 by omega)]; simp

/-- When the block size vanishes in the field, the two-row additive operator
splits as two equal blocks. -/
lemma jordanTwoProjectiveChains_intertwines (s : ℕ) (hs : (s:F)=0)
    (uv : (Fin s → F) × (Fin s → F)) :
    jordanTwoProjectiveChains s
      (((shiftBy F s 1).prodMap (shiftBy F s 1)) uv) =
      additiveJordanTwo s (jordanTwoProjectiveChains s uv) := by
  apply Prod.ext
  · funext i
    change padVec uv.1 (i.val+1) - (i.val:F) *
        padVec ((shiftBy F s 1) uv.2) (i.val-1) =
      padVec ((jordanTwoProjectiveChains s uv).1) (i.val+1) + uv.2 i
    rw [pad_jordanTwoProjectiveChains_fst _ _ hs, padVec_shift]
    have hv : padVec uv.2 i.val = uv.2 i := padVec_lt _ i.isLt
    by_cases hi : i.val=0
    · simp only [hi,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one] at *
      rw [hv]
      ring
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
      simp only [Nat.add_sub_cancel, hv]
      push_cast
      ring
  · rfl

/-- Explicit projective tensor decomposition into two size-`s` blocks. -/
noncomputable def cyclicJordanTwoProjectiveEquiv (s : ℕ) :
    ((Fin s → F) × (Fin s → F)) ≃ₗ[F] ((Fin s → F) × (Fin s → F)) :=
  (jordanTwoProjectiveChains s).trans (jordanTwoScale s).symm

/-- Actual projective `J₂ ⊗ J_p = J_p ⊕ J_p` recurrence in characteristic p. -/
theorem cyclicJordanTwoProjectiveEquiv_intertwines (s : ℕ) (hs : (s:F)=0)
    (uv : (Fin s → F) × (Fin s → F)) :
    cyclicJordanTwoProjectiveEquiv s
      (((shiftBy F s 1).prodMap (shiftBy F s 1)) uv) =
      cyclicJordanTwo s (cyclicJordanTwoProjectiveEquiv s uv) := by
  apply (jordanTwoScale s).injective
  rw [jordanTwoScale_intertwines]
  simp only [cyclicJordanTwoProjectiveEquiv,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact jordanTwoProjectiveChains_intertwines s hs uv

open scoped TensorProduct

/-- Canonical coordinates identify a genuine two-by-`s` tensor product with two rows. -/
noncomputable def twoTensorCoordinates (s : ℕ) :
    ((Fin 2 → F) ⊗[F] (Fin s → F)) ≃ₗ[F] ((Fin s → F) × (Fin s → F)) :=
  (TensorProduct.comm F _ _).trans
    ((TensorProduct.piScalarRight F F (Fin s → F) (Fin 2)).trans
      (LinearEquiv.finTwoArrow F (Fin s → F)))

@[simp] theorem twoTensorCoordinates_tmul (s : ℕ) (u : Fin 2 → F) (v : Fin s → F) :
    twoTensorCoordinates s (u ⊗ₜ[F] v) = (u 0 • v, u 1 • v) := by
  simp [twoTensorCoordinates, LinearEquiv.finTwoArrow]

/-- The genuine tensor generator is the coordinate operator used in the decomposition. -/
theorem twoTensorCoordinates_generator (s : ℕ)
    (v : (Fin 2 → F) ⊗[F] (Fin s → F)) :
    twoTensorCoordinates s
      (TensorProduct.map (1 + shiftBy F 2 1) (1 + shiftBy F s 1) v) =
      twoTensorCoordinates s v + cyclicJordanTwo s (twoTensorCoordinates s v) := by
  induction v using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.map_tmul, twoTensorCoordinates_tmul, twoTensorCoordinates_tmul]
    apply Prod.ext
    · change ((u 0 + (shiftBy F 2 1 u) 0) • (v + shiftBy F s 1 v)) =
        u 0 • v + ((shiftBy F s 1) (u 0 • v) +
          (u 1 • v + (shiftBy F s 1) (u 1 • v)))
      have h0 : (shiftBy F 2 1 u) 0 = u 1 := by simp [shiftBy]
      rw [h0, map_smul, map_smul]
      module
    · change ((u 1 + (shiftBy F 2 1 u) 1) • (v + shiftBy F s 1 v)) =
        u 1 • v + (shiftBy F s 1) (u 1 • v)
      have h1 : (shiftBy F 2 1 u) 1 = 0 := by simp [shiftBy]
      rw [h1, add_zero, map_smul, smul_add]
  | add v w hv hw =>
    simp only [map_add, hv, hw]
    abel

/-- Genuine tensor-product Clebsch-Gordan decomposition, with its generator action.
For characteristic p and `n+1<p`, this is `J₂⊗J_(n+1) ≃ J_(n+2)⊕J_n`. -/
theorem tensorJordanTwo_decomposition (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    ∃ e : ((Fin (n+2) → F) × (Fin n → F)) ≃ₗ[F]
        ((Fin 2 → F) ⊗[F] (Fin (n+1) → F)),
      ∀ v, e (((1 + shiftBy F (n+2) 1).prodMap (1 + shiftBy F n 1)) v) =
        TensorProduct.map (1 + shiftBy F 2 1) (1 + shiftBy F (n+1) 1) (e v) := by
  let e := (cyclicJordanTwoEquiv n hn).trans (twoTensorCoordinates (n+1)).symm
  refine ⟨e, ?_⟩
  intro v
  apply (twoTensorCoordinates (n+1)).injective
  rw [twoTensorCoordinates_generator]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hv : ((1 + shiftBy F (n+2) 1).prodMap (1 + shiftBy F n 1)) v =
      v + splitJordanTwo n v := by rfl
  rw [hv, map_add, cyclicJordanTwoEquiv_intertwines]

/-- Genuine projective tensor-product decomposition in the vanishing-size case.
In characteristic p and size p, this is `J₂⊗J_p ≃ J_p⊕J_p`. -/
theorem tensorJordanTwo_projective_decomposition (s : ℕ) (hs : (s:F)=0) :
    ∃ e : ((Fin s → F) × (Fin s → F)) ≃ₗ[F]
        ((Fin 2 → F) ⊗[F] (Fin s → F)),
      ∀ v, e (((1 + shiftBy F s 1).prodMap (1 + shiftBy F s 1)) v) =
        TensorProduct.map (1 + shiftBy F 2 1) (1 + shiftBy F s 1) (e v) := by
  let e := (cyclicJordanTwoProjectiveEquiv (F:=F) s).trans (twoTensorCoordinates s).symm
  refine ⟨e, ?_⟩
  intro v
  apply (twoTensorCoordinates s).injective
  rw [twoTensorCoordinates_generator]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hv : ((1 + shiftBy F s 1).prodMap (1 + shiftBy F s 1)) v =
      v + ((shiftBy F s 1).prodMap (shiftBy F s 1)) v := by rfl
  rw [hv, map_add, cyclicJordanTwoProjectiveEquiv_intertwines s hs]

end AsymptoticSierksma
end PortTensorJordanTwo

/-! ### TensorWeight -/
section PortTensorWeight
/-! Integer kernel/image weights and the actual tensor-block wave recurrence. -/


noncomputable section
open scoped TensorProduct
namespace AsymptoticSierksma
open Module LinearMap

variable {F M N Q M' N' : Type*} [Field F]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    [AddCommGroup N] [Module F N] [FiniteDimensional F N]
    [AddCommGroup Q] [Module F Q] [FiniteDimensional F Q]
    [AddCommGroup M'] [Module F M'] [FiniteDimensional F M']
    [AddCommGroup N'] [Module F N'] [FiniteDimensional F N']

/-- The integer kernel/image dimension difference, additive without nilpotence hypotheses. -/
def intCompressionDimension (a : ℕ) (T : Module.End F M) : ℤ :=
  (finrank F (LinearMap.ker (T^(a+1))) : ℤ) - finrank F (LinearMap.range (T^a))

omit [FiniteDimensional F M] [FiniteDimensional F N] in
/-- Similarity invariance of the integer weight. -/
theorem intCompressionDimension_similarity (a : ℕ) (e : M ≃ₗ[F] N)
    (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) :
    intCompressionDimension a T = intCompressionDimension a S := by
  unfold intCompressionDimension
  rw [(intertwiningKerEquiv e _ _ (intertwining_pow e T S h (a+1))).finrank_eq,
    (intertwiningRangeEquiv e _ _ (intertwining_pow e T S h a)).finrank_eq]

/-- On a nilpotent cyclic module, the integer weight is the ordinary quotient dimension. -/
theorem intCompressionDimension_eq_nat (a : ℕ) (T : Module.End F M)
    (hT : T^(2*a+1)=0) :
    intCompressionDimension a T = (compressionDimension a T : ℕ) := by
  unfold intCompressionDimension compressionDimension
  exact (Int.ofNat_sub (Submodule.finrank_mono (range_le_ker_of_nilpotent a T hT))).symm

omit [FiniteDimensional F M] [FiniteDimensional F N] in
lemma prodMap_pow_weight (T : Module.End F M) (S : Module.End F N) (n : ℕ) :
    (T.prodMap S)^n = (T^n).prodMap (S^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext x <;> simp [pow_succ, Module.End.mul_apply]

/-- The integer kernel/image weight is additive on actual binary direct sums. -/
theorem intCompressionDimension_prod (a : ℕ) (T : Module.End F M) (S : Module.End F N) :
    intCompressionDimension a (T.prodMap S) =
      intCompressionDimension a T + intCompressionDimension a S := by
  unfold intCompressionDimension
  rw [prodMap_pow_weight, prodMap_pow_weight, LinearMap.ker_prodMap, LinearMap.range_prodMap]
  rw [(Submodule.prodEquiv _ _).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod, Module.finrank_prod]
  push_cast
  ring

/-- Weight of a generator, calculated from its difference from identity. -/
def generatorWeight (a : ℕ) (G : Module.End F M) : ℤ :=
  intCompressionDimension a (G - 1)

theorem generatorWeight_similarity (a : ℕ) (e : M ≃ₗ[F] N)
    (G : Module.End F M) (H : Module.End F N)
    (h : e.toLinearMap.comp G = H.comp e.toLinearMap) :
    generatorWeight a G = generatorWeight a H := by
  apply intCompressionDimension_similarity a e
  ext x
  have hx := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
    map_sub, LinearEquiv.coe_coe] using congrArg (fun z => z - e x) hx

theorem generatorWeight_prod (a : ℕ) (G : Module.End F M) (H : Module.End F N) :
    generatorWeight a (G.prodMap H) = generatorWeight a G + generatorWeight a H := by
  have h : G.prodMap H - 1 = (G - 1).prodMap (H - 1) := by
    ext x <;> rfl
  unfold generatorWeight
  rw [h]
  exact intCompressionDimension_prod a (G - 1) (H - 1)

/-- Tensoring intertwining equivalences preserves generator weight. -/
theorem generatorWeight_tensor_congr (a : ℕ) (e : M ≃ₗ[F] M') (f : N ≃ₗ[F] N')
    (G : Module.End F M) (G' : Module.End F M')
    (H : Module.End F N) (H' : Module.End F N')
    (he : ∀ x, e (G x) = G' (e x)) (hf : ∀ x, f (H x) = H' (f x)) :
    generatorWeight a (TensorProduct.map G H) = generatorWeight a (TensorProduct.map G' H') := by
  apply generatorWeight_similarity a (TensorProduct.congr e f)
  apply TensorProduct.ext'
  intro x y
  simp [he, hf]

/-- Tensoring a binary direct sum distributes the integer weight. -/
theorem generatorWeight_tensor_prod_left (a : ℕ)
    (G : Module.End F M) (H : Module.End F N) (K : Module.End F Q) :
    generatorWeight a (TensorProduct.map (G.prodMap H) K) =
      generatorWeight a (TensorProduct.map G K) +
        generatorWeight a (TensorProduct.map H K) := by
  rw [← generatorWeight_prod]
  apply generatorWeight_similarity a (TensorProduct.prodLeft F F M N Q)
  apply TensorProduct.ext'
  rintro ⟨x,y⟩ z
  simp

/-- Commuting the two factors preserves the weight of a tensor generator. -/
theorem generatorWeight_tensor_comm (a : ℕ)
    (G : Module.End F M) (H : Module.End F N) :
    generatorWeight a (TensorProduct.map G H) = generatorWeight a (TensorProduct.map H G) := by
  apply generatorWeight_similarity a (TensorProduct.comm F M N)
  apply TensorProduct.ext'
  intro x y
  simp

/-- Reassociation preserves the weight of a triple tensor generator. -/
theorem generatorWeight_tensor_assoc (a : ℕ)
    (G : Module.End F M) (H : Module.End F N) (K : Module.End F Q) :
    generatorWeight a (TensorProduct.map (TensorProduct.map G H) K) =
      generatorWeight a (TensorProduct.map G (TensorProduct.map H K)) := by
  apply generatorWeight_similarity a (TensorProduct.assoc F M N Q)
  exact (TensorProduct.map_map_comp_assoc_eq G H K).symm

/-- Swapping the last two factors of a triple tensor generator preserves its weight. -/
theorem generatorWeight_tensor_swap (a : ℕ)
    (G : Module.End F M) (H : Module.End F N) (K : Module.End F Q) :
    generatorWeight a (TensorProduct.map (TensorProduct.map G H) K) =
      generatorWeight a (TensorProduct.map (TensorProduct.map G K) H) := by
  rw [generatorWeight_tensor_assoc, generatorWeight_tensor_assoc]
  apply generatorWeight_tensor_congr a (LinearEquiv.refl F M) (TensorProduct.comm F N Q)
  · intro x; rfl
  · intro x
    exact (LinearMap.congr_fun (TensorProduct.map_comp_comm_eq K H) x).symm

/-- Actual tensor-block weight, defined by kernel and image dimensions. -/
def tensorBlockWeight (F : Type*) [Field F] (a r s : ℕ) : ℤ :=
  generatorWeight a (TensorProduct.map (1 + shiftBy F r 1) (1 + shiftBy F s 1))

theorem tensorBlockWeight_comm (a r s : ℕ) :
    tensorBlockWeight F a r s = tensorBlockWeight F a s r :=
  generatorWeight_tensor_comm a _ _

/-- The true J₂ decomposition induces this scalar recurrence on tensor weights. -/
theorem tensorBlockWeight_step (a n s : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    tensorBlockWeight F a (n+2) s + tensorBlockWeight F a n s =
      generatorWeight (F:=F) (M:=((Fin 2 → F) ⊗[F] (Fin (n+1) → F)) ⊗[F] (Fin s → F)) a (TensorProduct.map
        (TensorProduct.map (1 + shiftBy F 2 1) (1 + shiftBy F (n+1) 1))
        (1 + shiftBy F s 1)) := by
  obtain ⟨e, he⟩ := tensorJordanTwo_decomposition (F:=F) n hn
  rw [tensorBlockWeight, tensorBlockWeight, ← generatorWeight_tensor_prod_left]
  exact generatorWeight_tensor_congr a e (LinearEquiv.refl F (Fin s → F)) _ _ _ _
    he (fun _ => rfl)

/-- The actual interior wave identity, in successor coordinates. -/
theorem tensorBlockWeight_wave_succ (a n m : ℕ)
    (hn : ((n+1:ℕ):F) ≠ 0) (hm : ((m+1:ℕ):F) ≠ 0) :
    tensorBlockWeight F a (n+2) (m+1) + tensorBlockWeight F a n (m+1) =
      tensorBlockWeight F a (n+1) (m+2) + tensorBlockWeight F a (n+1) m := by
  rw [tensorBlockWeight_comm a (n+1) (m+2), tensorBlockWeight_comm a (n+1) m,
    tensorBlockWeight_step a n (m+1) hn, tensorBlockWeight_step a m (n+1) hm]
  exact generatorWeight_tensor_swap a _ _ _

/-- The projective J₂ decomposition gives the endpoint recurrence. -/
theorem tensorBlockWeight_projective_succ (a n p : ℕ)
    (hn : ((n+1:ℕ):F) ≠ 0) (hp : (p:F)=0) :
    tensorBlockWeight F a (n+2) p + tensorBlockWeight F a n p =
      2 * tensorBlockWeight F a (n+1) p := by
  rw [tensorBlockWeight_step a n p hn, generatorWeight_tensor_swap]
  obtain ⟨e, he⟩ := tensorJordanTwo_projective_decomposition (F:=F) p hp
  have hc := generatorWeight_tensor_congr a e (LinearEquiv.refl F (Fin (n+1) → F))
    _ _ (1 + shiftBy F (n+1) 1) (1 + shiftBy F (n+1) 1) he (fun _ => rfl)
  rw [generatorWeight_tensor_prod_left] at hc
  rw [← hc]
  change tensorBlockWeight F a p (n+1) + tensorBlockWeight F a p (n+1) = _
  rw [tensorBlockWeight_comm a p (n+1)]
  ring

@[simp] theorem tensorBlockWeight_zero_left (a s : ℕ) :
    tensorBlockWeight F a 0 s = 0 := by
  have hdim : finrank F ((Fin 0 → F) ⊗[F] (Fin s → F)) = 0 := by
    rw [Module.finrank_tensorProduct]
    simp
  have hsub (U : Submodule F ((Fin 0 → F) ⊗[F] (Fin s → F))) : finrank F U = 0 := by
    have h := Submodule.finrank_le U
    omega
  unfold tensorBlockWeight generatorWeight intCompressionDimension
  rw [hsub, hsub]
  rfl

@[simp] theorem tensorBlockWeight_zero_right (a r : ℕ) :
    tensorBlockWeight F a r 0 = 0 := by
  rw [tensorBlockWeight_comm, tensorBlockWeight_zero_left]

/-- The one-dimensional Jordan block is the tensor unit. -/
theorem tensorBlockWeight_one_left_raw (a s : ℕ) :
    tensorBlockWeight F a 1 s = intCompressionDimension a (shiftBy F s 1) := by
  have hs : shiftBy F 1 1 = 0 := shiftBy_eq_zero F 1 1 le_rfl
  unfold tensorBlockWeight
  rw [hs, add_zero]
  have hc := generatorWeight_tensor_congr a (LinearEquiv.funUnique (Fin 1) F F)
    (LinearEquiv.refl F (Fin s → F)) (1 : Module.End F (Fin 1 → F))
    (1 : Module.End F F) (1 + shiftBy F s 1) (1 + shiftBy F s 1)
    (fun _ => rfl) (fun _ => rfl)
  rw [hc]
  have hd : generatorWeight a (TensorProduct.map (1 : Module.End F F) (1 + shiftBy F s 1)) =
      generatorWeight a (1 + shiftBy F s 1) := by
    apply generatorWeight_similarity a (TensorProduct.lid F (Fin s → F))
    apply TensorProduct.ext'
    intro x y
    simp
  rw [hd]
  simp [generatorWeight]

theorem tensorBlockWeight_one_left (a s : ℕ) (hs : s ≤ 2*a+1) :
    tensorBlockWeight F a 1 s = (min s (2*a+1-s) : ℕ) := by
  rw [tensorBlockWeight_one_left_raw]
  unfold intCompressionDimension
  rw [finrank_ker_shift, finrank_range_shift]
  omega

theorem tensorBlockWeight_one_right (a r : ℕ) (hr : r ≤ 2*a+1) :
    tensorBlockWeight F a r 1 = (min r (2*a+1-r) : ℕ) := by
  rw [tensorBlockWeight_comm, tensorBlockWeight_one_left a r hr]

/-- The interior wave identity for all indices strictly below the characteristic. -/
theorem tensorBlockWeight_wave (a p : ℕ) [Fact p.Prime] [CharP F p]
    (r s : ℕ) (hr : 1 ≤ r) (hrp : r < p) (hs : 1 ≤ s) (hsp : s < p) :
    tensorBlockWeight F a (r+1) s + tensorBlockWeight F a (r-1) s =
      tensorBlockWeight F a r (s+1) + tensorBlockWeight F a r (s-1) := by
  have hrc : (r:F) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff F p r).not.mpr (Nat.not_dvd_of_pos_of_lt hr hrp)
  have hsc : (s:F) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff F p s).not.mpr (Nat.not_dvd_of_pos_of_lt hs hsp)
  have h := tensorBlockWeight_wave_succ (F:=F) a (r-1) (s-1)
    (by simpa [Nat.sub_add_cancel hr] using hrc)
    (by simpa [Nat.sub_add_cancel hs] using hsc)
  convert h using 1 <;> congr 2 <;> omega

/-- The projective endpoint recurrence is also an actual tensor identity. -/
theorem tensorBlockWeight_projective_recurrence (a p : ℕ) [Fact p.Prime] [CharP F p]
    (r : ℕ) (hr : 1 ≤ r) (hrp : r < p) :
    tensorBlockWeight F a (r+1) p + tensorBlockWeight F a (r-1) p =
      2 * tensorBlockWeight F a r p := by
  have hrc : (r:F) ≠ 0 :=
    (CharP.cast_eq_zero_iff F p r).not.mpr (Nat.not_dvd_of_pos_of_lt hr hrp)
  have h := tensorBlockWeight_projective_succ (F:=F) a (r-1) p
    (by simpa [Nat.sub_add_cancel hr] using hrc) (CharP.cast_eq_zero F p)
  convert h using 1 <;> congr 2 <;> omega

end AsymptoticSierksma
end
end PortTensorWeight

/-! ### FusionRecurrence -/
section PortFusionRecurrence
/-!
# Algebraic consequences of the two-by-block recurrence

These are identities in an arbitrary commutative ring satisfying the stated
recurrence. They do not assume or assert a representation-ring realization.
-/


open scoped BigOperators

namespace AsymptoticSierksma

variable {R : Type*} [CommRing R]

/-- Staggered sums satisfy the same second-order recurrence. -/
theorem staggered_sum (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (f i + f (i + 1))) =
      (∑ i ∈ Finset.range (n + 2), f i) +
      (∑ i ∈ Finset.range n, f (i + 1)) := by
  simp only [Finset.sum_add_distrib, Finset.sum_range_succ]
  ring

/-- Reflection at the projective endpoint follows from the two-by-block recurrence. -/
theorem fusion_reflection (J : ℕ → R) {p : ℕ} (_hp : 2 ≤ p)
    (h0 : J 0 = 0) (h1 : J 1 = 1) (hp0 : J p = 0)
    (hrec : ∀ j, 1 ≤ j → j < p → J 2 * J j = J (j - 1) + J (j + 1)) :
    ∀ j, j < p → J (p - 1) * J j = J (p - j) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro hj; simp [h0, hp0]
  | one => intro hj; simp [h1]
  | more j ih0 ih1 =>
    intro hj
    have hi0 := ih0 (by omega)
    have hi1 := ih1 (by omega)
    have hr1 := hrec (j + 1) (by omega) (by omega)
    have hr2 := hrec (p - (j + 1)) (by omega) (by omega)
    have hm1 : p - (j + 1) - 1 = p - (j + 2) := by omega
    have hp1 : p - (j + 1) + 1 = p - j := by omega
    simp only [Nat.add_sub_cancel, hm1, hp1] at hr1 hr2
    linear_combination -(J (p - 1)) * hr1 + J 2 * hi1 - hi0 + hr2

/-- The sum appearing in the small-block tensor rule. -/
def fusionSum (J : ℕ → R) (m n : ℕ) : R :=
  ∑ i ∈ Finset.range n, J (m - n + 1 + 2 * i)

/-- The candidate product sum obeys the block recurrence away from the endpoints. -/
theorem fusionSum_recurrence (J : ℕ → R) {p m n : ℕ}
    (hmn : n + 2 ≤ m) (hmp : m + (n + 2) ≤ p)
    (hrec : ∀ j, 1 ≤ j → j < p → J 2 * J j = J (j - 1) + J (j + 1)) :
    J 2 * fusionSum J m (n + 1) = fusionSum J m (n + 2) + fusionSum J m n := by
  let f : ℕ → R := fun i => J (m - (n + 2) + 1 + 2 * i)
  calc
    J 2 * fusionSum J m (n + 1) =
        ∑ i ∈ Finset.range (n + 1), J 2 * J (m - (n + 1) + 1 + 2 * i) := by
      rw [fusionSum, Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), (f i + f (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hr := hrec (m - (n + 1) + 1 + 2 * i) (by omega) (by omega)
      rw [hr]
      dsimp [f]
      congr 1 <;> congr 1 <;> omega
    _ = (∑ i ∈ Finset.range (n + 2), f i) +
        (∑ i ∈ Finset.range n, f (i + 1)) := staggered_sum f n
    _ = fusionSum J m (n + 2) + fusionSum J m n := by
      unfold fusionSum
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [f]
      congr 1
      omega

/-- Small-block product rule, proved by the recurrence alone. -/
theorem fusion_small_product (J : ℕ → R) {p : ℕ}
    (h0 : J 0 = 0) (h1 : J 1 = 1)
    (hrec : ∀ j, 1 ≤ j → j < p → J 2 * J j = J (j - 1) + J (j + 1)) :
    ∀ m n, n ≤ m → m + n ≤ p → J m * J n = fusionSum J m n := by
  intro m n
  induction n using Nat.twoStepInduction with
  | zero => intro _ _; simp [h0, fusionSum]
  | one =>
    intro hm hp
    simp only [h1, mul_one, fusionSum, Finset.sum_range_one, Nat.mul_zero, Nat.add_zero]
    congr 1
    omega
  | more n ih0 ih1 =>
    intro hm hp
    have hi0 := ih0 (by omega) (by omega)
    have hi1 := ih1 (by omega) (by omega)
    have hr := hrec (n + 1) (by omega) (by omega)
    have hs := fusionSum_recurrence J hm hp hrec
    simp only [Nat.add_sub_cancel] at hr
    linear_combination -(J m) * hr + J 2 * hi1 - hi0 + hs

end AsymptoticSierksma
end PortFusionRecurrence

/-! ### BlockBounds -/
section PortBlockBounds
open Finset
namespace AsymptoticSierksma

def shortFusionWeight (a s : ℕ) : ℕ :=
  ∑ i ∈ range s, min (a - s + 1 + 2 * i) (a + s - 2 * i)

lemma shortFusionWeight_zero (a : ℕ) : shortFusionWeight a 0 = 0 := by
  simp [shortFusionWeight]

lemma shortFusionWeight_one (a : ℕ) (ha : 1 ≤ a) : shortFusionWeight a 1 = a := by
  simp [shortFusionWeight]
  omega

lemma shortFusionWeight_step (a s : ℕ) (hs : s + 2 ≤ a) :
    shortFusionWeight a (s + 2) = shortFusionWeight a s + (2 * a - 2 * s - 1) := by
  unfold shortFusionWeight
  rw [sum_range_succ', sum_range_succ]
  have hmid :
      (∑ i ∈ range s, min (a - (s + 2) + 1 + 2 * (i + 1))
        (a + (s + 2) - 2 * (i + 1))) =
      ∑ i ∈ range s, min (a - s + 1 + 2 * i) (a + s - 2 * i) := by
    apply sum_congr rfl
    intro i hi
    congr 1 <;> omega
  rw [hmid]
  have he : min (a - (s + 2) + 1 + 2 * (s + 1))
        (a + (s + 2) - 2 * (s + 1)) +
      min (a - (s + 2) + 1 + 2 * 0) (a + (s + 2) - 2 * 0) =
      2 * a - 2 * s - 1 := by omega
  omega

lemma shortFusionWeight_exact (a s : ℕ) (hs : s ≤ a) :
    2 * shortFusionWeight a s = s * (2 * a + 1 - s) := by
  induction s using Nat.twoStepInduction with
  | zero => simp [shortFusionWeight_zero]
  | one => rw [shortFusionWeight_one a hs]; omega
  | more s ih0 ih1 =>
    rw [shortFusionWeight_step a s hs]
    have h0 := ih0 (by omega)
    have ha : s ≤ a := by omega
    have h1 : 2 * a - 2 * s - 1 + (2 * s + 1) = 2 * a := by omega
    have h2 : 2 * a + 1 - s + s = 2 * a + 1 := by omega
    have h3 : 2 * a + 1 - (s + 2) + (s + 2) = 2 * a + 1 := by omega
    nlinarith

end AsymptoticSierksma

namespace AsymptoticSierksma

/-- Dimension of ker(T^(a+1))/im(T^a) on a size-s nilpotent Jordan block,
expressed arithmetically. The linear algebra interpretation is not asserted here. -/
def blockKernelQuotientCount (a s : ℕ) : ℕ := min s (a + 1) - (s - a)

lemma blockKernelQuotientCount_eq (a s : ℕ) (hs : s ≤ 2 * a + 1) :
    blockKernelQuotientCount a s = min s (2 * a + 1 - s) := by
  unfold blockKernelQuotientCount
  omega

/-- The sum of the block weights in the stable Clebsch-Gordan list for a block
of size `a` tensored with a block of size `s`. Reflection at `2*a+1` preserves
the weight, so the shorter list is enough for this numerical definition. -/
def fusionWeight (a s : ℕ) : ℕ :=
  shortFusionWeight a (min s (2 * a + 1 - s))

lemma fusionWeight_exact (a s : ℕ) (hs : s ≤ 2 * a + 1) :
    2 * fusionWeight a s = s * (2 * a + 1 - s) := by
  unfold fusionWeight
  have ht : min s (2 * a + 1 - s) ≤ a := by omega
  rw [shortFusionWeight_exact a _ ht]
  have hp : 2 * a + 1 - s + s = 2 * a + 1 := by omega
  by_cases h : s ≤ 2 * a + 1 - s
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]
    have hsub : 2 * a + 1 - (2 * a + 1 - s) = s := by omega
    rw [hsub, mul_comm]

lemma fusionWeight_expansion (a s : ℕ) (hs : s ≤ 2 * a + 1) :
    (2 * a + 1) * min s (2 * a + 1 - s) ≤ 4 * fusionWeight a s := by
  have ht : min s (2 * a + 1 - s) ≤ a := by omega
  have he := shortFusionWeight_exact a (min s (2 * a + 1 - s)) ht
  have hp : 2 * a + 1 - min s (2 * a + 1 - s) ≥ a + 1 := by omega
  have hpos : min s (2 * a + 1 - s) ≥ 0 := Nat.zero_le _
  unfold fusionWeight
  nlinarith

/-- Purely numerical weighted-block induction. The hypotheses are an explicit
recurrence for block multiplicities, not a representation-theoretic theorem. -/
theorem blockMultiplicity_bound (a : ℕ)
    (counts : ℕ → Fin (2 * a + 2) → ℕ)
    (hzero : (∑ s, counts 0 s * min s.val (2 * a + 1 - s.val)) = 1)
    (hstep : ∀ b,
      (∑ s, counts (b + 1) s * min s.val (2 * a + 1 - s.val)) =
      ∑ s, counts b s * fusionWeight a s.val) (b : ℕ) :
    (2 * a + 1)^b ≤ 4^b * ∑ s, counts b s * min s.val (2 * a + 1 - s.val) := by
  induction b with
  | zero => simp [hzero]
  | succ b ih =>
    have hlocal : (2 * a + 1) *
        (∑ s, counts b s * min s.val (2 * a + 1 - s.val)) ≤
        4 * ∑ s, counts b s * fusionWeight a s.val := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro s hs
      have hf := fusionWeight_expansion a s.val (by omega)
      nlinarith
    rw [pow_succ, pow_succ, hstep]
    calc
      _ ≤ (4^b * ∑ s, counts b s * min s.val (2 * a + 1 - s.val)) *
          (2 * a + 1) := Nat.mul_le_mul_right _ ih
      _ = 4^b * ((2 * a + 1) *
          ∑ s, counts b s * min s.val (2 * a + 1 - s.val)) := by ring
      _ ≤ 4^b * (4 * ∑ s, counts b s * fusionWeight a s.val) :=
        Nat.mul_le_mul_left _ hlocal
      _ = _ := by ring

end AsymptoticSierksma
end PortBlockBounds

/-! ### ScalarFusion -/
section PortScalarFusion
open scoped BigOperators
namespace AsymptoticSierksma

/-- The small-block list solves the discrete wave equation, for any scalar weights. -/
theorem fusionSum_wave (w : ℕ → ℤ) (m n : ℕ) (hm : n + 2 ≤ m) :
    fusionSum w (m - 1) (n + 1) + fusionSum w (m + 1) (n + 1) =
      fusionSum w m (n + 2) + fusionSum w m n := by
  let f : ℕ → ℤ := fun i => w (m - (n + 2) + 1 + 2 * i)
  have he0 : fusionSum w (m - 1) (n + 1) = ∑ i ∈ Finset.range (n+1), f i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    congr 1
    omega
  have he1 : fusionSum w (m + 1) (n + 1) = ∑ i ∈ Finset.range (n+1), f (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    congr 1
    omega
  have he2 : fusionSum w m n = ∑ i ∈ Finset.range n, f (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    congr 1
    omega
  rw [he0, he1, he2, ← Finset.sum_add_distrib, staggered_sum]
  rfl

/-- Scalar small-block fusion follows from the wave recurrence, without
constructing a representation ring or using block-multiplicity uniqueness. -/
theorem scalarFusion_small (F : ℕ → ℕ → ℤ) (w : ℕ → ℤ) (p : ℕ)
    (hzero : ∀ r, F r 0 = 0) (hone : ∀ r, r < p → F r 1 = w r)
    (hrec : ∀ r s, 1 ≤ r → r < p → 1 ≤ s → s < p →
      F (r+1) s + F (r-1) s = F r (s+1) + F r (s-1)) :
    ∀ m n, n ≤ m → m + n ≤ p → m < p → F m n = fusionSum w m n := by
  intro m n
  induction n using Nat.twoStepInduction generalizing m with
  | zero => intro hm hp hmp; simp [hzero, fusionSum]
  | one =>
    intro hm hp hmp
    rw [hone m hmp]
    simp only [fusionSum, Finset.sum_range_one, Nat.mul_zero, Nat.add_zero]
    congr 1
    omega
  | more n ih0 ih1 =>
    intro hm hp hmp
    have hi0 := ih0 m (by omega) (by omega) hmp
    have hil := ih1 (m-1) (by omega) (by omega) (by omega)
    have hir := ih1 (m+1) (by omega) (by omega) (by omega)
    have hr := hrec m (n+1) (by omega) hmp (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hr
    rw [hi0, hil, hir] at hr
    have hs := fusionSum_wave w m n hm
    linear_combination hs - hr

/-- Reflection of the initial weight vector propagates through the scalar
wave recurrence on the finite path. -/
theorem scalarFusion_reflection (F : ℕ → ℕ → ℤ) (p : ℕ)
    (hzero : ∀ s, F 0 s = 0)
    (hone : ∀ s, s ≤ p → F 1 s = (min s (p-s) : ℕ))
    (hleft : ∀ r, F r 0 = 0) (hright : ∀ r, r < p → F r p = 0)
    (hrec : ∀ r s, 1 ≤ r → r < p → 1 ≤ s → s < p →
      F (r+1) s + F (r-1) s = F r (s+1) + F r (s-1)) :
    ∀ r, r < p → ∀ s, s ≤ p → F r (p-s) = F r s := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intro hr s hs; simp [hzero]
  | one =>
    intro hr s hs
    rw [hone _ (by omega), hone _ hs]
    congr 1
    have h : p - (p-s) = s := by omega
    rw [h, min_comm]
  | more r ih0 ih1 =>
    intro hr s hs
    by_cases hs0 : s = 0
    · subst s; simp [hleft, hright _ hr]
    by_cases hsp : s = p
    · subst s; simp [hleft, hright _ hr]
    have hslo : 1 ≤ s := by omega
    have hshi : s < p := by omega
    have h1 := hrec (r+1) s (by omega) (by omega) hslo hshi
    have h2 := hrec (r+1) (p-s) (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    have helo : p-s+1 = p-(s-1) := by omega
    have hehi : p-s-1 = p-(s+1) := by omega
    rw [helo, hehi, ih1 (by omega) (s-1) (by omega),
      ih1 (by omega) (s+1) (by omega), ih0 (by omega) s hs] at h2
    linear_combination h2 - h1

/-- The projective endpoint is zero by the boundary two-by-block recurrence;
no separate theorem about tensoring arbitrary modules with free modules is needed. -/
theorem scalarFusion_projective_boundary (F : ℕ → ℕ → ℤ) (p : ℕ)
    (hzero : F 0 p = 0) (hone : F 1 p = 0)
    (hrec : ∀ r, 1 ≤ r → r < p →
      F (r+1) p + F (r-1) p = 2 * F r p) :
    ∀ r, r ≤ p → F r p = 0 := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intro hr; exact hzero
  | one => intro hr; exact hone
  | more r ih0 ih1 =>
    intro hr
    have h := hrec (r+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [ih0 (by omega), ih1 (by omega)] at h
    simpa [Nat.add_assoc] using h

/-- The scalar value of tensoring with a half-sized block, from the actual
block recurrence and additivity alone. -/
theorem scalarFusion_half_eq (F : ℕ → ℕ → ℤ) (a : ℕ) (ha : 1 ≤ a)
    (hzero : ∀ s, F 0 s = 0)
    (hone : ∀ s, s ≤ 2*a+1 → F 1 s = (min s (2*a+1-s) : ℕ))
    (hleft : ∀ r, F r 0 = 0)
    (hright : ∀ r, r < 2*a+1 → F r (2*a+1) = 0)
    (hcol : ∀ r, r < 2*a+1 → F r 1 = (min r (2*a+1-r) : ℕ))
    (hrec : ∀ r s, 1 ≤ r → r < 2*a+1 → 1 ≤ s → s < 2*a+1 →
      F (r+1) s + F (r-1) s = F r (s+1) + F r (s-1))
    (s : ℕ) (hs : s ≤ 2*a+1) : F a s = (fusionWeight a s : ℕ) := by
  let t := min s (2*a+1-s)
  have ht : t ≤ a := by dsimp [t]; omega
  have he : F a s = F a t := by
    by_cases hst : s ≤ 2*a+1-s
    · simp only [t, min_eq_left hst]
    · dsimp [t]
      rw [min_eq_right (by omega)]
      exact (scalarFusion_reflection F (2*a+1) hzero hone hleft hright hrec a
        (by omega) s hs).symm
  rw [he]
  have hsmall := scalarFusion_small F (fun s => (min s (2*a+1-s) : ℕ))
    (2*a+1) hleft hcol hrec a t ht (by omega) (by omega)
  rw [hsmall]
  unfold fusionWeight shortFusionWeight fusionSum
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 1
  congr 1
  dsimp [t] at ht hi' ⊢
  omega

/-- The exact integer identity giving the blockwise expansion bound. -/
theorem scalarFusion_half_exact (F : ℕ → ℕ → ℤ) (a : ℕ)
    (hhalf : ∀ s, s ≤ 2*a+1 → F a s = (fusionWeight a s : ℕ))
    (s : ℕ) (hs : s ≤ 2*a+1) :
    2 * F a s = (s : ℤ) * ((2*a+1-s : ℕ) : ℤ) := by
  rw [hhalf s hs]
  exact_mod_cast fusionWeight_exact a s hs

end AsymptoticSierksma
end PortScalarFusion

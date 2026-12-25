module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.HcoordEach

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : AddMonoidAlgebraData} {J submoduleSubmonoidEnd T : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T]
  (A : matrixAddSubgroup x w) (IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : intermediateFieldMatrix x ↪ Fin w) (c : J → Bool ⊕ submoduleSubmonoidEnd → F)
  (y : J → addSubgroupInProof x w → F) (t : J → Bool × addSubgroupInProof x w → F)

def polynomialInProof_2 (u : J → matrixInProof_45 x w → F) (σ : J → submoduleInProof_7 x w → F) : submoduleInProof_3 := ∏ j, existsMatrixTrace A (c j) (u j) (σ j) (y j) (t j)
def InjInjectiveCatData (u : J → matrixInProof_45 x w → F) (σ : J → submoduleInProof_7 x w → F) (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) : submoduleInProof_3 :=
  polynomialInProof_2 A c y t u σ * ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => u j (.inl k)) σ κ (Y κ)
def IsLeftCondition (u : J → matrixInProof_45 x w → F) (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) : submoduleInProof_3 := (∏ o, PrImpl (finiteDimensionalNeIsIntegral etaleLam em c u o)) * ∏ κ, PrImpl (Y κ)
def RangeRenamingAddSubgroupCondition (D i : ℕ) (p : AddMonoidAlgebraData) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F),
  rangeRenaming (fun j k => c (j, k)) → FilterExpCondition_2 D i p u m
    (fun z : J × addSubgroupInProof κ w → F => adjoinEqTop (∀ a b, InlInrCondition (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * PrImpl y) fun _ y => traceLePow_2 y

variable {A c y t}
lemma valueEqZero_219 (h1 : ElimCondition A) {u σ} (h : polynomialInProof_2 A c y t u σ ≠ 0) (j : J) :
    ActInrCondition (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  valueEqZero_7 h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma etaleLamEqRangeRenaming (h1 : ElimCondition A) (u σ Y) : InjInjectiveCatData A IsOpenIsConnectedCondition c y t u σ Y * IsLeftCondition etaleLam em c u Y =
    adjoinEqTop (rangeRenaming c ∧ ∀ j, u j = u (fderivIdentityInl c j)) * polynomialInProof_2 A c y t u σ *
      ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => u j (.inl k)) σ κ (Y κ) * PrImpl (Y κ) := by
  by_cases z : polynomialInProof_2 A c y t u σ = 0
  · simp [InjInjectiveCatData, z]
  rw [InjInjectiveCatData, IsLeftCondition, etaleLamEqRangeRenaming_2 etaleLam em fun j => ⟨(valueEqZero_219 h1 z j).1, (valueEqZero_219 h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma mulLeR_3 {a : submoduleInProof_3} {r : ℝ} (h : idealEqLog D a ≤ r) (q : Prop) : idealEqLog D (a * adjoinEqTop q) ≤ r :=
  mulLeCard.trans ((mul_le_of_le_one_right (valueNonneg ..) (oneBound_3 q)).trans h)
lemma prodLeCard_2 {I : Type} [Fintype I] {f : I → submoduleInProof_3} {n : ℕ} (h : ∀ j, idealEqLog D (f j) ≤ 2 ^ n) :
    idealEqLog D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (prodBound ..).trans ((prod_le_prod₀ (fun _ _ => valueNonneg ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma polynomialLeCard_4 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    CoeffSupportCondition i (i + 1) (polynomialInProof_2 A c y t u σ) ∧ idealEqLog D (polynomialInProof_2 A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨CoeffSupportCondition.inlMemInr fun j _ => ?_, prodLeCard_2 fun j => ?_⟩ <;> unfold existsMatrixTrace submoduleInProof_94 <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (SignTypeExactsCondition.adjoinEqTop _).epImpl, (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (SignTypeExactsCondition.adjoinEqTop _).epImpl, (hA ..).2,
    mulLeR_3 (hA ..).2 _, mulLeR_3 ((oneBound_3 _).trans (one_le_pow₀ one_le_two)) _]

lemma rangeRenamingGt (h1 : ElimCondition A) (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (h3 : RangeRenamingAddSubgroupCondition IsOpenIsConnectedCondition D (i + 1) p u m) (U : J → matrixInProof_45 x w → F) (σ : J → submoduleInProof_7 x w → F) :
    FilterExpCondition_2 D (i + 1) p (card (intermediateFieldInProof_6 x) * u) (card J * (2 * s) + card (intermediateFieldInProof_6 x) * m)
      (fun _ : Unit => adjoinEqTop (rangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialInProof_2 A c y t U σ * adjoinEqTop (∀ j, σ j = σ (fderivIdentityInl c j)))
      (fun _ (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) => adjoinEqTop (rangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialInProof_2 A c y t U σ *
        ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => U j (.inl k)) σ κ (Y κ) * PrImpl (Y κ)) fun _ Y b => ∑ κ, traceLePow_2 (Y κ) b := by
  by_cases z : adjoinEqTop (rangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialInProof_2 A c y t U σ = 0
  · exact constAevalIff (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨hvImpl, e⟩ := prodIdentityIndep (left_ne_zero_of_mul z)
  have z := valueEqZero_219 h1 (right_ne_zero_of_mul z)
  have h := fderivIdentity_4 c hvImpl
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (fderivIdentityInl c j) (.inl k) := fun j => by rw [← e j]
  have k := FilterExpCondition_2.inlMemInr fun κ : intermediateFieldInProof_6 x => constAevalIffGt
    (h3 κ.2 _ (iffRangeRenamingMatrix (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (addGtMul_2 k (fun _ => adjoinEqTop (rangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialInProof_2 A c y t U σ)
    (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul ((polynomialLeCard_4 hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (polynomialInProof_2 A c y t U σ) _ ▸ mulLeR_3 (polynomialLeCard_4 hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prodIdentity, intermediateFieldIff_2 h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma cardGtSum (h1 : ElimCondition A) (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (h3 : RangeRenamingAddSubgroupCondition IsOpenIsConnectedCondition D (i + 1) p u m) (v : J → matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) :
    FilterExpCondition_2 D (i + 1) p (card (intermediateFieldInProof_6 x) * u) (card J * (2 * s) + card (intermediateFieldInProof_6 x) * m) (fun _ : Unit => hcoordEach A c y t v)
      (fun _ Y => InjInjectiveCatData A IsOpenIsConnectedCondition c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        IsLeftCondition etaleLam em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, traceLePow_2 (Y κ) b := by
  have e : hcoordEach A c y t v = adjoinEqTop (rangeRenaming c ∧ ∀ j, (fun k => v j (.inl k)) = fun k => v (fderivIdentityInl c j) (.inl k)) *
      polynomialInProof_2 A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      adjoinEqTop (∀ j, (fun k => v j (.inr k)) = fun k => v (fderivIdentityInl c j) (.inr k)) := by
    rw [mul_right_comm, mulIdentity_11, hcoordEach, ← mul_assoc, mulIdentity_11]
    refine congrArg (· * _) (propextExactsEq ?_)
    simp only [funext_iff, Sum.forall (α := matrixInProof_45 x w), forall_and, and_assoc]
  simp only [e, etaleLamEqRangeRenaming IsOpenIsConnectedCondition etaleLam em h1]
  exact rangeRenamingGt IsOpenIsConnectedCondition h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.SupportMonomial

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {A B : M.Sub Unit}

structure InsertUnionCondition (A : M.Sub Unit) (c c' : BinaryForms.TopIntSmulSubData M) : Prop where
  comapBound : L2Filtration.PairingsCancelAt c.z c.z' A
  wideInProof : L2Filtration.PairingsCancelAt c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace InsertUnionCondition
variable {c c' : BinaryForms.TopIntSmulSubData M} (h : InsertUnionCondition A c c')
include h
theorem symm : InsertUnionCondition A c' c := ⟨h.wideInProof, h.comapBound, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : InsertUnionCondition A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.comapBound.smul _, h.wideInProof.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [BinaryForms.TopIntSmulSubData.smul, L2Filtration.stepBoundInProof hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SaturatedFamily M} (hConstBound : 𝔟 ≤ SaturatedFamily.const A)
include hg hConstBound
private theorem transEqConstIdentityEq (R j : ℕ) : 𝔟.oneLeValuation g c.z R j ⊓ A = 𝔟.oneLeValuation g c'.z R j ⊓ A := by
  have supportMemIdeal : 𝔟.supportMemIdeal g (2 * R + 1) ≤ piSubspace fun _ => A := (SaturatedFamily.iSupMonoSubmoduleSystemLe_2 hConstBound g _).trans_eq (SaturatedFamily.constIdentity A hg _)
  have weierstrassPIdentity : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.supportMemIdeal g (2 * R + 1) ⊓ piSubspace (fun i => z.step (a i)) =
      𝔟.supportMemIdeal g (2 * R + 1) ⊓ piSubspace fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← submoduleSystemSubGt, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans supportMemIdeal
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.supportMemIdeal g (2 * R + 1) ⊓ X).map (coordImpl K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : arithmeticAction M.W (coordImpl K _ j) x = ∑ i, coordImpl K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [arithmeticActionEqSum]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((iffEquivIdentity _ x).1 (supportMemIdeal hx.1) i)
  rw [SaturatedFamily.oneLeValuation, SaturatedFamily.oneLeValuation, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), weierstrassPIdentity c.z, weierstrassPIdentity c'.z]
  simp only [h.z]

private theorem transEqConstIdentityLe (hR : c.R = c'.R) : 𝔟.subInProof_12 g c ≤ 𝔟.subInProof_12 g c' := by
  have le : 𝔟.subInProof_12 g c ≤ A :=
    (SaturatedFamily.iSupMonoInfLeInfRightLe c hConstBound).trans_eq ((SaturatedFamily.constIdentity_5 hg c A).trans (c.sIdentity_8 h.comapBound))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.oneLeValuation g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.oneLeValuation g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.transEqConstIdentityEq hg hConstBound, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem wideSupportMonomialEq : 𝔟.subInProof_12 g c = 𝔟.subInProof_12 g c' := by
  let wide : BinaryForms.TopIntSmulSubData M → ℕ → BinaryForms.TopIntSmulSubData M := fun c n => ⟨c.z, c.z', c.R + n, c.topInProof, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.subInProof_12 g (wide c n) = 𝔟.subInProof_12 g c := fun c n =>
    SaturatedFamily.submonoidEndIsomorphicEq hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : InsertUnionCondition A (wide c c'.R) (wide c' c.R) := ⟨h.comapBound, h.wideInProof, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.transEqConstIdentityLe hg hConstBound (add_comm _ _)) (H.symm.transEqConstIdentityLe hg hConstBound (add_comm _ _))
end InsertUnionCondition

private theorem matrixNeZero_3 (s : OnePoint K) : (toZeroMatrix s).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero

variable [Infinite K] {Λ : Frobenius K} (j : ℕ) (s : OnePoint K)

private theorem submonoidEndBound_19 (x : submonoidEnd_2 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, RealValuedLattice.rankDistance x (submonoidEnd_2.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, isOpenMemTarget⟩ := x.2 ε hε
  have up : ∀ k, ∃ limInProof_3 h', submonoidEnd_2.gen Λ (k + f) limInProof_3 h' = submonoidEnd_2.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨limInProof_3, h', e⟩ := ih
      exact ⟨limInProof_3.pull Λ, _, by rw [add_right_comm, submonoidEnd_2.subfieldEqAlgebraMap _ h', e]⟩
  obtain ⟨limInProof_3, h', e⟩ := up j
  exact ⟨f, limInProof_3, h', e ▸ (submonoidEnd_2.iffSubBoundMonotone _ _ ε).2 isOpenMemTarget⟩

private theorem genIdentity_6 (A : M.Sub Unit) (f : ℕ) : submonoidEnd_2.coeffEqSupport Λ A = submonoidEnd_2.gen Λ f (.const A) (SaturatedFamily.constEqZero A).1 :=
  submonoidEnd_2.ext fun _ => (SaturatedFamily.constEqS A _).symm

private theorem submonoidEndEqA {c : BinaryForms.TopIntSmulSubData M} (h : L2Filtration.PairingsCancelAt c.z c.z' A) : submonoidEnd_2.submonoidEndSub j s c (submonoidEnd_2.coeffEqSupport Λ A) = A := by
  rw [genIdentity_6 A (j + 0), submonoidEnd_2.genEqSmul, SaturatedFamily.constIdentity_5 (matrixNeZero_3 _)]
  exact (c.smul (Λ.q ^ 0)).sIdentity_8 (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem InsertUnionCondition.submonoidEndSub {c c' : BinaryForms.TopIntSmulSubData M} (h : InsertUnionCondition A c c') {y : submonoidEnd_2 Λ M} (hy : y ≤ submonoidEnd_2.coeffEqSupport Λ A) :
    submonoidEnd_2.submonoidEndSub j s c y = submonoidEnd_2.submonoidEndSub j s c' y := by
  refine RealValuedLattice.aEqB_5 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RealValuedLattice.valueNonneg_8 _ _))
  obtain ⟨i, 𝔟, fin, isOpenMemTarget⟩ := submonoidEndBound_19 j y (half_pos hε)
  have valuationIff_2 : RealValuedLattice.rankDistance y (submonoidEnd_2.gen Λ (j + i) _ (fin.degreeOfLeN (SaturatedFamily.constEqZero A).1)) ≤ ε / 2 := by
    rw [submonoidEnd_2.genIdentity_2 _ fin (SaturatedFamily.constEqZero A).1, ← genIdentity_6, ← inf_eq_left.2 hy]
    exact (RealValuedLattice.relIdentityAddLeAddLe _ _ _).trans isOpenMemTarget
  have evalBoundInProof : ∀ c : BinaryForms.TopIntSmulSubData M, RealValuedLattice.rankDistance (submonoidEnd_2.submonoidEndSub j s c y)
      (submonoidEnd_2.submonoidEndSub j s c (submonoidEnd_2.gen Λ (j + i) _ (fin.degreeOfLeN (SaturatedFamily.constEqZero A).1))) ≤ ε / 2 := fun c =>
    (RealValuedLattice.subBound_4 (submonoidEnd_2.submonoidEndSub j s c).monotone (submonoidEnd_2.onePointSubmonoidEndEq j s c) _ _).trans valuationIff_2
  have h₁ := evalBoundInProof c
  have h₂ := evalBoundInProof c'
  rw [submonoidEnd_2.genEqSmul] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).wideSupportMonomialEq (matrixNeZero_3 _) fun _ => inf_le_right] at h₁
  rw [RealValuedLattice.supCommInfCommEq] at h₂
  linarith [RealValuedLattice.relBound_4 (submonoidEnd_2.submonoidEndSub j s c y) _ (submonoidEnd_2.submonoidEndSub j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem submonoidEndIdentity_17 {c : BinaryForms.TopIntSmulSubData M} (hAB : A ⊓ B = ⊥) (hA : L2Filtration.PairingsCancelAt c.z c.z' A) (hB : L2Filtration.PairingsCancelAt c.z c.z' B)
    {x : submonoidEnd_2 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    submonoidEnd_2.submonoidEndSub j s c x ⊓ A = submonoidEnd_2.submonoidEndSub j s c (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← RealValuedLattice.val_sup_add_val_inf, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), CompleteRankLattice.val_bot, add_zero]
  have sum : val x = val (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) + val (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((submonoidEnd_2.tendstoGt_2 x (submonoidEnd_2.coeffEqSupport Λ A)).add (submonoidEnd_2.tendstoGt_2 x (submonoidEnd_2.coeffEqSupport Λ B))).congr fun t => ?_)
    rw [← submonoidEnd_2.aevalEqEval_2 t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, L2Filtration.PairingsCancelAt c.z c.z' A → submonoidEnd_2.submonoidEndSub j s c (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) ≤ A := fun hA =>
    ((submonoidEnd_2.submonoidEndSub j s c).monotone inf_le_right).trans_eq (submonoidEndEqA j s hA)
  have split : submonoidEnd_2.submonoidEndSub j s c (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) ⊔ submonoidEnd_2.submonoidEndSub j s c (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) = submonoidEnd_2.submonoidEndSub j s c x :=
    RealValuedLattice.aEqB_3
      (sup_le ((submonoidEnd_2.submonoidEndSub j s c).monotone inf_le_left) ((submonoidEnd_2.submonoidEndSub j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), submonoidEnd_2.onePointSubmonoidEndEq, submonoidEnd_2.onePointSubmonoidEndEq, submonoidEnd_2.onePointSubmonoidEndEq, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem stepIdentity_43 {e c c' : BinaryForms.TopIntSmulSubData M} (ξ : submonoidEnd Λ M) (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps e.z e.z' (ξ.ringHomBound t))
    (hc : L2Filtration.PairingsCancelOnSteps e.z e.z' c.z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' c.z') (hc' : L2Filtration.PairingsCancelOnSteps e.z e.z' c'.z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ iteratedPreimage e m = c'.z.step t ⊓ iteratedPreimage e m ∧
      c.z'.step t ⊓ iteratedPreimage e m = c'.z'.step t ⊓ iteratedPreimage e m) (t : ℝ) :
    (ξ.subInProof_12 j s c).step t ⊓ iteratedPreimage e m = (ξ.subInProof_12 j s c').step t ⊓ iteratedPreimage e m := by
  have k := c.topInProof.matrixNonposMatrixIdentity_2 e.topInProof hc.1 hc.2
  have k' := c'.topInProof.matrixNonposMatrixIdentity_2 e.topInProof hc'.1 hc'.2
  have H : InsertUnionCondition (iteratedPreimage e m) c c' :=
    ⟨iteratedPreimage_3 c.topInProof k.1 k.2 m, iteratedPreimage_3 c'.topInProof k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ iteratedPreimage e m) ⊔ ((ξ.step t).1 u ⊓ sumMemSubmodule_2 e m) := fun u =>
    sEqIteratedPreimage (hξ u t) m
  exact (submonoidEndIdentity_17 j s (iteratedPreimageEqBot_2 e m) H.comapBound (iteratedPreimageHz c.topInProof k.1 k.2 m) split).trans
    ((H.submonoidEndSub j s inf_le_right).trans
      (submonoidEndIdentity_17 j s (iteratedPreimageEqBot_2 e m) H.wideInProof (iteratedPreimageHz c'.topInProof k'.1 k'.2 m) split).symm)

theorem topHcEq {e c c' : BinaryForms.TopIntSmulSubData M} {cs : ℤ → BinaryForms.TopIntSmulSubData M} {k : ℤ → ℤ} (hc : SupportMonomialComapBoundStepStep e c cs)
    (hc' : SupportMonomialComapBoundStepStep e c' fun m => supportMonomial_11 (cs m) (k m)) (ξ : submonoidEnd Λ M) (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps e.z e.z' (ξ.ringHomBound t))
    (hk : ∀ m, L2Filtration.PairingsCancelOnSteps e.z e.z' (cs m).z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' (cs m).z') : ξ.subInProof_12 j s c' = ξ.subInProof_12 j s c := by
  refine L2Filtration.ext (funext fun t => sEqT (ξ.submonoidEndHz j s c' e.topInProof hξ hc'.comapBound.1 hc'.comapBound.2 t)
    (ξ.submonoidEndHz j s c e.topInProof hξ hc.comapBound.1 hc.comapBound.2 t) fun m _ => ?_)
  rw [stepIdentity_43 j s ξ hξ hc'.comapBound (supportMonomial_12 (hk m) _) (hc'.eq m),
    stepIdentity_43 j s ξ hξ hc.comapBound (hk m) (hc.eq m), ξ.submonoidEndIsomorphicEq j s (cs m) _ (k m) rfl rfl]

end ArithmeticProofFramework.ResidueGeometry

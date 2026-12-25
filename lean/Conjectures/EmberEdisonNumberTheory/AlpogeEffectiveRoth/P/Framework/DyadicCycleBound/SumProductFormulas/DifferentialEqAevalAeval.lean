module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)

def differentialEqAevalAeval (A B : 𝓛.subringMvPolynomial) (t : Fin (𝓛.H + 2)) : 𝓛.subringMvPolynomial := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma iffExistsSuccAboveEqSuccAbove (c : Fin (𝓛.H + 1)) (s s' : 𝓛.subringMvPolynomial) :
    (𝓛.toFunSuccAbove c s).2 = (𝓛.toFunSuccAbove c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma lastIff (A B : 𝓛.subringMvPolynomial) (sg : Fin (𝓛.H + 2) → 𝓛.subringMvPolynomial) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) ↔ sg = 𝓛.differentialEqAevalAeval A B := by
  simp only [iffExistsSuccAboveEqSuccAbove]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold differentialEqAevalAeval
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [differentialEqAevalAeval]
    · funext g p; simp [differentialEqAevalAeval, p.1.1.2]
    · have hNeInProof := Fin.val_ne_of_ne hp
      simp only [differentialEqAevalAeval, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma castSuccIdentity_14 (A B : 𝓛.subringMvPolynomial) (c : Fin (𝓛.H + 1)) :
    (𝓛.toFunSuccAbove c (𝓛.differentialEqAevalAeval A B c.castSucc)).1 = (𝓛.toFunSuccAbove c A).1 := by
  funext g p; simp [toFunSuccAbove, differentialEqAevalAeval]

lemma succIdentity_27 (A B : 𝓛.subringMvPolynomial) (c : Fin (𝓛.H + 1)) :
    (𝓛.toFunSuccAbove c (𝓛.differentialEqAevalAeval A B c.succ)).1 = (𝓛.toFunSuccAbove c B).1 := by
  funext g p; simp [toFunSuccAbove, differentialEqAevalAeval]

lemma lastEqProd (A B : 𝓛.subringMvPolynomial) (G : Fin (𝓛.H + 1) → 𝓛.subalgebraMatrixSubmodule → 𝓛.subalgebraMatrixSubmodule → submoduleInProof_3) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.subringMvPolynomial, adjoinEqTop (sg 0 = A) * adjoinEqTop (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.toFunSuccAbove c (sg c.castSucc)).1 (𝓛.toFunSuccAbove c (sg c.succ)).1 *
        adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) =
      ∏ c, G c (𝓛.toFunSuccAbove c A).1 (𝓛.toFunSuccAbove c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.subringMvPolynomial, adjoinEqTop (sg 0 = A) * adjoinEqTop (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.toFunSuccAbove c (sg c.castSucc)).1 (𝓛.toFunSuccAbove c (sg c.succ)).1 *
        adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) =
      adjoinEqTop (sg = 𝓛.differentialEqAevalAeval A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.toFunSuccAbove c (sg c.castSucc)).1 (𝓛.toFunSuccAbove c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prodIdentity, mulIdentity_11, mul_comm (∏ c, _), ← mul_assoc, mulIdentity_11,
      propextExactsEq (𝓛.lastIff A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sumIdentity_4]
  simp only [castSuccIdentity_14, succIdentity_27]
end MatrixSubmoduleSrcData

end
end ArithmeticProofFramework.DyadicCycleBound

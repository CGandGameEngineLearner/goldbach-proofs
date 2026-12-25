module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.OwnBoth
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Deduction
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.SubmoduleMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.RoleTag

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

open LevelReduction

def LabSubmoduleCondition (P : FrameFrameNormData) (k σ₁ nR : ℕ) (minAnalyticAt sz : Bool → ℕ) {X submoduleInProof_38 : Type} [Fintype X] [Fintype submoduleInProof_38] (E : (submoduleInProof_38 → F) → submoduleInProof_3)
    (f : (X → F) → submoduleInProof_3) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → submoduleInProof_3), DepSubmoduleSubgroupEquivDepData P k f lab V ∧
    card R ≤ nR ∧ ∀ factorialBound, ∃ recInl : ((R ⊕ X) ⊕ Fin (minAnalyticAt factorialBound) × submoduleInProof_38 → F) → submoduleInProof_3, SubmoduleValCondition (sz factorialBound) recInl ∧ (∀ x, SignTypeExactsCondition (recInl x)) ∧
      ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → ∀ x,
        V κ x = ∑ w, recInl (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem linearIndependentGt_4 {P : FrameFrameNormData} {k σ₁ nR tNotMem G q₀ u l Λ : ℕ} {linearIndependentInProof : Bool → ℕ} {X submoduleInProof_23 Ls submoduleInProof_25 : Type} [Fintype X] [Fintype submoduleInProof_23]
    [Fintype Ls] [Fintype submoduleInProof_25] (e : X ≃ submoduleInProof_23 × zMod l) {E : (Ls ⊕ submoduleInProof_25 × zMod l → F) → submoduleInProof_3} {f : (X → F) → submoduleInProof_3}
    (h : LowOrbitRangeActionData P k σ₁ nR tNotMem G q₀ u linearIndependentInProof E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (linearIndependentInProof b * (u + card (Ls ⊕ submoduleInProof_25 × zMod l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    LabSubmoduleCondition P k σ₁ nR linearIndependentInProof (fun b => 2 * linearIndependentInProof b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (linearIndependentInProof b * card (Ls ⊕ submoduleInProof_25 × zMod l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, submoduleInProof_49, _, _, lab, V, argInProof_14, hR, hExpIdentity_3, H⟩ := h
  have hX : card X = card (submoduleInProof_23 × zMod l) := Fintype.card_congr e
  let ε : (X → F) ≃ (submoduleInProof_23 → submoduleInProof_6 l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, lab, fun κ x => V κ (ε x), ?_, hR, fun factorialBound => ?_⟩
  · simpa [ε] using argInProof_14.isomorphicImpl_2 ε
  have h1 := h1 factorialBound
  rw [mul_add (linearIndependentInProof factorialBound)] at h1
  have hAddLeL : card submoduleInProof_23 ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨algebraMapInProof, h0⟩ := valueEqZero_140 (A := submoduleInProof_23) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨padicIntDistinct, h0Impl⟩ := valueEqZero_140 (A := submoduleInProof_49) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨leCiSupBddAboveRangeLe, tg, hF, -, epInProof_3⟩ := H factorialBound (Fin (linearIndependentInProof factorialBound)) (Fin Λ) (Fin Λ) algebraMapInProof padicIntDistinct (linearIndependentInProof factorialBound * u) (q₀ + 3 * Λ) Λ h0 h0Impl
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := GetRightGetLeftTheory.cardBound_71 (submoduleInProof_23 := submoduleInProof_23) (matrixSubmodule_2 := Fin (linearIndependentInProof factorialBound)) (Ls := Ls) (submoduleInProof_25 := submoduleInProof_25) (l := l)
  have hDistEqHcover := GetRightGetLeftTheory.inlGt e h0 h0Impl hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at hDistEqHcover
  refine ⟨_, @submoduleInProof_27 .aevalEqZero_2 _ _ _ _ hDistEqHcover ?_, fun _ => SignTypeExactsCondition.adjoinEqTop _, fun κ hκ x => GetRightGetLeftTheory.sumIdentity_167 (epInProof_3 κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem submoduleFrame_7 [Val] {P : FrameFrameNormData} {k σ₁ nR T submoduleInProof_29 x : ℕ} {minAnalyticAt sz : Bool → ℕ} {X submoduleInProof_38 Q : Type} [Fintype X] [Fintype submoduleInProof_38]
    [Fintype Q] {E : (submoduleInProof_38 → F) → submoduleInProof_3} {f : (X → F) → submoduleInProof_3} (h : LabSubmoduleCondition P k σ₁ nR minAnalyticAt sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (submoduleInProof_29 * 2 ^ T))
    (h3 : (card Q + submoduleInProof_29 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    submoduleInProof_22 P.frameInProof P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + minAnalyticAt false * card submoduleInProof_38 + nR + (k + 1) * T) +
            submoduleInProof_29 * (sz true + minAnalyticAt true * card submoduleInProof_38 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + minAnalyticAt false * card submoduleInProof_38 + 3 * T) + submoduleInProof_29 * (nR + card X + minAnalyticAt true * card submoduleInProof_38 + 3 * T)⟩
      (submoduleInProof_98 (T := T) (J := Q) f) (both (submoduleInProof_93 (J := Q ⊕ Fin submoduleInProof_29) (submoduleSubmonoidEnd := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (submoduleInProof_98 (J := Q × Fin (minAnalyticAt false) ⊕ Fin submoduleInProof_29 × Fin (minAnalyticAt true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  submoduleFrame_8 hV hR H h0 hT h1 h2 h3 h4 h5

def signType_6 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (normedFieldEqNorm v : ℤ) - 2 ^ d)

theorem submoduleFrame_4 [V : Val] {frameInProof : Frame} {T i c h D₁ m d k W : ℕ} {J submoduleInProof_38 : Type} [Fintype J] [Fintype submoduleInProof_38] {E : (submoduleInProof_38 → F) → submoduleInProof_3}
    (hE : ∀ x, idealEqLog D₁ (E x) ≤ 2 ^ m ∧ CoeffSupportCondition 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ frameInProof.D)
    (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (signType_6 d)) (h3 : card submoduleInProof_38 + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : frameInProof.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + frameInProof.s ≤ h) :
    submoduleInProof_22 frameInProof i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (submoduleInProof_98 (T := T) (J := J) E)
      (submoduleInProof_148 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (submoduleSubmonoidEnd := Fin (k - 2)) (Kv := Fin 2)) :=
  SignTypeExtendApplyTheory.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end ArithmeticProofFramework.DyadicCycleBound

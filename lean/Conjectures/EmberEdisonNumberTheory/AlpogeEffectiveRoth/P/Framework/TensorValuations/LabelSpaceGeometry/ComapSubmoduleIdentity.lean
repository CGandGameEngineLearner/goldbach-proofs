module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmoduleIdentity2

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : TensorValuation P} {O : MemConstMaxMaxData} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem TensorValuation.distLeAdd.comapSubmoduleIdentity_97 (hF : F.distLeAdd O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.distLeAdd O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ x : LabelledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact SubIntegralTheory.IndepCondition.comapSubmoduleIdentity_20 ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem TensorValuation.comapSubmoduleIdentity_40 {P Z Ω : Type} [Fintype Ω] (F : TensorValuation P) (O : MemConstMaxMaxData) (hF : F.distLeAdd O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.distLeAdd O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ x : LabelledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (SpaceAnalyticAtCondition.comapSubmoduleIdentity_33 F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : SpaceAnalyticAtCondition.ComapComapSubmoduleInlToRightData w fun G => G.distLeAdd O :=
    ⟨fun f h => TensorValuation.distLeAdd.comapSubmodule h f, fun F σ h => TensorValuation.distLeAdd.comapSubmoduleIdentity_97 h hw hw1 σ⟩
  exact (fin.comapSubmoduleIdentity_7 F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end ArithmeticProofFramework

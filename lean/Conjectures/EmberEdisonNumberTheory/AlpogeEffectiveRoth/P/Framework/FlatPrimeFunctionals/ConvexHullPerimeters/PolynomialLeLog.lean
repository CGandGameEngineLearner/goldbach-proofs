module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ElimPos2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.IsLeftNode
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PostForallTrueLeft
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SetoidMembershipSubmodule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem polynomialLeLog (F : Flat) [Nonempty V] {D : NodePosSigmaData B} {ε γ₀ G Φ : ℝ} (hD : D.ValuationCondition ε γ₀) (T : FamImpl B Z W V X)
    (T₀ : FamImpl B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → EuclideanPlane) (hG : Flat.Vleft (D.elimPos_2 y) ≤ G) (t : SignTypeValCondition D Z W)
    (hact : t.recInProof T ≠ 0)
    (hΦ : NodePolynomialCondition F.toTensorValuation (T.kroneckerMapEqTrace T₀) y D.node D.pos Φ fun b => sinInProof (D.valuationIdentity_11 b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.evalNeTop i) :
    F.val (labelledTensor (T₀.inrNode D.node) (Sum.elim y D.pos)) + F.val (labelledTensor (t.recInProof T) (D.elimPos_2 y)) ≤
      Φ + ∑ b, t.sumSmallGt b + (∑ b, sinInProof (D.valuationIdentity_11 b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), IsLeftNodeTheory.submoduleInProof_149 t T T₀ s H ≠ 0 →
      F.val (labelledTensor (IsLeftNodeTheory.submoduleInProof_149 t T T₀ s H) (D.elimPos_2 y)) ≤
        Φ + (∑ b, sinInProof (D.valuationIdentity_11 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.sumSmallGt b +
          ∑ i ∈ H, (sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using IsLeftNodeTheory.emptyLeLog t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.hMap_27 i)⟩
      have := IsLeftNodeTheory.polynomialLePos t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, hend⟩ := IsLeftNodeTheory.submoduleNePolynomial t T T₀ hD F y h0 hact
  have hallImpl := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at hallImpl
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end ArithmeticProofFramework.FlatRealization

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Length

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure SignTypeValCondition (D : NodePosSigmaData B) (Z W : Type) : Type 1 where
  FrameCondition : Type
  TrdegOverCondition : Type
  Dc : D.J → Type
  [frameCondition_8 : Fintype FrameCondition]
  [frameCondition_6 : DecidableEq FrameCondition]
  [frameCondition_7 : Nonempty FrameCondition]
  [reducibleInProof_4 : Fintype TrdegOverCondition]
  [reducibleInProof : DecidableEq TrdegOverCondition]
  [reducibleInProof_5 : Nonempty TrdegOverCondition]
  [reducibleInProof_3 : ∀ j, Fintype (Dc j)]
  [reducibleInProof_2 : ∀ j, Nonempty (Dc j)]
  u : B → FrameCondition → Z → W
  θ : B → FrameCondition → Z → ℚ
  η : ∀ j, FrameCondition → Dc j → TrdegOverCondition → ℚ

attribute [instance] SignTypeValCondition.frameCondition_8 SignTypeValCondition.frameCondition_6 SignTypeValCondition.frameCondition_7 SignTypeValCondition.reducibleInProof_4 SignTypeValCondition.reducibleInProof SignTypeValCondition.reducibleInProof_5 SignTypeValCondition.reducibleInProof_3
  SignTypeValCondition.reducibleInProof_2

namespace SignTypeValCondition
variable {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W)

def sumSmallGt (b : B) : ℝ := Real.log (Fintype.card t.FrameCondition) * sinInProof (D.valuationIdentity_11 b) +
  Real.log (Fintype.card t.TrdegOverCondition) * ∑ j with D.nodeDist j = b, D.lengthInProof j

@[reducible] def setoidMembership_3 : D.A ⊕ D.J ⊕ D.J → Type := setoidMembership (fun _ => t.FrameCondition) (setoidMembership t.Dc fun _ => t.TrdegOverCondition)

def recInProof (T : FamImpl B Z W V X) (x : ∀ p, setoidMembership X t.setoidMembership_3 p) : ℚ :=
  ∑ l : B → t.FrameCondition, if ∀ a, D.optionInProof a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.nodeDist j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.fderivEqMul (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def evalNeTop (i : D.C) : ℝ := Real.log (Fintype.card t.FrameCondition) * D.filterAffineMap i +
  ∑ j with D.hMap_45 j = i, D.lengthInProof j * (Real.log (Fintype.card t.TrdegOverCondition) - Real.log (Fintype.card (t.Dc j)))

end SignTypeValCondition

def NodePosSigmaData.elimPos_2 (D : NodePosSigmaData B) (y : V → EuclideanPlane) : V ⊕ D.A ⊕ D.J ⊕ D.J → EuclideanPlane :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.submatrixEqMul j)) D.normEqCastGt))

end ArithmeticProofFramework.FlatRealization

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PosProdPUnit
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace FamImpl

theorem mulEqFinProdFinEquiv [Fintype B] [DecidableEq B] [Fintype Z] (T : FamImpl B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.finrankEqSubmodule (m * ν)).fderivEqMul u' θ' x =
        ∏ s, (T.finrankEqSubmodule ν).fderivEqMul (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  TensorFamilyValuation.mulEqFinProdFinEquiv T m ν u θ hθ

end FamImpl

def reduceOrder (node : A → B) (pos : A → EuclideanPlane) (b : B) : Set EuclideanPlane := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace FamNodeData
variable (ψ : FamNodeData P B G)

theorem valueNonneg_3 (T : FamImpl B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  TensorFamilyValuation.valueNonneg_3 ψ T y
theorem pow (T : FamImpl B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.finrankEqSubmodule n) y = n * ψ.val T y :=
  TensorFamilyValuation.pow ψ T y n
theorem famBound (T : FamImpl B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (FamImpl.famInProof_6 B (T.fderivEqMul u θ)) y ≤ ψ.val T y :=
  TensorFamilyValuation.famBound ψ T y u θ
theorem logIdentity_14 (hG : 0 < G) : ∃ F : TensorValuation P, ψ.StrictDerivationCondition F id id :=
  TensorFamilyValuation.logIdentity_14 ψ hG
set_option linter.unusedVariables false in
theorem nodeIdentity (hG : 0 < G) {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (ArithmeticActionDenCondition : B → Finset M) (hM : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    ψ.val (T.famSetoidMembership node ArithmeticActionDenCondition) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (ArithmeticActionDenCondition b).card :=
  TensorFamilyValuation.nodeIdentity ψ h0 y node pos ArithmeticActionDenCondition hM
theorem posBound_4 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  TensorFamilyValuation.posBound_4 ψ b pos f
theorem posBound_3 {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  TensorFamilyValuation.posBound_3 ψ hF b pos
theorem elimLePos (hG : 0 < G) {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  TensorFamilyValuation.elimLePos ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem posBound_2 (hG : 0 < G) {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  TensorFamilyValuation.posBound_2 ψ hF b pos pos'

theorem existsLimSig {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → FamNodeData P B G) : ∃ ψ : FamNodeData P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : FamImpl B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  TensorFamilyValuation.existsLimSig hG 𝒰 Ψ
end FamNodeData

section ext
variable {Q P₀ : Type} (F : TensorValuation Q) (ι : P₀ → Q) (hG0Impl : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include hG0Impl hG

theorem nodeBound [Nonempty V] {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, NodePolynomialCondition F (T.finrankEqSubmodule n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : FamNodeData P₀ B G, ψ.StrictDerivationCondition F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  TensorFamilyValuation.nodeBound (F := F.comapSubmodule ι) hG0Impl hG h0 y node pos s r fun n M _ ArithmeticActionDenCondition u θ hNeInProof =>
    (congrArg (fun y => F.val (labelledTensor _ y)) (Sum.comp_elim ..)).trans_le (h n M ArithmeticActionDenCondition u θ hNeInProof)

theorem inlLeS {J : Type} [Fintype J] (p₀ : P₀) {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → InrCondition y φ → isLeftInProof_2 y φ ((T.finrankEqSubmodule n).fderivEqMul u θ) ≠ 0 →
      F.val (labelledTensor (isLeftInProof_2 y φ ((T.finrankEqSubmodule n).fderivEqMul u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤ n * s) :
    ∃ ψ : FamNodeData (P₀ ⊕ J) B G, ψ.StrictDerivationCondition F ι Sum.inl ∧ ψ.val T y ≤ s :=
  TensorFamilyValuation.inlLeS (F := F.comapSubmodule ι) hG0Impl hG p₀ h0 y s h
end ext

end ArithmeticProofFramework.FlatRealization

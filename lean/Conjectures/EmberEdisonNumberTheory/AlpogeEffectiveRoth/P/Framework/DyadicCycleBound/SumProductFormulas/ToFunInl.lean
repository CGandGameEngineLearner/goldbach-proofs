module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.NormFlags
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Index

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma valGt_2 {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : CompCondition f) (hg : ∀ i, CompCondition (g · i)) :
    CompCondition fun x => f (g x) :=
  let ⟨i, φ, e⟩ := hf
  let ⟨j, ψ, e'⟩ := hg i
  ⟨j, φ ∘ ψ, fun x => (e _).trans (congrArg φ (e' x))⟩

lemma StarCastGtCondition.liftVal [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (zMod T → ι → F) → submoduleInProof_3} (H : @StarCastGtCondition Val.aevalEqZero_2 _ _ _ s α Φ) :
    StarCastGtCondition s α Φ := StarCastGtCondition.lift' (V := Val.aevalEqZero_2) (fun t => Empty.elim t) H

lemma cardIdentity_84 (T : ℕ) (A : Type) [Fintype A] : card (zMod T → A → F) = 2 ^ (card A * 2 ^ T) := by
  simp [pow_mul]

lemma sumLeCard_8 {D T m : ℕ} {A : Type} [Fintype A] {f : (zMod T → A → F) → submoduleInProof_3}
    (hf : ∀ u, idealEqLog D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, idealEqLog D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  rw [add_comm, add_mul]
  exact sumLePow_2 (cardIdentity_84 T A).le hf

def toFunInl_2 (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma submoduleIdentity_58 {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (adjoinEqTop (a = b) : submoduleInProof_3) = adjoinEqTop ((toFunInl_2 X S S' a).1 = (toFunInl_2 X S S' b).1) *
      adjoinEqTop ((toFunInl_2 X S S' a).2 = (toFunInl_2 X S S' b).2) := by
  rw [mulIdentity_11, ← Prod.ext_iff, (toFunInl_2 X S S').apply_eq_iff_eq]

lemma cardInProof_62 [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    ArgCondition (card S) 0 fun x : zMod T → κ → F => adjoinEqTop ((fun g s => x g (l s)) = fun g s => x g (r s)) :=
  (StarCastGtCondition.detLog (submoduleGt fun s : S => submoduleGt_2 (.existsArithmeticAbelianHeights (l s)) (.existsArithmeticAbelianHeights (r s)) (.existsArithmeticAbelianHeights (r s)) fun a b _ => a = b)).mono
    (by simp) le_rfl fun _ x => by simp only [prodIdentity, funext_iff]

namespace SubmoduleSpanCondition_3
variable {frameInProof : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → submoduleInProof_3}

lemma mvPolynomialIdentity_6 (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (T' : Type) [Fintype T'] :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * adjoinEqTop (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * adjoinEqTop (a.2 = b.2) :=
  ((comapAlgebraMap (m := 0) (A := Unit) H (fun _ (a b : T') _ => adjoinEqTop (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl) fun _ _ _ => by simpa using oneBound_3 _).frameGt (.prodComm T T')).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma iccBound (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (r : Z' → Z) {M : Z' → submoduleInProof_3} (hM : ∀ z, SignTypeExactsCondition (M z)) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z :=
  ((comapAlgebraMap (m := 0) (A := Unit) H (fun z (_ _ : Unit) _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).epImpl) fun z _ _ => by simpa using (hM z).filterLeB).frameGt (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end SubmoduleSpanCondition_3

end
end ArithmeticProofFramework.DyadicCycleBound

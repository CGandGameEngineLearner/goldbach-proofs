module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.AccTerm
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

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

abbrev addSubgroupInProof (x w : ℕ) := Fin x × Fin w
def condInProof_2 (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def submoduleInProof_252 {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) → submoduleInProof_3)
    (G : Bool → (Fin 4 × addSubgroupInProof x w → F) → submoduleInProof_3) (X : Fin 4 × addSubgroupInProof x w → F) (s : addMonoidAlgebra) : submoduleInProof_3 :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → addSubgroupInProof (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condInProof_2 v p.1) p.2))) fun b => G b X

def arithmeticAbelianHeights_3 [Val] (D i : ℕ) (p : AddMonoidAlgebraData) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) → submoduleInProof_3)
    (G : Bool → (Fin 4 × addSubgroupInProof x w → F) → submoduleInProof_3), (∀ c v, submoduleInProof_14 s (A c v)) ∧ (∀ b, submoduleInProof_14 s (G b)) ∧
    (∀ c v y, CoeffSupportCondition i (i + 1) (A c v y) ∧ idealEqLog D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, idealEqLog D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, ConstVarSaturationData D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (submoduleInProof_252 A G X)

def valInProof_7 (K x C C' β w : ℕ) : AddMonoidAlgebraData := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * logLeNatAbs w⟩

def ValCondition_2 (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.SrcCompatAevalIffTgtData i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → arithmeticAbelianHeights_3 D i (valInProof_7 K x C C' β w) x' w (K * w * logLeNatAbs w)

end
end ArithmeticProofFramework.DyadicCycleBound

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
variable {𝓛 : MatrixSubmoduleSrcData}

abbrev matrixInProof_398 (𝓛 : MatrixSubmoduleSrcData) := zMod 𝓛.T → zMod (𝓛.l + 1) × Fin 𝓛.matrixInProof_10 → F

def valuationSubringInProof_27 (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) : zMod 𝓛.T → 𝓛.valuationSubringInProof → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else ofRealMulVec) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def uniformMordellCountSharpEqRoot (δ : matrixInProof_398 𝓛) (a : zMod 𝓛.T × Fin 𝓛.matrixInProof_10) : submoduleInProof_6 (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma submoduleIdentity_57 (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) : (fun a => 𝓛.submoduleInProof_127 (valuationSubringInProof_27 δ xl ofRealMulVec) (a.1, .inr a.2)) = uniformMordellCountSharpEqRoot δ := rfl

lemma valuationSubringIdentity_9 (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) (s : F) : 𝓛.mulMemOfReal s (valuationSubringInProof_27 δ xl ofRealMulVec) = if s = 0 then xl else ofRealMulVec := by
  funext g p
  simp [MatrixSubmoduleSrcData.mulMemOfReal, MatrixSubmoduleSrcData.submoduleInProof_127, valuationSubringInProof_27]

def ValuationFilterCondition_2 (x : zMod 𝓛.T → 𝓛.valuationSubringInProof → F) : Prop :=
  ∀ g (p : zMod (𝓛.l + 1) × 𝓛.matrixSubmodule), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma valuationSubringIff_6 (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) : ValuationFilterCondition_2 (valuationSubringInProof_27 δ xl ofRealMulVec) ↔ xl = ofRealMulVec := by
  have ht : ∀ j : zMod (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : zMod (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [valuationSubringInProof_27, ht] using this
  · rintro rfl g p
    simp [valuationSubringInProof_27, ht]

lemma valCard : @subalgebraInProof_7 Val.aevalEqZero_2 _ _ (card 𝓛.valuationSubringInProof) fun x : zMod 𝓛.T → 𝓛.valuationSubringInProof → F => adjoinEqTop (ValuationFilterCondition_2 x) := by
  let _ := Val.aevalEqZero_2
  refine submoduleArg (prodGt_3 (submoduleGt fun p : zMod (𝓛.l + 1) × 𝓛.matrixSubmodule =>
    submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (0, (p.1, .inl p.2))) (CompCondition.existsArithmeticAbelianHeights (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (CompCondition.existsArithmeticAbelianHeights (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prodIdentity, add_zero, ValuationFilterCondition_2]

lemma valGtPow {T s h₀ : ℕ} {ι : Type} {Θ : (zMod T → ι → F) → submoduleInProof_3} (H : @subalgebraInProof_7 Val.aevalEqZero_2 _ _ s Θ) :
    @subalgebraInProof_7 Val.aevalEqZero_2 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.aevalEqZero_2
  refine submoduleArg (elimGt_2 (B := Fin h₀) (argRelGt (f := fun x i => x (.inl i)) H fun _ => CompCondition.existsArithmeticAbelianHeights _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma integralBound_3 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → ℤ}
    (H : @StarCastGtCondition Val.aevalEqZero_2 _ _ _ s α fun i x => (Ψ i x : submoduleInProof_3)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrixInProof_10)
    (hy : 10 * (h₀ + card 𝓛.valuationSubringInProof + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, @subalgebraInProof_7 Val.aevalEqZero_2 _ _ y U ∧ ∀ i, ∃ δ : matrixInProof_398 𝓛, ∀ xl ofRealMulVec, U (valuationSubringInProof_27 δ xl ofRealMulVec) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * adjoinEqTop (xl = ofRealMulVec) + Ψ i (valuationSubringInProof_27 δ xl ofRealMulVec) : ℤ) : submoduleInProof_3) := by
  let _ := Val.aevalEqZero_2
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := zMod (𝓛.l + 1) × Fin 𝓛.matrixInProof_10)
    (by simpa using hD.trans hα)
  have hCellsIdentity := argRelGt (f := fun x : 𝓛.valuationSubringInProof → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact CompCondition.existsArithmeticAbelianHeights _)
  refine ⟨_, submoduleArg (addGt_13 (valGtPow (h₀ := h₀) valCard) hCellsIdentity) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl ofRealMulVec => ?_⟩⟩
  have e : ∀ g a, valuationSubringInProof_27 (fun g => Function.extend em (d i g) 0) xl ofRealMulVec g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, valuationSubringIff_6]
  by_cases q : xl = ofRealMulVec <;> simp [q]

end
end ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.SrcIsLeft
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.DifferentialEqAevalAeval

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

lemma sumIdentity_362 {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → submoduleInProof_3) :
    ∑ b, adjoinEqTop (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [valueEqZero_9 fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, oneIdentity_2 rfl, one_mul]

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛} {w : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) → submoduleInProof_6 (𝓛.l + 1)}

lemma submoduleEqInr (s : F) (γ : 𝓛.subalgebraInProof_8) (sg : 𝓛.subringMvPolynomial) :
    p.submoduleInProof_164 s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = adjoinEqTop (sg = p.matrixEqAeval_2 w s) *
      adjoinEqTop (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.matrixSubmodule_8 w (Fin.cons s j) (g, .inr r)) := by
  rw [submoduleInProof_164, mulIdentity_11]
  refine propextExactsEq ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : zMod 𝓛.T → 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1) → F) (t : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition) : submoduleInProof_6 (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma tagsIdentity (κ : zMod 𝓛.T → Fin 𝓛.k₀ → F) (β : zMod 𝓛.T → 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1) → F) :
    p.submoduleInProof_168 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (adjoinEqTop (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.matrixSubmodule_8 w (Fin.cons 0 j) (g, .inr r)) *
        adjoinEqTop (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.matrixSubmodule_8 w (Fin.cons 1 j) (g, .inr r))) =
    adjoinEqTop (β = p.limUnderAtTop w (tags β)) * adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [submoduleInProof_168, mulIdentity_11, mulIdentity_11, mulIdentity_11]
  refine propextExactsEq ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma submoduleEqProd_2 (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3) {y : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → submoduleInProof_6 (𝓛.l + 1)}
    {γ : 𝓛.subalgebraInProof_8} (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k) :
    ∏ c, 𝓛.oneLeValuation (submoduleInProof_98 E) (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1)) =
      ∏ j, E (p.subInProof w y j) := by
  simp only [submoduleSrcGt hp hψ hγ, submoduleInProof_98, Fintype.prod_prod_type]
  exact prod_comm

lemma submoduleGtElim_3 (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3) (κ : zMod 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : zMod 𝓛.T → 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.subringMvPolynomial,
      p.submoduleInProof_168 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.submoduleInProof_164 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.submoduleInProof_164 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.oneLeValuation (submoduleInProof_98 E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g),
            (𝓛.toFunSuccAbove c (sg c.castSucc)).1, (𝓛.toFunSuccAbove c (sg c.succ)).1)) *
          adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sumIdentity_362 (p.limUnderAtTop w) tags (fun _ => rfl) fun y =>
    adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.subInProof w y j))
  have hLogBound_36 := 𝓛.lastEqProd (p.matrixEqAeval_2 w 0) (p.matrixEqAeval_2 w 1) fun c a b =>
    𝓛.oneLeValuation (submoduleInProof_98 E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g), a, b))
  have hdescInProof_4 : adjoinEqTop (β = p.limUnderAtTop w (tags β)) * ∏ j, E (p.subInProof w (tags β) j) = adjoinEqTop (β = p.limUnderAtTop w (tags β)) *
      ∏ c, 𝓛.oneLeValuation (submoduleInProof_98 E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g),
        (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1)) := by
    by_cases h : β = p.limUnderAtTop w (tags β)
    · rw [submoduleEqProd_2 hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [valueEqZero_9 h, zero_mul, zero_mul]
  rw [mul_left_comm, hdescInProof_4, ← mul_assoc, mul_comm (adjoinEqTop _) (adjoinEqTop _), ← tagsIdentity κ β, ← hLogBound_36, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [submoduleEqInr, Sum.elim_inr]
  ring
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound

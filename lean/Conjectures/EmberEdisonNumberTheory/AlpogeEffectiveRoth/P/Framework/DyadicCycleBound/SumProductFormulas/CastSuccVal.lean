module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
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

lemma StarCastGtCondition.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (zMod T → ι ⊕ κ → F) → submoduleInProof_3}
    {Ψ : I → (zMod T → ι → F) → submoduleInProof_3} (h : StarCastGtCondition s α Φ) (G : I → (zMod T → ι → F) → zMod T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = adjoinEqTop (b = G i x) * Ψ i x) : StarCastGtCondition (card κ + s) α Ψ :=
  h.mprInProof.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sumIdentity_4 (G i x) fun _ => Ψ i x

namespace AtTopCondition
variable (𝓛 : MatrixSubmoduleSrcData)

abbrev EvalBallCondition := (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) × zMod (𝓛.l + 1)
abbrev matrixSubmoduleZMod := Fin 𝓛.k₀ ⊕ 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1)
abbrev matrixSubmoduleZMod_3 := Fin (𝓛.H + 1 + 1) × 𝓛.matrixSubmodule × zMod 𝓛.l
abbrev Ci := Fin (𝓛.H + 1) × 𝓛.Cc ⊕ 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ Fin 𝓛.SubmoduleMatrixCondition
abbrev subringInProof_9 := (EvalBallCondition 𝓛 ⊕ matrixSubmoduleZMod 𝓛 ⊕ matrixSubmoduleZMod_3 𝓛) ⊕ Ci 𝓛

variable {𝓛}

def submoduleCard_2 (p : ShapeKindData 𝓛) (g : zMod 𝓛.T) : Ci 𝓛 → F :=
  Sum.elim (fun k => p.valuationBound_20 k.1 g k.2) (Sum.elim (fun k => p.centerInvariant (g, k.1) k.2)
    fun r => adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none))
def inlCons (s : F) (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) : 𝓛.subringMvPolynomial := fun g k => w g (.inl k.1, Fin.cons s k.2)
def submoduleInProof_297 (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) (a : zMod 𝓛.T × Fin 𝓛.matrixInProof_10) : submoduleInProof_6 (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def intermediateFieldIdentity (u : zMod 𝓛.T → matrixSubmoduleZMod_3 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.subringMvPolynomial := fun g k => u g (e, k)
def argInl (p : ShapeKindData 𝓛) (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) (γ : 𝓛.subalgebraInProof_8) (u : zMod 𝓛.T → matrixSubmoduleZMod_3 𝓛 → F) (g : zMod 𝓛.T) : subringInProof_9 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (submoduleCard_2 p g)

lemma centerInvariantEqInl (p : ShapeKindData 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : zMod 𝓛.T × 𝓛.matrixSubmodule) :
    normedFieldEqNorm (p.centerInvariant o) = (p.matrixSubmoduleSubmodule (o.1, .inl o.2)).elim 0 Fin.val ∧ normedFieldEqNorm (p.centerInvariant o) < 𝓛.H + 1 := by
  have h : (p.matrixSubmoduleSubmodule (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.matrixSubmoduleSubmodule (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : normedFieldEqNorm (p.centerInvariant o) = _ := kIdentity (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma matrixSubmoduleLePow {p : ShapeKindData 𝓛} (hp : p.SubringLamCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : zMod 𝓛.T × 𝓛.matrixSubmodule | normedFieldEqNorm (p.centerInvariant o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (centerInvariantEqInl p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def matrixSubmoduleSubring (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ (𝓛.matrixSubmodule ⊕ 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × zMod 𝓛.l → subringInProof_9 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma argInlEqSubmodule [V : Val] {c : ℕ} (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (zMod 𝓛.T → subringInProof_9 𝓛 → F) → submoduleInProof_3, subalgebraInProof_7 (c * card 𝓛.matrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : ShapeKindData 𝓛, p.SubringLamCondition → ∀ w γ u, Θ (argInl p w γ u) = p.submoduleInProof_164 s γ (inlCons s w) (intermediateFieldIdentity u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (zMod 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (matrixSubmoduleSubring s e i), ?_, fun p hp w γ u => ?_⟩
  · refine matrixInProof_12.mono (matrixInProof_12.comp (f := fun x i => x (matrixSubmoduleSubring s e i)) (subalgebraInProof_7.lift h1) fun _ => .existsArithmeticAbelianHeights _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : zMod 𝓛.T × 𝓛.matrixSubmodule,
        (fun t => argInl p w γ u o.1 (matrixSubmoduleSubring s e (.inl (o.2, t)))) = p.centerInvariant o := fun _ => rfl
    refine (h2 (fun g i => argInl p w γ u g (matrixSubmoduleSubring s e i)) (by simpa only [hk] using matrixSubmoduleLePow hp hb)
      fun o => by simpa only [hk] using (centerInvariantEqInl p hb o).2).trans (propextExactsEq ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma submoduleIdentity_80 [V : Val] : ∃ Θ : (zMod 𝓛.T → subringInProof_9 𝓛 → F) → submoduleInProof_3, subalgebraInProof_7 (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10)) Θ ∧
    ∀ (p : ShapeKindData 𝓛) w γ u, Θ (argInl p w γ u) = p.submoduleInProof_168 γ (submoduleInProof_297 w) := by
  have limUnderAtTop : ∀ k : 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1), CompCondition fun x : subringInProof_9 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .existsArithmeticAbelianHeights _
  have h := submoduleGt fun j : zMod (𝓛.l + 1) => submoduleGt_3
    (submoduleGt fun r : Fin 𝓛.SubmoduleMatrixCondition => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inr (.inr (.inr r)))) (limUnderAtTop (.inr (.inl r), j))
      (limUnderAtTop (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (submoduleGt fun a : Fin 𝓛.matrixInProof_10 => submoduleGt_2 (limUnderAtTop (.inr (.inr a), j)) (CompCondition.existsArithmeticAbelianHeights (.inl (.inl (.inr a, j))))
      (limUnderAtTop (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, matrixInProof_12.mono (matrixInProof_12.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prodIdentity]
  refine propextExactsEq (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [argInl, submoduleCard_2, pIff]

def submonoidEndSubring (c : Fin (𝓛.H + 1)) : 𝓛.submonoidEnd_2 ⊕ Bool × 𝓛.subalgebraValuationSubring → subringInProof_9 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma argInlEqCastSucc (p : ShapeKindData 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => argInl p w γ u g (submonoidEndSubring c i)) =
    algebraicIndependentAlgebraic (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.castSucc)).1, (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.succ)).1))
      (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.castSucc)).2 (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end AtTopCondition

end
end ArithmeticProofFramework.DyadicCycleBound

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ElimCenterInvariant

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

def MatrixSubmoduleSrcData.matrixNeNatAbs (𝓛 : MatrixSubmoduleSrcData) (w : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) → submoduleInProof_6 (𝓛.l + 1))
    (y : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → submoduleInProof_6 (𝓛.l + 1)) (n : 𝓛.matrixInProof_2) : submoduleInProof_6 (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

lemma condIdentity_8 (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} (p : ShapeKindData 𝓛) (w : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) → submoduleInProof_6 (𝓛.l + 1))
  (y : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → submoduleInProof_6 (𝓛.l + 1))

def matrixSubmodule_8 (j : zMod (𝓛.l + 1)) : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) → F :=
  existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) fun o => w (o.1, .inl o.2) j
def matrixEqAeval_2 (s : F) : 𝓛.subringMvPolynomial := fun g k => p.matrixSubmodule_8 w (Fin.cons s k.2) (g, .inl k.1)
def limUnderAtTop (g : zMod 𝓛.T) (k : 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.matrixSubmodule_8 w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def subInProof (j : 𝓛.matrixSubmodule_2) : 𝓛.submoduleInProof_38 → F := Sum.elim (p.leCiSupBddAboveRangeLe j) fun s => (p.src j s.1).elim 0 (𝓛.matrixNeNatAbs w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.subalgebraInProof_8}

lemma matrixSubmoduleEqInl (hψ : p.InjCenterInvariantInjectiveIsLeft) (j : zMod (𝓛.l + 1)) (o : zMod 𝓛.T × 𝓛.matrixSubmodule) :
    p.matrixSubmodule_8 w j (𝓛.ψ p.centerInvariant o) = w (o.1, .inl o.2) j := trueAndEqIffGt hψ.inj _ o

lemma elimExtendIdentity (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (sl : (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F) {g : zMod 𝓛.T} {i : 𝓛.ValuationSubringValuationCondition} {n : 𝓛.matrixInProof_2}
    (hi : p.submoduleInProof_110 c g i = some n) (li : ¬ i.isLeft) :
    𝓛.elimExtend (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1) g) sl i = 𝓛.matrixNeNatAbs w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (inrIffCenterInvariant_2 hψ).1 hi
    have h := condIdentity_8 (j 0) fun s => p.matrixSubmodule_8 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ matrixSubmoduleEqInl hψ j o))
    simp only [MatrixSubmoduleSrcData.elimExtend, comapIffValuation, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (inrIffCenterInvariant hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [limUnderAtTop, Sum.elim_inl, ← ho]
    exact matrixSubmoduleEqInl hψ j o
  · obtain ⟨-, rfl⟩ := inrIff_5.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma submoduleElim_4 (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (sl : zMod 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F) {x : zMod 𝓛.T → 𝓛.submonoidEnd_2 → F}
    (hx : x = p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1)) :
    submoduleInProof_93 (fun g (k : 𝓛.ValuationSubringValuationCondition × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ zMod (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.elimExtend (x g) (sl g) k.1)) =
    adjoinEqTop (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.matrixNeNatAbs w y n) := by
  subst hx
  rw [submoduleInProof_93, @inlIdentity_3 Val.aevalEqZero_2]
  refine propextExactsEq ((iffStatementEqProofTypeNeNoneIff (fun i : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition => p.submoduleInProof_110 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.encodeBound_2
    𝓛.injectiveInProof_28 (𝓛.matrixNeNatAbs w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => iEqK hp hψ i k) (fun i n => isLeftIdentity_2 hp hψ i)
    fun i n hi li => elimExtendIdentity hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.submoduleInProof_110 c i.1 i.2 = none <;> simp [comapIffValuation, valuationBound_20, h]
  · simp [comapIffValuation, valuationBound_20, hi]
  · funext k; simp [comapIffValuation, valuationBound_20, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma submoduleSrcGt (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (Φ : (zMod 𝓛.T → 𝓛.TwoNegCondition × 𝓛.submoduleInProof_38 → F) → submoduleInProof_3) :
    𝓛.oneLeValuation Φ (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1)) =
      Φ fun g k => p.subInProof w y (g, c, k.1) k.2 := by
  let submoduleInProof_689 : zMod 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.matrixNeNatAbs w y) k.2
  have hslImpl : ∀ sl : zMod 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F,
      ((∀ g s j, p.valuationBound_20 c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.matrixNeNatAbs w y n) ↔ sl = submoduleInProof_689 := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [submoduleInProof_689, hs]
      · exact h0 g s j (by simp [valuationBound_20, inlEqSrc, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [submoduleInProof_689, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [submoduleInProof_689, hs]; rfl
      · simp [valuationBound_20, inlEqSrc, hs] at h
  unfold MatrixSubmoduleSrcData.oneLeValuation
  refine (sum_congr rfl fun sl _ => ?_).trans (sumIdentity_4 submoduleInProof_689 fun sl => Φ fun g k =>
    k.2.elim (p.leCiSupBddAboveRangeLe (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [submoduleElim_4 hp hψ hγ sl rfl, ← mul_assoc, mulIdentity_11, ← propextExactsEq (hslImpl sl)]
  rfl
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound

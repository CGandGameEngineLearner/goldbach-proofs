module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.LowOrbitRangeActionData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.InrGt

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

structure MatrixSubmoduleSrcData where
  (T' l T H π b ratFuncSubmodule SubmoduleMatrixCondition matrixInProof_10 k₀ : ℕ)
  ε : zMod T' × zMod (l + 1) ≃+ zMod T
  (TwoNegCondition Ls submoduleInProof_25 : Type)
  [i1Impl : Fintype TwoNegCondition] [i2Impl : Fintype Ls] [i3Impl : Fintype submoduleInProof_25]
  ψ : (zMod T × Fin (H + 1) × Fin π → Fin b → F) → zMod T × Fin (H + 1) × Fin π →
    zMod T × (Fin (H + 1) × Fin π ⊕ Fin ratFuncSubmodule)
  cn : Fin (H + 1) × Fin π ⊕ Fin SubmoduleMatrixCondition × Bool ⊕ Fin matrixInProof_10 ↪ zMod T
attribute [instance] MatrixSubmoduleSrcData.i1Impl MatrixSubmoduleSrcData.i2Impl MatrixSubmoduleSrcData.i3Impl

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)
abbrev matrixSubmodule := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev matrixInProof_2 := zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10)
abbrev matrixSubmodule_2 := zMod 𝓛.T × Fin (𝓛.H + 1) × 𝓛.TwoNegCondition
abbrev submoduleSubmonoidEnd := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev matrixSubmodule_4 := Fin 𝓛.ratFuncSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition ⊕ Fin 𝓛.matrixInProof_10
abbrev ValuationSubringValuationCondition := 𝓛.TwoNegCondition × 𝓛.submoduleInProof_25 ⊕ Fin 𝓛.π ⊕ Fin 𝓛.ratFuncSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10
abbrev Cc := 𝓛.TwoNegCondition × 𝓛.Ls ⊕ 𝓛.ValuationSubringValuationCondition × (Bool ⊕ 𝓛.submoduleSubmonoidEnd)
abbrev submonoidEnd_2 := 𝓛.Cc ⊕ 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × zMod 𝓛.l
abbrev subalgebraValuationSubring := Fin 𝓛.H × Fin 𝓛.π × zMod 𝓛.l
abbrev subringMvPolynomial := zMod 𝓛.T → 𝓛.matrixSubmodule × zMod 𝓛.l → F
abbrev subalgebraMatrixSubmodule := zMod 𝓛.T → Fin 𝓛.π × zMod 𝓛.l → F
abbrev subalgebraInProof_8 := zMod 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1) → F
abbrev valuationSubringInProof := zMod (𝓛.l + 1) × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10)
abbrev submoduleInProof_38 := 𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × zMod (𝓛.l + 1)

def toFunSuccAbove (c : Fin (𝓛.H + 1)) : 𝓛.subringMvPolynomial ≃ 𝓛.subalgebraMatrixSubmodule × (zMod 𝓛.T → 𝓛.subalgebraValuationSubring → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def encodeBound_2 (n : 𝓛.matrixInProof_2) : 𝓛.submoduleSubmonoidEnd → F := Sum.elim n.1 (𝓛.cn n.2)
def submoduleInProof_127 (x : zMod 𝓛.T → 𝓛.valuationSubringInProof → F) (o : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10)) : submoduleInProof_6 (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def mulMemOfReal (s : F) (x : zMod 𝓛.T → 𝓛.valuationSubringInProof → F) : 𝓛.subringMvPolynomial := fun g p => 𝓛.submoduleInProof_127 x (g, .inl p.1) (Fin.cons s p.2)
def InjectiveInlCondition : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | normedFieldEqNorm (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, normedFieldEqNorm (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → normedFieldEqNorm (k o) = p.1
def MatrixSubmoduleSubmoduleCondition_2 (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (zMod 𝓛.T → 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ (𝓛.matrixSubmodule ⊕ 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × Kv → F) → submoduleInProof_3,
    @subalgebraInProof_7 Val.aevalEqZero_2 _ _ (c * card 𝓛.matrixSubmodule * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : zMod 𝓛.T × 𝓛.matrixSubmodule | normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : zMod 𝓛.T × 𝓛.matrixSubmodule, normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = adjoinEqTop (∀ g p v, x g (.inr (.inr p, v)) = existsMatrixFull (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def elimExtend (x : 𝓛.submonoidEnd_2 → F) (sl : (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F) (i : 𝓛.ValuationSubringValuationCondition) (j : zMod (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def oneLeValuation (Φ : (zMod 𝓛.T → 𝓛.TwoNegCondition × 𝓛.submoduleInProof_38 → F) → submoduleInProof_3) (x : zMod 𝓛.T → 𝓛.submonoidEnd_2 → F) : submoduleInProof_3 :=
  ∑ sl : zMod 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F,
    adjoinEqTop (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (submoduleInProof_93 (fun g (p : 𝓛.ValuationSubringValuationCondition × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ zMod (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.elimExtend (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end MatrixSubmoduleSrcData

def submoduleInProof_98 {T : ℕ} {J submoduleInProof_38 : Type} [Fintype J] (E : (submoduleInProof_38 → F) → submoduleInProof_3) (x : zMod T → J × submoduleInProof_38 → F) : submoduleInProof_3 :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure ShapeKindData (𝓛 : MatrixSubmoduleSrcData) where
  leCiSupBddAboveRangeLe : 𝓛.matrixSubmodule_2 → 𝓛.Ls → F
  src : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option 𝓛.matrixInProof_2

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} (p : ShapeKindData 𝓛)
def matrixSubmoduleSubmodule (n : 𝓛.matrixInProof_2) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def centerInvariant (o : zMod 𝓛.T × 𝓛.matrixSubmodule) : Fin 𝓛.b → F := valuationLeOne 𝓛.b ((p.matrixSubmoduleSubmodule (o.1, .inl o.2)).elim 0 Fin.val)
def SubringLamCondition : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.matrixSubmoduleSubmodule (g, .inl q) ≠ none) ∧ (∀ g a, p.matrixSubmoduleSubmodule (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) = none ↔ p.matrixSubmoduleSubmodule (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : zMod 𝓛.T × 𝓛.matrixSubmodule | p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3) (w : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) → submoduleInProof_6 (𝓛.l + 1)) : submoduleInProof_3 :=
  ∑ y : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → submoduleInProof_6 (𝓛.l + 1),
    adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.leCiSupBddAboveRangeLe j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def submoduleInProof_110 (c : Fin (𝓛.H + 1)) (g : zMod 𝓛.T) : 𝓛.ValuationSubringValuationCondition → Option 𝓛.matrixInProof_2 :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inr r) ∧ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.matrixSubmoduleSubmodule (g, .inr u) = some c then some (g, .inr u) else none))
def valuationBound_20 (c : Fin (𝓛.H + 1)) (g : zMod 𝓛.T) : 𝓛.Cc → F :=
  Sum.elim (fun k => p.leCiSupBddAboveRangeLe (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => adjoinEqTop (p.submoduleInProof_110 c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.submoduleInProof_110 c g k.1).elim 0 𝓛.encodeBound_2)
def submoduleInProof_164 (s : F) (γ : 𝓛.subalgebraInProof_8) (x sg : 𝓛.subringMvPolynomial) : submoduleInProof_3 :=
  adjoinEqTop (∀ g j, (∀ q, sg g (q, j) = existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) (fun o => x o.1 (o.2, j)) (g, .inr r))
def submoduleInProof_168 (γ : 𝓛.subalgebraInProof_8) (w : zMod 𝓛.T × Fin 𝓛.matrixInProof_10 → submoduleInProof_6 (𝓛.l + 1)) : submoduleInProof_3 :=
  adjoinEqTop (∀ g j, (∀ r, p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def comapIffValuation (c : Fin (𝓛.H + 1)) (z : 𝓛.subalgebraInProof_8 × 𝓛.subalgebraMatrixSubmodule × 𝓛.subalgebraMatrixSubmodule) (g : zMod 𝓛.T) : 𝓛.submonoidEnd_2 → F :=
  Sum.elim (p.valuationBound_20 c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def submoduleMatrixSubmodule (g : zMod 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕
    (𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.leCiSupBddAboveRangeLe (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.encodeBound_2 n))
    fun k => (p.matrixSubmoduleSubmodule (g, k.1)).elim 0 fun c => k.2.elim 1 (valuationLeOne 𝓛.b c)
end ShapeKindData

structure GoodCardBoundSubmoduleSrcData (𝓛 : MatrixSubmoduleSrcData) (x : ℕ) where
  good : (zMod 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  cardBound_3 : (zMod 𝓛.T → Fin 𝓛.k₀ → F) → ShapeKindData 𝓛
  ok : ∀ κ, good κ → (cardBound_3 κ).SubringLamCondition
  fn : submoduleInProof_4 (x * 2 ^ 𝓛.T) fun (κ : zMod 𝓛.T × Fin 𝓛.k₀ → F) (y : zMod 𝓛.T × Option _) =>
    adjoinEqTop (good fun g k => κ (g, k)) * y.2.elim 1 ((cardBound_3 fun g k => κ (g, k)).submoduleMatrixSubmodule y.1)

def GoodCardBoundSubmoduleSrcData.natDegreeIdentity {𝓛 : MatrixSubmoduleSrcData} {x : ℕ} (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (w : zMod 𝓛.T × Fin 𝓛.matrixInProof_10 → submoduleInProof_6 (𝓛.l + 1))
    (subalgebraMatrix : Fin (𝓛.H + 1) → (zMod 𝓛.T → 𝓛.submonoidEnd_2 → F) → (zMod 𝓛.T → 𝓛.subalgebraValuationSubring → F) → (zMod 𝓛.T → 𝓛.subalgebraValuationSubring → F) → submoduleInProof_3)
    (xl ofRealMulVec : 𝓛.subringMvPolynomial) : submoduleInProof_3 :=
  aevalNeIdeal 𝓛.toFunSuccAbove (fun (γ : 𝓛.subalgebraInProof_8) x s => adjoinEqTop (P.good fun g k => γ g (.inl k)) *
      ((P.cardBound_3 fun g k => γ g (.inl k)).submoduleInProof_168 γ w * (P.cardBound_3 fun g k => γ g (.inl k)).submoduleInProof_164 0 γ x s))
    (fun γ x s => (P.cardBound_3 fun g k => γ g (.inl k)).submoduleInProof_164 1 γ x s)
    (fun c z => subalgebraMatrix c ((P.cardBound_3 fun g k => z.1 g (.inl k)).comapIffValuation c z)) xl ofRealMulVec

end
end ArithmeticProofFramework.DyadicCycleBound

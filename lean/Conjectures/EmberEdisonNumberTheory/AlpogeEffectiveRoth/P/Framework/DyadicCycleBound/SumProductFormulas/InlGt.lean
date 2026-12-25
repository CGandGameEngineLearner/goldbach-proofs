module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.OwnBoth
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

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

namespace CompUnusedVariablesTheory_2
variable [Val] {J J' submoduleSubmonoidEnd P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def equivFinInProof_3 (j : J') : ℕ := Fintype.equivFin J' j

lemma equivFinLtCard_2 (j : J') : equivFinInProof_3 j < card J' := (Fintype.equivFin J' j).2
lemma iEqJ_8 {i j : J'} (h : equivFinInProof_3 i = equivFinInProof_3 j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma equivFinEqN {n : ℕ} (h : n < card J') : ∃ j : J', equivFinInProof_3 j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [equivFinInProof_3]⟩

def elimCond_4 (cd : ℕ → submoduleSubmonoidEnd → F) (S : J → Prop) (j : J) : Bool ⊕ submoduleSubmonoidEnd → F :=
  Sum.elim (fun b => cond b (adjoinEqTop (S j)) 0) (cd (finrankLeMinpoly S j))
def elimCond_3 (cd : ℕ → submoduleSubmonoidEnd → F) (S : J → Prop) (j : J') : Bool ⊕ submoduleSubmonoidEnd → F :=
  Sum.elim (fun b => cond b (adjoinEqTop (equivFinInProof_3 j < distBound_5 S)) 1) (cd (equivFinInProof_3 j))
def ElimCondInlCondition (cd : ℕ → submoduleSubmonoidEnd → F) (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) : Prop :=
  c = elimCond_4 cd (fun j => c j (.inl true) = 1) ∧ c' = elimCond_3 cd fun j => c j (.inl true) = 1
def ElimInlCondition_2 (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) (v : J → Y) (v' : J' → Y) : Prop :=
  InlIdentityInlCondition (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → submoduleSubmonoidEnd → F} {S : J → Prop}

lemma inlIffElimCond (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) :
    ElimCondInlCondition cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = elimCond_4 cd S ∧ c' = elimCond_3 cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [ElimCondInlCondition, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, elimCond_4 cd S j (.inl true) = 1 ↔ S j := fun j => pIff
    exact ⟨by rw [ElimCondInlCondition, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma iffElimCondEquivFin (hS : distBound_5 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : ElimInlCondition_2 (elimCond_4 cd S) (elimCond_3 cd S) v v' ↔ ∀ j j', S j → finrankLeMinpoly S j = equivFinInProof_3 j' → v j = v' j' := by
  have lt : ∀ j, S j → finrankLeMinpoly S j < card J' := fun j h => (cardLtCardEquivFinLt h).trans_le hS
  simp only [ElimInlCondition_2, InlIdentityInlCondition, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, elimCond_4, elimCond_3, cond, pIff]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ cardLtCardEquivFinLt a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := equivFinEqN (lt j a)
      refine .inr ⟨j', e ▸ cardLtCardEquivFinLt a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (iEqJ b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (iEqJ_8 ((hcd _ (lt j a) _ (equivFinLtCard_2 i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := nIdentity_5 a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (iEqJ b' b ((hcd _ (equivFinLtCard_2 j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (iEqJ_8 (hcd _ (equivFinLtCard_2 j') _ (equivFinLtCard_2 i) t).symm))

lemma equivFinIdentity_6 [Fintype Y] [Zero Y] (hS : distBound_5 S ≤ card J') (p : J → Y) (V : Y → submoduleInProof_3) :
    ∑ y : J' → Y, adjoinEqTop (∀ j j', S j → finrankLeMinpoly S j = equivFinInProof_3 j' → p j = y j') *
      ∏ j', (if equivFinInProof_3 j' < distBound_5 S then V (y j') else adjoinEqTop (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, adjoinEqTop (∀ j, S j → finrankLeMinpoly S j = equivFinInProof_3 j' → p j = v) *
      (if equivFinInProof_3 j' < distBound_5 S then V v else adjoinEqTop (v = 0)) =
      (canonicalHeights_9 S (equivFinInProof_3 j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : canonicalHeights_9 S (equivFinInProof_3 j') with _ | j
    · have h := canonicalHeightsIffDistBound.1 e
      have : ∀ v, ∀ j, S j → finrankLeMinpoly S j = equivFinInProof_3 j' → p j = v := fun v j a b => absurd (cardLtCardEquivFinLt a) (b ▸ h.not_gt)
      simpa [oneIdentity_2 (this _), h.not_gt] using sumIdentity_4 (K := submoduleInProof_3) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := canonicalHeightsIff.1 e
      have : ∀ v, (∀ i, S i → finrankLeMinpoly S i = equivFinInProof_3 j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [iEqJ a' a (b'.trans b.symm)]⟩
      have l : equivFinInProof_3 j' < distBound_5 S := b ▸ cardLtCardEquivFinLt a
      simp [this, l, a]
  rw [← elimEqProd_2 (fun j' : J' => canonicalHeights_9 S (equivFinInProof_3 j')) _ fun j h => ?_]
  · simp only [← one, ← sumIdentity_8]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prodIdentity, propextExactsEq forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := equivFinEqN ((cardLtCardEquivFinLt a).trans_le hS)
    exact ⟨j', canonicalHeightsIff.2 ⟨a, e.symm⟩, fun i q => iEqJ_8 ((canonicalHeightsIff.1 q).2.symm.trans e.symm)⟩

def submoduleInProof_46 (recInl : (P ⊕ W₀ → F) → submoduleInProof_3) (a : F) (p : P → F) (w : W₀ → F) : submoduleInProof_3 :=
  if a = 1 then adjoinEqTop (w = 0) else recInl (Sum.elim p w)
def submoduleInProof_175 (recInl : (P ⊕ W₀ → F) → submoduleInProof_3) (a : F) (p : P → F) (w : W₀ → F) : submoduleInProof_3 :=
  if a = 1 then recInl (Sum.elim p w) else adjoinEqTop (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype submoduleSubmonoidEnd]

lemma submoduleEqElim_4 (recInl : (P ⊕ W₀ → F) → submoduleInProof_3) {E : (W₀ → F) → submoduleInProof_3} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, submoduleInProof_46 recInl (adjoinEqTop s) p w * E w = if s then 1 else ∑ w, recInl (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [submoduleInProof_46, a, h]
lemma submoduleEqElim_2 (recInl : (P ⊕ W₀ → F) → submoduleInProof_3) {E : (W₀ → F) → submoduleInProof_3} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, submoduleInProof_175 recInl (adjoinEqTop s) p w * E w = if s then ∑ w, recInl (Sum.elim p w) * E w else adjoinEqTop (p = 0) := by
  by_cases a : s
  · simp [submoduleInProof_175, a]
  · by_cases b : p = 0 <;> simp [submoduleInProof_175, a, b, h]

def inlGt (cd : ℕ → submoduleSubmonoidEnd → F) (R₀ : (P ⊕ W₀ → F) → submoduleInProof_3) (R₁ : (P ⊕ W₁ → F) → submoduleInProof_3) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : submoduleInProof_3 :=
  adjoinEqTop (ElimCondInlCondition cd c c') * ((∏ j, adjoinEqTop (c j (.inl true) = 1 ↔ S j) * submoduleInProof_46 R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', submoduleInProof_175 R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem inlGtEqElim (hS : distBound_5 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → submoduleInProof_3) (R₁ : (P ⊕ W₁ → F) → submoduleInProof_3) {E₀ : (W₀ → F) → submoduleInProof_3} {E₁ : (W₁ → F) → submoduleInProof_3} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {elimExtend : (P → F) → Y} (hp : elimExtend.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ submoduleSubmonoidEnd → F, ∑ y, ∑ w, ∑ w', inlGt cd R₀ R₁ S p c c' y w w' *
      (adjoinEqTop (ElimInlCondition_2 c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) y w w', inlGt cd R₀ R₁ S p c c' y w w' *
      (adjoinEqTop (ElimInlCondition_2 c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      adjoinEqTop (c = elimCond_4 cd S) * (adjoinEqTop (c' = elimCond_3 cd S) * (adjoinEqTop (ElimInlCondition_2 c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j)) *
        ((∏ j, submoduleInProof_46 R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, submoduleInProof_175 R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (adjoinEqTop (c = _)), mulIdentity_11, ← propextExactsEq (inlIffElimCond c c'), ← mulIdentity_11]
    simp only [inlGt, prod_mul_distrib, prodIdentity]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sumIdentity_4]
  rw [sumIdentity_8 fun j w => submoduleInProof_46 R₀ (elimCond_4 cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sumIdentity_8 fun j w => submoduleInProof_175 R₁ (elimCond_3 cd S j (.inl true)) (y j) w * E₁ w]
  simp only [iffElimCondEquivFin hS hcd, hp.eq_iff, elimCond_4, elimCond_3, Sum.elim_inl, cond, submoduleEqElim_4 _ h₀, submoduleEqElim_2 _ h₁,
    mul_left_comm (adjoinEqTop _), ← mul_sum]
  rw [equivFinIdentity_6 hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end CompUnusedVariablesTheory_2
end
end ArithmeticProofFramework.DyadicCycleBound

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

section rationalImage
variable {I G N A B T V : Type} {ac : I → Prop}

lemma iffExactsAbsurd (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {toPArithmeticAction : G → N → F} {tg : G → N → T}
    {polynomialMvPolynomial_3 : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ toPArithmeticAction (p i) (k i) ≠ toPArithmeticAction (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, InlIdentityInlCondition (fa g) (toPArithmeticAction g) (tg g) (polynomialMvPolynomial_3 g)) ↔ ∀ i, ac i → polynomialMvPolynomial_3 (p i) (k i) = polynomialMvPolynomial_3 (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, s3Impl⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), s3Impl, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)

lemma cardFactorialIdentity (p : I → G) (isNonarchimedeanFactorial : I → A) (cardFactorial : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ isNonarchimedeanFactorial i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ cardFactorial i = n)
    (ht : ∀ i, ac i → tb (p i) (cardFactorial i) = ta (p i) (isNonarchimedeanFactorial i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (isNonarchimedeanFactorial i) = ta (p j) (isNonarchimedeanFactorial j) → i = j) :
    (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (isNonarchimedeanFactorial i) = vb (p i) (cardFactorial i) := by
  have tag : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (isNonarchimedeanFactorial i) = ta (p j) (isNonarchimedeanFactorial j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (iffExactsAbsurd (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map isNonarchimedeanFactorial cardFactorial) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have tiImpl := ht i a <;> have tj := ht j b <;>
      simp only [← e] at t tj <;> simp [t, tiImpl, tj]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end rationalImage

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def valuationStrictBound (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma diteEqLeftDiteEqRightEq (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : valuationStrictBound ac ν v (ν i) = v i := by
  have e : ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [valuationStrictBound, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
lemma valueEqZero_687 {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : valuationStrictBound ac ν v s = 0 := dite_eq_right h
lemma valueEqZero_74 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = valuationStrictBound ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => diteEqLeftDiteEqRightEq hν, fun s => valueEqZero_687⟩
  · by_cases e : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [diteEqLeftDiteEqRightEq hν a, h.1 i a]
    · rw [valueEqZero_687 e, h.2 s e]
lemma iffUnfold {R : Type} {v : I → R → F} {r : R} (hvImpl : ∀ i, v i r = 1) (s : S) :
    valuationStrictBound ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold valuationStrictBound
  split_ifs with h <;> simp [h, hvImpl]
end mv

section fderivIdentityInl
variable {J submoduleSubmonoidEnd Kv L : Type} {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {i j : J}

abbrev ClosedAppSubAppData (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (i : J) : Prop := c i (.inl true) = 1
abbrev inlSubDep (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (i : J) : F := c i (.inl false)
def subDep (c : J → Bool ⊕ submoduleSubmonoidEnd → F) : J → J := (fderivIdentity c).choose
def valuationLtOne_5 (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (i : J) : J := if inlSubDep c i = 0 then i else subDep c i
def lead [Zero L] (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (lab : J → L) (i : J) : L := if ClosedAppSubAppData c i then lab (valuationLtOne_5 c i) else 0

lemma subDep_8 (h : rangeRenaming c) : IsAlgebraicInlIdentityCondition c (subDep c) := (fderivIdentity c).choose_spec h
lemma subDepEqI (h : rangeRenaming c) (i : J) : subDep c (subDep c i) = i := (subDep_8 h i).1
lemma subDepIff_3 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : InlInrCondition c i j ↔ j = i ∨ j = subDep c i := (((subDep_8 h) i).2.2 a).2 j
lemma subDep_6 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : InlInrCondition c i (subDep c i) := (subDepIff_3 h a).2 (.inr rfl)
lemma subDep_4 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : ClosedAppSubAppData c (subDep c i) := (subDep_6 h a).2.1
lemma subDepDistinct (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : inlSubDep c i ≠ inlSubDep c (subDep c i) := (((subDep_8 h) i).2.2 a).1
lemma subDepIdentity_3 (i : J) : valuationLtOne_5 c i = i ∨ valuationLtOne_5 c i = subDep c i := by
  unfold valuationLtOne_5
  split_ifs <;> simp
lemma exactsSubDep (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : ClosedAppSubAppData c (valuationLtOne_5 c i) := by
  rcases subDepIdentity_3 (c := c) i with e | e <;> rw [e]
  exacts [a, subDep_4 h a]
lemma valueEqZero_270 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : inlSubDep c (valuationLtOne_5 c i) = 0 := by
  have := subDepDistinct h a
  unfold valuationLtOne_5
  split_ifs with r
  · exact r
  · exact (by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
lemma subDepIdentity_4 (h : rangeRenaming c) (a : ClosedAppSubAppData c i) : valuationLtOne_5 c (subDep c i) = valuationLtOne_5 c i := by
  have := subDepDistinct h a
  unfold valuationLtOne_5
  rw [subDepEqI h]
  by_cases r : inlSubDep c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
lemma logIdentity_16 (h : rangeRenaming c) (e : valuationLtOne_5 c i = valuationLtOne_5 c j) : j = i ∨ j = subDep c i := by
  rcases subDepIdentity_3 (c := c) i with a | a <;> rcases subDepIdentity_3 (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, subDepEqI h])
  · exact .inr e.symm
  · exact .inl (by rw [← subDepEqI h j, ← e, subDepEqI h])

lemma subDepIdentity_5 {V : Type} (w : J → V) : InlIdentityInlCondition (ClosedAppSubAppData c) (inlSubDep c) (fun j k => c j (.inr k)) w ↔
    rangeRenaming c ∧ ∀ i, ClosedAppSubAppData c i → w i = w (subDep c i) := by
  by_cases h : rangeRenaming c
  · simp only [h, true_and]
    refine iffInrExacts (subDep c) fun i a => ⟨subDep_4 h a, subDepDistinct h a, fun k b => ?_⟩
    rw [← subDepIff_3 h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma rangeRenamingIdentity_2 (x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : PrImpl x = adjoinEqTop (rangeRenaming (fun j k => x (j, .inl k)) ∧
    ∀ i, ClosedAppSubAppData (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (subDep (fun j k => x (j, .inl k)) i, .inr k)) :=
  (inlIdentity_3 x).trans (propextExactsEq (subDepIdentity_5 (c := fun j k => x (j, .inl k)) fun j k => x (j, .inr k)))

lemma subDepIdentity {G X matrixInProof_2 V : Type} [Zero L] (h : rangeRenaming c) (p : J → G) (k : J → matrixInProof_2) (lab : J → L) {fb : G → F × matrixInProof_2 → F}
    {ta : G → X → L} {tb : G → F × matrixInProof_2 → L} {va : G → X → V} {vb : G → F × matrixInProof_2 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ p i = g ∧ (inlSubDep c i, k i) = n)
    (hp : ∀ i, ClosedAppSubAppData c i → p (subDep c i) = p i) (ht : ∀ i, ClosedAppSubAppData c i → tb (p i) (inlSubDep c i, k i) = lead c lab i)
    (hi : ∀ i j, ClosedAppSubAppData c i → ClosedAppSubAppData c j → p i = p j → inlSubDep c i = inlSubDep c j → lab i = lab j → i = j) :
    (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, ClosedAppSubAppData c i → vb (p i) (inlSubDep c i, k i) = vb (p (subDep c i)) (inlSubDep c (subDep c i), k (subDep c i)) := by
  have pl : ∀ i, ClosedAppSubAppData c i → p (valuationLtOne_5 c i) = p i := fun i a => by
    rcases subDepIdentity_3 (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (iffExactsAbsurd (subDep c) p (fun i => .inr (inlSubDep c i, k i)) ?_ (fun i a => ⟨subDep_4 h a, hp i a, subDepDistinct h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have tj := ht j b
    rw [← e] at tj
    simp only [Sum.elim_inr, ht i a, tj, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => logIdentity_16 h (hi _ _ (exactsSubDep h a) (exactsSubDep h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [valueEqZero_270 h a, valueEqZero_270 h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [subDepIdentity_4 h a]]
end fderivIdentityInl

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.CondExacts
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.Extend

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

variable {submoduleSubmonoidEnd Kv : Type} {η : ℕ}

abbrev ValuationSubringValuationCondition (η : ℕ) := zMod η × zMod η
abbrev submoduleInProof_25 (η : ℕ) := zMod η × F × zMod η
lemma cardEqPow_17 : card (ValuationSubringValuationCondition η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma cardEqPow_13 : card (submoduleInProof_25 η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def evalEqUniv (c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (m : ValuationSubringValuationCondition η → zMod η) (i : ValuationSubringValuationCondition η) : submoduleInProof_25 η := (i.1, inlSubDep c i, m i)
def valuationBound_20 (c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (m : ValuationSubringValuationCondition η → zMod η) : submoduleInProof_25 η → Option (Bool × Fin η) → F :=
  valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c m) fun i => elimInProof_40 (condExacts i.2 (lead c Prod.fst i))

lemma rowInjective {c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F} {m : ValuationSubringValuationCondition η → zMod η} (h : NameSpanChartKindData c Prod.fst m) (i j : ValuationSubringValuationCondition η) (a : ClosedAppSubAppData c i)
    (b : ClosedAppSubAppData c j) (e : evalEqUniv c m i = evalEqUniv c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

lemma elimIdentity_7 {V : Type} [Zero V] {c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F} {m : ValuationSubringValuationCondition η → zMod η} (h : rangeRenaming c)
    (hm : ∀ i, ClosedAppSubAppData c i → m (subDep c i) = m i) (hn : NameSpanChartKindData c Prod.fst m) (v : ValuationSubringValuationCondition η → V) (u : submoduleInProof_25 η → V) :
    ((∀ s, valuationBound_20 c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : zMod η, InlIdentityInlCondition (fun n : zMod η ⊕ F × zMod η =>
          Sum.elim (fun _ => 0) (fun n => valuationBound_20 c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => valuationBound_20 c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : zMod η, InlIdentityInlCondition (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => valuationBound_20 c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => valuationBound_20 c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c m) v ∧ ∀ i, ClosedAppSubAppData c i → v i = v (subDep c i) := by
  have fl : ∀ s, valuationBound_20 c m s none = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ evalEqUniv c m i = s := iffUnfold (r := none) fun _ => rfl
  have polynomialInProof : ∀ i, ClosedAppSubAppData c i → valuationBound_20 c m (evalEqUniv c m i) = elimInProof_40 (condExacts i.2 (lead c Prod.fst i)) := fun i a =>
    diteEqLeftDiteEqRightEq (rowInjective hn) a
  rw [subDepIdentity h m Prod.fst Prod.fst, cardFactorialIdentity (ac := ClosedAppSubAppData c) Prod.fst Prod.snd fun i => (inlSubDep c i, m i),
    valueEqZero_74 (rowInjective hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (subDep_4 h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (subDep_4 h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [evalEqUniv, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (polynomialInProof i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [evalEqUniv, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (polynomialInProof i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

lemma submoduleGtValuationBound_2 (hc : CardColCondition) (submoduleSubmonoidEnd : Type) [Fintype submoduleSubmonoidEnd] (η : ℕ) : ∃ col : (ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) → ValuationSubringValuationCondition η → zMod η,
    (∀ c, rangeRenaming c → (∀ i, ClosedAppSubAppData c i → col c (subDep c i) = col c i) ∧ NameSpanChartKindData c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (o : (ι → F) → submoduleInProof_25 η → Option (Bool × Fin η) → F),
      (∀ j t, CompCondition (c · j t)) → (∀ s t, CompCondition (o · s t)) →
      submoduleInProof_14 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card submoduleSubmonoidEnd + η + 1) ^ 5) fun x => adjoinEqTop (o x = valuationBound_20 (c x) (col (c x)) ∧ rangeRenaming (c x)) := by
  have hJImpl : card (ValuationSubringValuationCondition η) = 2 ^ (2 * η) := cardEqPow_17
  obtain ⟨col, h1, h2⟩ := existsColSubmodule hc (ValuationSubringValuationCondition η) submoduleSubmonoidEnd (Fin η) (σ := 2 * η) (η := η) hJImpl.le (by omega)
  have h3 := fun c (h : rangeRenaming c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, CompCondition fun x : ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .existsArithmeticAbelianHeights _
  have hInlIdentity_10 : ∀ j t, CompCondition fun x : ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).supportEqAlgebraMap Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3 (h1 _ _ (fun _ => Prod.fst) _ hInlIdentity_10 (fun _ _ => .const _) (lb false))
    (submoduleGtLab (M := 3 * 2 ^ (2 * η)) (b := 9 * (card submoduleSubmonoidEnd + η + 1)) (lab := fun _ => Prod.fst) hInlIdentity_10 (fun _ _ => .const _)
      (lb true) (cardEqPow_17.le.trans (by omega)) hM (by simp; omega)))
    (submoduleGtAct_2 (M := 3 * 2 ^ (2 * η)) (b := 9 * (card submoduleSubmonoidEnd + η + 1))
      (ν := fun x => evalEqUniv (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => condExacts i.2 fun t => x (.inr (true, i, t))) elimInjective (fun j => hInlIdentity_10 j (.inl true))
      (fun j => elimInjectiveGt (fun _ => .const _) (hInlIdentity_10 j _) (lb false j)) (fun j => condExactsGt (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).supportEqAlgebraMap Sum.inl) ((congrArg₂ (· + ·) cardEqPow_17 cardEqPow_13).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, reprIdentity_2]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, e3Impl⟩
      rw [e1, actIffOut injectiveElimInjective (rowInjective (h3 _ h))] at e3Impl
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [valuationBound_20, ← e2] using e3Impl
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (actIffOut injectiveElimInjective (rowInjective (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (ValuationSubringValuationCondition η), hJImpl, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card submoduleSubmonoidEnd + η + 2 * η + 1) ^ 5 ≤ (3 * (card submoduleSubmonoidEnd + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card submoduleSubmonoidEnd + η + 1) ^ 3 ≤ (card submoduleSubmonoidEnd + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card submoduleSubmonoidEnd + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card submoduleSubmonoidEnd + η + 1) ^ 5 = y, (card submoduleSubmonoidEnd + η + 1) ^ 3 = z, (card submoduleSubmonoidEnd + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

abbrev roleInProof (η : ℕ) (Kv : Type) := submoduleInProof_25 η × (Option (Bool × Fin η) ⊕ Kv)

def isAlgebraicIntermediateField_3 (x : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F) (p : Bool × zMod η) :
    (zMod η ⊕ F × zMod η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (elimCond (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (elimCond (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma inrInlGt_3 (p n) : CompCondition fun x : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F => isAlgebraicIntermediateField_3 x p n := by
  have : Nonempty (ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine elimCondGt ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .existsArithmeticAbelianHeights _ | exact .const _

lemma submoduleEqElim (hc : CardColCondition) (submoduleSubmonoidEnd Kv : Type) [Fintype submoduleSubmonoidEnd] [Fintype Kv] (η : ℕ) :
    ∃ L : (ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F) → submoduleInProof_3,
      submoduleInProof_14 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card submoduleSubmonoidEnd + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧
      ∀ x, PrImpl x = ∑ a, L (Sum.elim x a) * ∏ p, PrImpl (isAlgebraicIntermediateField_3 (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := submoduleGtValuationBound_2 hc submoduleSubmonoidEnd η
  refine ⟨_, submoduleInProof_27 (submoduleGt_3 (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .existsArithmeticAbelianHeights _) fun _ _ => .existsArithmeticAbelianHeights _) (submoduleGt fun s : submoduleInProof_25 η => submoduleGt fun k : Kv => submoduleGt_2
      (.existsArithmeticAbelianHeights (.inr (s, .inl none))) (.existsArithmeticAbelianHeights (.inr (s, .inr k))) (.existsArithmeticAbelianHeights (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [cardEqPow_13, mul_one]), fun x => SignTypeExactsCondition.adjoinEqTop _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, isAlgebraicIntermediateField_3, Bool.cond_true, Bool.cond_false, elimCondIdentity, prodIdentity,
    mulIdentity_11, rangeRenamingIdentity_2 x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : ValuationSubringValuationCondition η → Kv → F := fun i k => x (i, .inr k)
  refine (submoduleSubmoduleGt_5.sumEqCountP (fun p => p.2.elim (valuationBound_20 c (col c) p.1) (valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : rangeRenaming c => elimIdentity_7 h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem cardSubmodule_4 (hc : CardColCondition) (T η : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv]
    (hJImpl : card J ≤ 2 ^ (2 * η)) :
    SubmoduleCardCondition_4 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card submoduleSubmonoidEnd + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card submoduleSubmonoidEnd + η + 1)) (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Q × Bool × zMod η) (J := Fin 3 × zMod η) (submoduleSubmonoidEnd := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, StarCastGtCondition.detLog oneGt,
      fun x => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.ackMembership, fun p => isEmptyElim p.1.1, fun x => by simp [submoduleInProof_87]⟩
  obtain ⟨L, l1, l2Impl, expLeNorm⟩ := submoduleEqElim hc submoduleSubmonoidEnd Kv η
  have H := ((embeddingNonemptyOfCardLe_2 (T := T) (Q := Q) (Kv := Kv) (hJImpl.trans cardEqPow_17.ge) (le_refl (card submoduleSubmonoidEnd))).trans
    (prodGt_20 isAlgebraicIntermediateField_3 l1 l2Impl inrInlGt_3 expLeNorm)).trans
    (embeddingNonemptyOfCardLe_2 (Q := Q × Bool × zMod η) (J' := Fin 3 × zMod η) (powLtPowIffRight := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card submoduleSubmonoidEnd + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card submoduleSubmonoidEnd + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, cardEqPow_13]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card submoduleSubmonoidEnd = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition

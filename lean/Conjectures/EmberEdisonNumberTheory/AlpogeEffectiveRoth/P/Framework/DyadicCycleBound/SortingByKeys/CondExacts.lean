module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.TagZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.Submodule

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

variable {ι I J S N T V R subalgebraInProof_15 submoduleSubmonoidEnd subgroupElim : Type}

def elimCond (fa toPArithmeticAction : N → F) (tg : N → T → F) (polynomialMvPolynomial_3 : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (toPArithmeticAction p.1)) (tg p.1)) (polynomialMvPolynomial_3 p.1)
lemma elimCondIdentity (fa toPArithmeticAction : N → F) (tg : N → T → F) (polynomialMvPolynomial_3 : N → V → F) :
    PrImpl (elimCond fa toPArithmeticAction tg polynomialMvPolynomial_3) = adjoinEqTop (InlIdentityInlCondition (fun n => fa n = 1) toPArithmeticAction tg polynomialMvPolynomial_3) := inlIdentity_3 _
lemma elimCondGt {fa toPArithmeticAction : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {polynomialMvPolynomial_3 : (ι → F) → N → V → F}
    (h1 : ∀ n, CompCondition (fa · n)) (h2 : ∀ n, CompCondition (toPArithmeticAction · n)) (h3 : ∀ n k, CompCondition (tg · n k)) (h4 : ∀ n k, CompCondition (polynomialMvPolynomial_3 · n k)) (p) :
    CompCondition fun x => elimCond (fa x) (toPArithmeticAction x) (tg x) (polynomialMvPolynomial_3 x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype subalgebraInProof_15] [Fintype submoduleSubmonoidEnd]
  [Fintype subgroupElim] {M k b : ℕ}

lemma submoduleGt_72 {fa toPArithmeticAction : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {polynomialMvPolynomial_3 : (ι → F) → N → V → F}
    (h1 : ∀ n, CompCondition (fa · n)) (h2 : ∀ n, CompCondition (toPArithmeticAction · n)) (h3 : ∀ n k, CompCondition (tg · n k)) (h4 : ∀ n k, CompCondition (polynomialMvPolynomial_3 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    submoduleInProof_14 (1002 * (M * b ^ 3)) fun x => adjoinEqTop (InlIdentityInlCondition (fun n => fa x n = 1) (toPArithmeticAction x) (tg x) (polynomialMvPolynomial_3 x)) := by
  refine ((submoduleInProof_126 hN hM hb).comp (elimCondGt h1 h2 h3 h4)).mono ?_ fun x => elimCondIdentity ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma cardLePow_6 (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def elimInProof_40 (v : R → F) (o : Option R) : F := o.elim 1 v

def ElimActCondition_2 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → subalgebraInProof_15 → F) (out : S → Option R → F) : Prop :=
  InlIdentityInlCondition (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma actIffOut {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → subalgebraInProof_15 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    ElimActCondition_2 act ν val nm out ↔ out = valuationStrictBound (act · = 1) ν fun i => elimInProof_40 (val i) := by
  have hopImpl := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    cardFactorialIdentity (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (valueEqZero_74 hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((hopImpl hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(aIdentity_3 _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ iffUnfold (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (valueEqZero_74 hν).1 e
    exact ⟨(hopImpl hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma submoduleGtAct_2 [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → subalgebraInProof_15 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, CompCondition (act · i))
    (h2 : ∀ i t, CompCondition fun x => nm (ν x i) t) (h3 : ∀ i r, CompCondition (val · i r)) (h4 : ∀ s o, CompCondition (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card subalgebraInProof_15 + card R + 2 * k + 4 ≤ b) :
    submoduleInProof_14 (1003 * (M * b ^ 3)) fun x => adjoinEqTop (ElimActCondition_2 (act x) (ν x) (val x) nm (out x)) := by
  refine submoduleInProof_27 (submoduleGt_3 (submoduleGt_72 (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (submoduleGt fun s => submoduleGt fun r => submoduleGt_2 (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := cardLePow_6 (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def TotalDegreeCondition_2 (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (lab w : J → subgroupElim → F) : Prop :=
  InlIdentityInlCondition (ClosedAppSubAppData c) (inlSubDep c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ ClosedAppSubAppData c j → w j t = 0) ∧ (ClosedAppSubAppData c j → (inlSubDep c j = 0 → w j t = lab j t))

lemma reprIdentity_2 {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {lab w : J → subgroupElim → F} : TotalDegreeCondition_2 c lab w ↔ w = lead c lab ∧ rangeRenaming c := by
  rw [TotalDegreeCondition_2, subDepIdentity_5]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : ClosedAppSubAppData c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (exactsSubDep h a) (valueEqZero_270 h a)]
      rcases subDepIdentity_3 (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (subDep_4 h a), subDepIdentity_4 h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, valuationLtOne_5, ite_eq_left r]

lemma submoduleGtLab {c : (ι → F) → J → Bool ⊕ submoduleSubmonoidEnd → F} {lab w : (ι → F) → J → subgroupElim → F} (h1 : ∀ j t, CompCondition (c · j t))
    (h2 : ∀ j t, CompCondition (lab · j t)) (h3 : ∀ j t, CompCondition (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card submoduleSubmonoidEnd + card subgroupElim + 2 * k + 4 ≤ b) :
    submoduleInProof_14 (1131 * (M * b ^ 3)) fun x => adjoinEqTop (TotalDegreeCondition_2 (c x) (lab x) (w x)) := by
  refine submoduleInProof_27 (submoduleGt_3 (submoduleGt_72 (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (submoduleGt fun j => submoduleGt fun t => submoduleGt_3
      (submoduleGt_2 (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (submoduleGt_10 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := cardLePow_6 (N := J) (M := M) (b := b) (a := card subgroupElim) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

def CardColCondition : Prop := ∀ (J submoduleSubmonoidEnd Kg : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J × Fin η → F,
      submoduleInProof_4 (10 ^ 12 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 5) col ∧ ∀ c, rangeRenaming (fun j k => c (j, .inl k)) →
        (∀ i j, InlInrCondition (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def NameSpanChartKindData {A B : Type} (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, ClosedAppSubAppData c i → ClosedAppSubAppData c j → γ i = γ j → inlSubDep c i = inlSubDep c j → nm i = nm j → i = j

lemma iEqJ_9 {η : ℕ} {A B : Finset J} (nm : J → zMod η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma existsColSubmodule (hc : CardColCondition) (J submoduleSubmonoidEnd Kg : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kg] {σ η : ℕ}
    (hJImpl : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ submoduleSubmonoidEnd → F) → (J → Kg → F) → J → zMod η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ submoduleSubmonoidEnd → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → zMod η),
        (∀ j t, CompCondition (c · j t)) → (∀ j t, CompCondition (γ · j t)) → (∀ j t, CompCondition (o · j t)) →
        submoduleInProof_14 (10 ^ 12 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 5) fun x => adjoinEqTop (o x = col (c x) (γ x))) ∧
      ∀ c γ, rangeRenaming c → (∀ i, ClosedAppSubAppData c i → col c γ (subDep c i) = col c γ i) ∧
        ∀ nm : J → zMod η, NameSpanChartKindData c γ nm → NameSpanChartKindData c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J submoduleSubmonoidEnd Kg σ η hJImpl hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 l2Impl expLeNorm => ?_, fun c γ h => ?_⟩
  · refine (submoduleInProof_14.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => propextExactsEq ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, l2Impl j t, expLeNorm j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨k1Impl, k2Impl⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (k1Impl i _ (subDep_6 h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine iEqJ_9 nm (k2Impl (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (inlSubDep c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, p3Impl⟩ := mem_filter.1 hp
    obtain ⟨-, q1Impl, q2Impl, q3Impl⟩ := mem_filter.1 hq
    exact hn p q p1 q1Impl (funext fun t => (p3Impl t).trans (q3Impl t).symm) (p2.trans q2Impl.symm) e

def elimInjective {a η : ℕ} (s : zMod a × F × zMod η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma injectiveElimInjective {a η : ℕ} : Function.Injective (elimInjective (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma elimInjectiveGt {a η : ℕ} {g : (ι → F) → zMod a} {r : (ι → F) → F} {m : (ι → F) → zMod η} (hg : ∀ t, CompCondition (g · t))
    (hr : CompCondition r) (hm : ∀ t, CompCondition (m · t)) (t) : CompCondition fun x => elimInjective (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def condExacts {η : ℕ} (nm w : zMod η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma condExactsGt {η : ℕ} {nm w : (ι → F) → zMod η} (hn : ∀ t, CompCondition (nm · t)) (hw : ∀ t, CompCondition (w · t)) (r) :
    CompCondition fun x => condExacts (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition

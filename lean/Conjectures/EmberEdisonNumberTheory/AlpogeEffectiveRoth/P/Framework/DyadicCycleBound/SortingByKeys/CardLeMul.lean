module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.ToLexSrc

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

def LinearOrderCardCondition_7 (N v h s a : ℕ) {X : Type} (P : (X → F) → submoduleInProof_3) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (grpOverEqSpan : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, mvPolynomialInProof_2 (fun p => normedFieldEqNorm fun b => x (p, grpOverEqSpan b)) (σ x)) ∧ InrInlCondition_7 s a (cardLeFactorial σ) P

lemma toLexInProof_3 {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    LinearOrderCardCondition_7 N v h (N * (5 * (h + τ) + 3)) (N * τ) (PrImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ grpOverEqSpan hI hvImpl => equivGtAdd grpOverEqSpan hI hN hvImpl

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → submoduleInProof_3} {P₂ : (X₂ → F) → submoduleInProof_3}

def toLexInProof_5 (σ : (valuationSubringInProof (2 ^ h + B) β × valuationSubringInProof_8 L h Kv → F) → Equiv.Perm (valuationSubringInProof (2 ^ h + B) β))
    (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (y : toLexInProof G (2 ^ h + B) β × valuationSubringInProof_8 L h Kv) : F :=
  cardLeFactorial σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def toLexInProof_2 {W : Type} (a : toLexInProof G B β × W → F) (z : Bd G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def toLexInProof_4 {W : Type} (π : (Bd G B × Fin (β + 1) × W → F) → Equiv.Perm (Bd G B)) (a : toLexInProof G B β × W → F)
    (y : toLexInProof G B β × W) : F := cardLeFactorial π (toLexInProof_2 a) (y.1.1, y.1.2, y.2)

lemma toLexInProof_6 {σ : (valuationSubringInProof (2 ^ h + B) β × valuationSubringInProof_8 L h Kv → F) → Equiv.Perm (valuationSubringInProof (2 ^ h + B) β)}
    (H : InrInlCondition_7 s₁ a₁ (cardLeFactorial σ) P₁) :
    InrInlCondition_7 ((G + 1) * s₁) ((G + 1) * a₁) (toLexInProof_5 (G := G) σ) (existsCardValuationCondition (Fin (G + 1)) P₁) := by
  refine (((SubmoduleCardCondition_10.inlMemInr (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv ⊕ toLexInProof G (2 ^ h + B) β × valuationSubringInProof_8 L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(constInProof_8 g i).supportEqAlgebraMap Sum.inl, .existsArithmeticAbelianHeights _]
  · simp only [existsCardValuationCondition, prodIdentity, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact propextExactsEq ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma toLexInProof_8 {W : Type} {π : (Bd G B × Fin (β + 1) × W → F) → Equiv.Perm (Bd G B)}
    (H : InrInlCondition_7 s₂ a₂ (cardLeFactorial π) P₂) : InrInlCondition_7 s₂ a₂ (toLexInProof_4 π) P₂ := by
  refine (SubmoduleCardCondition_10.comp H (fun (x : toLexInProof G B β × W ⊕ toLexInProof G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .existsArithmeticAbelianHeights _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact propextExactsEq ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma cardLeAdd_11 (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (toLexInProof G B β × valuationSubringInProof_8 L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma zMod_140 (H₁ : LinearOrderCardCondition_7 (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : LinearOrderCardCondition_7 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) → submoduleInProof_3,
      SubmoduleCardCondition_10 (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (existsCardValuationCondition (Fin r) (evalEqZero (existsCardValuationCondition (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, InrInlCondition_2 (r ≤ ·.1.1) x.curry → Φ x = adjoinEqTop (InrInlCondition x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := curryIdentity (I := toLexInProof G B β) (submoduleSubmonoidEnd := Fin L × Fin h) (Kv := Kv)
    have := cardLeAdd_11 (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (toLexInProof G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (toLexInProof G B β × valuationSubringInProof_8 L h Kv) := by
      rw [Fintype.card_prod (toLexInProof G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (SubmoduleCardCondition_10.subringLinearMap h1 h2 fun _ => by simp [existsCardValuationCondition]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, i1Impl, i2Impl⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (valuationSubringInProof (2 ^ h + B) β) (valuationSubringInProof_8 L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (Bd G (2 ^ h + B)) (Fin (β + 1) × valuationSubringInProof_8 L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := cardLeAdd_11 (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((toLexInProof_6 s2).use ((toLexInProof_8 p2).use i1Impl)).elimInProof.logGtRec.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : ValuationSubringEquivPermToLexData ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => toLexInProof_5 σ x (toLex (u, i), t))
        (π (toLexInProof_2 (toLexInProof_5 σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (toLexInProof_2 (toLexInProof_5 σ x))⟩
    exact (i2Impl (toLexInProof_4 π (toLexInProof_5 σ x)) (P.spec.2 hx)).trans (propextExactsEq P.spec.1)

variable {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd]

def cardLeMul_2 (f : toLexInProof G B β → Option J) (f' : Fin L × Fin h → Option submoduleSubmonoidEnd) (x : J × (submoduleSubmonoidEnd ⊕ Kv) ⊕ Unit → F)
    (y : toLexInProof G B β × valuationSubringInProof_8 L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma unfoldDsimp_2 (f : toLexInProof G B β → Option J) (f' : Fin L × Fin h → Option submoduleSubmonoidEnd) (y : toLexInProof G B β × valuationSubringInProof_8 L h Kv) :
    CompCondition (cardLeMul_2 f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold cardLeMul_2
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .existsArithmeticAbelianHeights _]
  exacts [.const _, .existsArithmeticAbelianHeights _]

lemma elimEqDeduction {f : toLexInProof G B β → Option J} {f' : Fin L × Fin h → Option submoduleSubmonoidEnd} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (submoduleSubmonoidEnd ⊕ Kv) → F) : adjoinEqTop (InrInlCondition (cardLeMul_2 f f' (Sum.elim x 0)).curry) = DeductionImpl x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine propextExactsEq ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, cardLeMul_2, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, cardLeMul_2]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma deductionInProof (H₁ : LinearOrderCardCondition_7 (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : LinearOrderCardCondition_7 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hJImpl : card J ≤ (G + 1) * (B + 1) * (β + 1)) (hvImpl : card submoduleSubmonoidEnd + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    SubmoduleCardCondition_10 (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (DeductionImpl (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (existsCardValuationCondition (Fin L) (evalEqZero (existsCardValuationCondition (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, i1Impl, i2Impl⟩ := zMod_140 (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := toLexInProof G B β) (by simpa using hJImpl)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option submoduleSubmonoidEnd) (β := Fin L × Fin h) (by simpa using hvImpl)
  refine (i1Impl.mvPolynomialEqAlgebraMap_3 _ (unfoldDsimp_2 (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [i2Impl _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (elimEqDeduction (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.MvPolynomialIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.CondSuccCondition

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

lemma toLexIff_2 {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

lemma toLexIdentity_3 {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : mvPolynomialInProof_2 f σ) (b i) (c : Fin n)
    (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((toLexIff_2 ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place : ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, toLexIff_2] at a1 a2
    have := (h1 j).not_gt
    obtain rfl : a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j') : (c, j) = (c, j'))) (.last β)
  exact p2 j e

variable {G B β L h : ℕ} {Kv : Type}

abbrev valuationSubringInProof_8 (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev valuationSubringInProof (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev Bd (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev toLexInProof (G B β : ℕ) := Bd G B ×ₗ Fin (β + 1)

def signType (r : Fin L) (v : valuationSubringInProof_8 L h Kv → F) : ℕ := normedFieldEqNorm fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → valuationSubringInProof_8 L h Kv → F} {Y : I' → valuationSubringInProof_8 L h Kv → F} {src : I' → I}

lemma iffSrc_2 (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) : InrInlCondition Y ↔ InrInlCondition X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b

lemma signTypeLeRflLe [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      signType r (Y p) ≤ signType r (Y q) ∧ (signType r (Y p) = signType r (Y q) → src p < src q))
    (c : InrInlCondition_2 (r.1 + 1 ≤ ·.1.1) X) : InrInlCondition_2 (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 l2Impl a1 a2 a3 a4Impl ⟨t, j⟩ ht
  obtain ⟨b1Impl, b2Impl⟩ := h2 p q l1 a1 a2
  obtain ⟨b3Impl, b4Impl⟩ := h2 q u l2Impl a2 a3
  have e : signType r (Y p) = signType r (Y u) := congrArg normedFieldEqNorm (funext fun b => a4Impl (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl : r = t := Fin.ext e'
    exact congrFun (injectiveInProof (b1Impl.antisymm (e ▸ b3Impl))) j
  have := c _ _ _ (b2Impl (by omega)) (b4Impl (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => a4Impl t (Nat.le_of_succ_le o)) _ ht
end

lemma addLePow_96 : B + 1 ≤ 2 ^ h + B + 1 := by simp

def ext (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (g : Fin (G + 1)) (y : valuationSubringInProof (2 ^ h + B) β × valuationSubringInProof_8 L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => valuationLeOne h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma constInProof_8 (g : Fin (G + 1)) (y : valuationSubringInProof (2 ^ h + B) β × valuationSubringInProof_8 L h Kv) : CompCondition (ext · g y) :=
  CompCondition.diteTrueDiteFalseGt (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const _

lemma toLexIdentity_2 (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE addLePow_96 b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2

lemma toLexEqElim (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => valuationLeOne h (b.1 - (B + 1)) t.2) 0 := dite_eq_right (not_lt.2 o)

structure ValuationSubringEquivPermToLexData (r : Fin L) (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (σ : Fin (G + 1) → Equiv.Perm (valuationSubringInProof (2 ^ h + B) β))
    (a : Bd G (2 ^ h + B) → Fin (β + 1) → valuationSubringInProof_8 L h Kv → F) (ρ : Equiv.Perm (Bd G (2 ^ h + B))) : Prop where
  hσ : ∀ g, mvPolynomialInProof_2 (fun p => signType r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : mvPolynomialInProof_2 (fun u => signType r (a u (.last β))) ρ

namespace ValuationSubringEquivPermToLexData
variable {r : Fin L} {x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F} {σ : Fin (G + 1) → Equiv.Perm (valuationSubringInProof (2 ^ h + B) β)}
  {a : Bd G (2 ^ h + B) → Fin (β + 1) → valuationSubringInProof_8 L h Kv → F} {ρ : Equiv.Perm (Bd G (2 ^ h + B))}
  (P : ValuationSubringEquivPermToLexData r x σ a ρ)
include P

lemma toLexIdentity {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE addLePow_96 c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((toLexEqElim _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩

lemma signTypeIdentity_6 {u i} (o : a u i (.inr none) = 1) : signType r (a u i) = signType r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.toLexIdentity o
  have lt : signType r (a (toLex (g, b)) i) < 2 ^ h := powStrictBound _
  rw [P.ha, P.ha]
  refine toLexIdentity_3 (P.hσ g) b i ⟨signType r (a (toLex (g, b)) i) + (B + 1), by omega⟩
    (fun k => e.trans_lt ((toLexIff_2 ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg normedFieldEqNorm (funext fun t => (toLexEqElim _ _ _ _ _ (by simp; omega)).trans ?_)).trans (kIdentity lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]

lemma order {p q : toLexInProof G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : signType r (a (ρ p.1) p.2) < signType r (a (ρ q.1) q.2) ∨
      signType r (a (ρ p.1) p.2) = signType r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.signTypeIdentity_6 a1, P.signTypeIdentity_6 a2, toLexIff_2]
  rcases (toLexIff_2 p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩

lemma srcStrictBound : ∃ src : Bd G (2 ^ h + B) → Fin (β + 1) → toLexInProof G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → signType r (a u i) = signType r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! constantCoeffEqAdd siImpl k using fun g b i => P.toLexIdentity (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, constantCoeffEqAdd u.1 u.2 i), siImpl u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => toLexIdentity_2 ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [toLexIff_2, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q : γ < γ'
  · exact .inl (.inl q)
  obtain rfl : γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((toLexIff_2 ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, toLexIff_2] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩

lemma gEqInl (p : toLexInProof G B β) : ∃ u : toLexInProof G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE addLePow_96 p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => toLexIdentity_2 ..))).symm⟩

theorem spec : (InrInlCondition (fun p : toLexInProof G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ InrInlCondition x.curry) ∧
    (InrInlCondition_2 (r.1 + 1 ≤ ·.1.1) x.curry → InrInlCondition_2 (r.1 ≤ ·.1.1) fun p : toLexInProof G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.srcStrictBound
  refine ⟨iffSrc_2 (fun p => s1 _ _) P.gEqInl, signTypeLeRflLe r (fun p => s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end ValuationSubringEquivPermToLexData

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory

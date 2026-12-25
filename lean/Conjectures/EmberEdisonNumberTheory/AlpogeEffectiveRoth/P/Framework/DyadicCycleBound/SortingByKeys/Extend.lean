module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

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

variable {ι κ A G Q J J' submoduleSubmonoidEnd powLtPowIffRight Kv : Type} {T s : ℕ}

lemma prodIdentityEq {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : PrImpl y' = PrImpl y := by
  refine (prodIdentity_6 (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def extendInProof_2 (e : J → J') (e' : submoduleSubmonoidEnd → powLtPowIffRight) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : submoduleSubmonoidEnd → powLtPowIffRight} {y y' : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F}
lemma extendIdentity_3 (he : e.Injective) (heImpl : e'.Injective) (j t) :
    extendInProof_2 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap heImpl).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma jIdentity_11 {j} (h : extendInProof_2 e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [extendInProof_2, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma extendIffInl (he : e.Injective) (heImpl : e'.Injective) (i j) :
    (∀ k, extendInProof_2 e e' y (e i, .inl (.inr k)) = extendInProof_2 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extendIdentity_3 he heImpl i (.inl (.inr k))).symm.trans ((h _).trans (extendIdentity_3 he heImpl j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (extendIdentity_3 he heImpl i (.inl (.inr t))).trans ((h _).trans (extendIdentity_3 he heImpl j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) i, extendInProof_2 e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma inrDetLog {f : (zMod T → ι → F) → submoduleInProof_3} {g : (zMod T → κ → F) → submoduleInProof_3} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, CompCondition (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : SubmoduleCardCondition_4 1 0 1 f g := by
  have z : CompCondition fun x : ι ⊕ Unit → F => x (.inr ()) := .existsArithmeticAbelianHeights _
  refine ⟨Unit, inferInstance, _, r, by simp, StarCastGtCondition.detLog (submoduleGt_2 z z z fun a _ _ => a = 0),
    fun x => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _, hr, fun x => ?_⟩
  refine (h x).trans ((sumIdentity_4 (0 : zMod T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prodIdentity]
  exact congrArg (· * _) (propextExactsEq (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype submoduleSubmonoidEnd] [Fintype powLtPowIffRight]

lemma embeddingNonemptyOfCardLe_2 (hJImpl : card J ≤ card J') (hK : card submoduleSubmonoidEnd ≤ card powLtPowIffRight) :
    SubmoduleCardCondition_4 1 0 1 (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Q) (J := J') (submoduleSubmonoidEnd := powLtPowIffRight) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJImpl
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine inrDetLog (fun x p => extendInProof_2 e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => extendGt _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (prodIdentityEq (y' := extendInProof_2 e e' fun o => x g (q, o)) e.injective (fun j => jIdentity_11) ?_ ?_ ?_).symm
  · exact fun j b => extendIdentity_3 e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => extendIdentity_3 e.injective e'.injective j (.inr k)
  · exact extendIffInl e.injective e'.injective

lemma embeddingNonemptyOfCardLe_4 (hJImpl : card J ≤ card J') :
    SubmoduleCardCondition_4 1 0 1 (submoduleInProof_93 (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) (submoduleInProof_93 (J := J') (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJImpl
  have he := e.injective
  have hi : Function.Injective (id : submoduleSubmonoidEnd → submoduleSubmonoidEnd) := Function.injective_id
  refine inrDetLog (fun x => extendInProof_2 e id fun o => x (.inl o)) (fun p => extendGt _ _ _) fun x => ?_
  refine (prodIdentityEq (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := jIdentity_11 a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => extendIdentity_3 he hi j.2 (.inl (.inl b))
  · exact fun j k => extendIdentity_3 he hi j.2 (.inr k)
  · exact fun i j => extendIffInl (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma prodGt_20 [Fintype A] [Fintype G] {f : (ι → F) → submoduleInProof_3} {g : (κ → F) → submoduleInProof_3} {L : (ι ⊕ A → F) → submoduleInProof_3}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : submoduleInProof_14 s L) (sg : ∀ x, SignTypeExactsCondition (L x)) (hr : ∀ n k, CompCondition (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    SubmoduleCardCondition_4 (card Q * s) 0 (card Q * card A) (fun x : zMod T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : zMod T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    StarCastGtCondition.detLog (submoduleGtProd fun q => submoduleGt_5 hL (res q)), fun x => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.inlMemInr fun _ => sg _,
    fun p => (hr _ _).supportEqAlgebraMap _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : zMod T → Q → (A → F) → submoduleInProof_3 := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sumIdentity_8 fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sumIdentity_8 (Ψ h)).symm.trans (sumIdentity_10 fun u => ∏ q, Ψ h q (u q)).symm

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition

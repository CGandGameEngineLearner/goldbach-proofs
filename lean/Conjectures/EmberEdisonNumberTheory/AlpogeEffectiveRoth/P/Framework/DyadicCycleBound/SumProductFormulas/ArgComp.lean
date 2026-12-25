module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Val
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ExistsLift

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
variable [V₀ : Val]
lemma submoduleEqMul (p q : Prop) : (adjoinEqTop (p ∧ q) : submoduleInProof_3) = adjoinEqTop p * adjoinEqTop q := (mulIdentity_11 ..).symm
lemma submoduleEqProd {J : Type} [Fintype J] (p : J → Prop) : (adjoinEqTop (∀ j, p j) : submoduleInProof_3) = ∏ j, adjoinEqTop (p j) := (prodIdentity ..).symm
lemma submoduleSubmoduleGt_5.sumEqCountP {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (adjoinEqTop (p b) : submoduleInProof_3) = adjoinEqTop q := by
  simp only [h, submoduleEqMul]
  rw [sum_eq_single a (fun b _ hb => by simp [adjoinEqTop, hb]) (by simp)]; simp [adjoinEqTop]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → submoduleInProof_3}
lemma submoduleSubmoduleGt_5.sumEqElim_5 {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → submoduleInProof_3) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace submoduleInProof_14
lemma mono (h : submoduleInProof_14 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : submoduleInProof_14 s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : submoduleInProof_14 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, CompCondition fun x => g x i) : submoduleInProof_14 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).intermediateFieldGt fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [MatrixOverCondition.evalIdentity_16]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : CompCondition f) (hg : CompCondition g) (hk : CompCondition k) (p : F → F → F → submoduleInProof_3)
    (hp : ∀ a b c, SignTypeExactsCondition (p a b c) := by submoduleInProof_697) : submoduleInProof_14 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [MatrixOverCondition.ev, hq]
lemma matrixEqAeval [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.SrcCompatAevalIffTgtData i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, CompCondition (g · k)) : submoduleInProof_14 1 fun x => DyadicCycleBound.mono i (ψ (g x)) := by
  obtain ⟨t, e, hvar, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [MatrixOverCondition.ev, hvar, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @submoduleInProof_14 V _ s Φ) : @submoduleInProof_14 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose uniformBounds_27 r e using fun c => MatrixOverCondition.exists_liftImpl h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), uniformBounds_27, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : SubmoduleValCondition s Φ) : submoduleInProof_14 s Φ := lift' (Val.valInProof_4 V₀) H
lemma ackMembership {f g k : (ι → F) → F} (hf : CompCondition f) (hg : CompCondition g) (hk : CompCondition k) (p : F → F → F → Prop) :
    submoduleInProof_14 1 fun x => adjoinEqTop (p (f x) (g x) (k x)) := val hf hg hk fun a b c => adjoinEqTop (p a b c)
lemma prodMemCard {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ j, submoduleInProof_14 (s j) (Φ j)) :
    submoduleInProof_14 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C i1Impl i3Impl arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : submoduleInProof_14 s Φ) (h' : submoduleInProof_14 s' Ψ) : submoduleInProof_14 (s + s') fun x => Φ x * Ψ x :=
  (prodMemCard (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma depGt {p q : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) (h' : submoduleInProof_14 s' fun x => adjoinEqTop (q x)) :
    submoduleInProof_14 (s + s') fun x => adjoinEqTop (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (submoduleEqMul _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, submoduleInProof_14 s fun x => adjoinEqTop (p j x)) :
    submoduleInProof_14 (Fintype.card J * s) fun x => adjoinEqTop (∀ j, p j x) := (prodMemCard h).mono (by simp) fun _ => (submoduleEqProd _).symm
lemma mprInProof {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) :
    submoduleInProof_14 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, submoduleSubmoduleGt_5.sumEqElim_5]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    submoduleInProof_14 (Fintype.card B + s) fun x => adjoinEqTop (q x) := h.mprInProof.mono le_rfl fun x => submoduleSubmoduleGt_5.sumEqCountP _ (e x)
end submoduleInProof_14

lemma submoduleSubmoduleGt_5.submoduleGt_7 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, CompCondition fun x => a x i) →
    (∀ i, CompCondition fun x => b x i) → CompCondition ci → CompCondition co →
    submoduleInProof_14 (5 * n + 1) fun x => adjoinEqTop (co x = 1 ↔ normedFieldEqNorm (a x) < normedFieldEqNorm (b x) ∨ normedFieldEqNorm (a x) = normedFieldEqNorm (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (submoduleInProof_14.ackMembership ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [sumIdentity]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, CompCondition fun x : ι ⊕ Bool → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
    refine (((submoduleInProof_14.ackMembership (v false) ((ha 0).supportEqAlgebraMap Sum.inl) ((hb 0).supportEqAlgebraMap Sum.inl) fun e p q => e = p + q).depGt
      (((submoduleInProof_14.ackMembership (v false) (v true) (hi.supportEqAlgebraMap Sum.inl) fun e c i => e = 0 → c = i).depGt
        (submoduleInProof_14.ackMembership (v false) (v true) ((hb 0).supportEqAlgebraMap Sum.inl) fun e c q => e = 1 → c = q)).depGt
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).supportEqAlgebraMap Sum.inl) (fun i => (hb _).supportEqAlgebraMap Sum.inl) (v true) (ho.supportEqAlgebraMap Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, normedFieldEqNorm c = (c 0).val + 2 * normedFieldEqNorm fun i => c i.succ := fun c => by
      simp only [sumIdentity, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (normedFieldEqNorm fun i => a x i.succ) = A, (normedFieldEqNorm fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have k2Impl : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, k2Impl]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma submoduleInProof_14.xLeExp_2 [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, CompCondition fun x => a x i) (hb : ∀ i, CompCondition fun x => b x i) (ha' : ∀ i, CompCondition fun x => a' x i)
    (hb' : ∀ i, CompCondition fun x => b' x i) : submoduleInProof_14 (5 * (n + n') + 3) fun x =>
      adjoinEqTop (normedFieldEqNorm (a x) * 2 ^ n' + normedFieldEqNorm (a' x) < normedFieldEqNorm (b x) * 2 ^ n' + normedFieldEqNorm (b' x)) := by
  refine (((submoduleSubmoduleGt_5.submoduleGt_7 n' (fun i => (ha' i).supportEqAlgebraMap Sum.inl) (fun i => (hb' i).supportEqAlgebraMap Sum.inl) (CompCondition.const 0)
    (CompCondition.existsArithmeticAbelianHeights (.inr ()))).depGt (submoduleSubmoduleGt_5.submoduleGt_7 n (fun i => (ha i).supportEqAlgebraMap Sum.inl) (fun i => (hb i).supportEqAlgebraMap Sum.inl)
    (CompCondition.existsArithmeticAbelianHeights (.inr ())) (CompCondition.const 1))).elim (fun x _ => Comp.adjoinEqTop (normedFieldEqNorm (a' x) < normedFieldEqNorm (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ normedFieldEqNorm (a' x) < normedFieldEqNorm (b' x)) ↔ u () = Comp.adjoinEqTop (normedFieldEqNorm (a' x) < normedFieldEqNorm (b' x)) :=
    ⟨fun h => by rw [← h, Comp.indepInProof_5], fun h => by rw [h]; simp [Comp.adjoinEqTop]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := powStrictBound (a' x); have := powStrictBound (b' x)
  rw [h]
  show normedFieldEqNorm (a x) < normedFieldEqNorm (b x) ∨ normedFieldEqNorm (a x) = normedFieldEqNorm (b x) ∧ normedFieldEqNorm (a' x) < normedFieldEqNorm (b' x) ↔ _
  rcases lt_trichotomy (normedFieldEqNorm (a x)) (normedFieldEqNorm (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma aIdentity_14 (a : F) : adjoinEqTop (a = 1) = a := Comp.indepInProof_5 a
lemma relGtElim : submoduleInProof_14 s Φ ↔ ∃ (A addSubgroupLam : Type) (_ : Fintype A) (_ : Fintype addSubgroupLam) (arg : addSubgroupLam → NumberFieldFinrankCondition_4 → ι ⊕ A)
    (rel : addSubgroupLam → MatrixOverCondition), card A ≤ s ∧ card addSubgroupLam ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma submoduleInProof_27 (h : submoduleInProof_14 s Φ) (hs : s ≤ s') : submoduleInProof_14 s' Φ := h.mono hs fun _ => rfl
lemma submoduleInProof_40 (h : submoduleInProof_14 s Φ) (e : ∀ x, Ψ x = Φ x) : submoduleInProof_14 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma submoduleGt_5 (h : submoduleInProof_14 s Φ) (r : ι → κ) : submoduleInProof_14 s fun x => Φ fun i => x (r i) := h.comp fun _ => CompCondition.existsArithmeticAbelianHeights _
lemma submoduleGt_2 {f g k : (ι → F) → F} (hf : CompCondition f) (hg : CompCondition g) (hk : CompCondition k) (p : F → F → F → Prop) :
    submoduleInProof_14 1 fun x => adjoinEqTop (p (f x) (g x) (k x)) := submoduleInProof_14.ackMembership hf hg hk p
lemma submoduleGtProd {J : Type} [Fintype J] {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ j, submoduleInProof_14 s (Φ j)) :
    submoduleInProof_14 (Fintype.card J * s) fun x => ∏ j, Φ j x := submoduleInProof_27 (submoduleInProof_14.prodMemCard h) (by simp)
lemma submoduleGt_3 {p q : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) (h' : submoduleInProof_14 s' fun x => adjoinEqTop (q x)) :
    submoduleInProof_14 (s + s') fun x => adjoinEqTop (p x ∧ q x) := submoduleInProof_14.depGt h h'
lemma submoduleGt {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, submoduleInProof_14 s fun x => adjoinEqTop (p j x)) :
    submoduleInProof_14 (Fintype.card J * s) fun x => adjoinEqTop (∀ j, p j x) := submoduleInProof_14.all h
lemma submoduleCard {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) :
    submoduleInProof_14 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.mprInProof
lemma submoduleGt_6 {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : submoduleInProof_14 (Fintype.card B + s) fun x => adjoinEqTop (q x) :=
  submoduleInProof_14.elim h f e

lemma submoduleInProof_4.use [Fintype κ] {g : (ι → F) → κ → F} (h : submoduleInProof_4 s g) {Φ : (ι ⊕ κ → F) → submoduleInProof_3} (h' : submoduleInProof_14 s' Φ) :
    submoduleInProof_14 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  submoduleInProof_40 (submoduleCard ((submoduleInProof_14.lift h).mul h')) fun x => (sumIdentity_4 (g x) fun b => Φ (Sum.elim x b)).symm

def finrankLeMinpoly {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def submoduleGtAct {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ finrankLeMinpoly S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma cardLtCardEquivFinLt (h : S j) : finrankLeMinpoly S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma iEqJ (h : S i) (h' : S j) (e : finrankLeMinpoly S i = finrankLeMinpoly S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → finrankLeMinpoly S i < finrankLeMinpoly S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma nIdentity_5 {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ finrankLeMinpoly S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => finrankLeMinpoly S j)
    (fun a ha => mem_range.2 (cardLtCardEquivFinLt (by simpa using ha)))
    (fun a b ha hb => iEqJ (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma difPosDifNegEq (h : S j) : submoduleGtAct S v (finrankLeMinpoly S j) = v j := by
  have : ∃ i, S i ∧ finrankLeMinpoly S i = finrankLeMinpoly S j := ⟨j, h, rfl⟩
  rw [submoduleGtAct, dif_pos this, iEqJ this.choose_spec.1 h this.choose_spec.2]
lemma valueEqZero_180 {n : ℕ} (h : #{j | S j} ≤ n) : submoduleGtAct S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := cardLtCardEquivFinLt a; omega
end

end
end ArithmeticProofFramework.DyadicCycleBound

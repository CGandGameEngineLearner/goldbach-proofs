module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty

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

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def SubmoduleCardCondition_10 (s a : ℕ) (f : (ι → F) → submoduleInProof_3) (g : (κ → F) → submoduleInProof_3) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → submoduleInProof_3) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ SubmoduleValCondition s L ∧
    (∀ x, SignTypeExactsCondition (L x)) ∧ (∀ k, CompCondition (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def InrInlCondition_7 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → submoduleInProof_3) : Prop :=
  SubmoduleCardCondition_10 s a (fun x : ι ⊕ μ → F => adjoinEqTop ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def evalEqZero (f : (ι → F) → submoduleInProof_3) (g : (κ → F) → submoduleInProof_3) (x : ι ⊕ κ → F) : submoduleInProof_3 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def existsCardValuationCondition (Q : Type) [Fintype Q] (f : (ι → F) → submoduleInProof_3) (x : Q × ι → F) : submoduleInProof_3 := ∏ q, f fun i => x (q, i)

lemma ownGt {f : (κ → F) → F} (hf : CompCondition f) {r : (ι → F) → κ → F} (hr : ∀ k, CompCondition (r · k)) :
    CompCondition fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace SubmoduleCardCondition_10
variable {f f' : (ι → F) → submoduleInProof_3} {g : (κ → F) → submoduleInProof_3} {g' : (κ' → F) → submoduleInProof_3}

lemma mono (H : SubmoduleCardCondition_10 s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : SubmoduleCardCondition_10 s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, submoduleInProof_27 p h1, o⟩

lemma congr (H : SubmoduleCardCondition_10 s a f g) (e : ∀ x, f' x = f x) : SubmoduleCardCondition_10 s a f' g := by rwa [funext e]

lemma subringLinearMap [IsEmpty κ] (H : SubmoduleValCondition s f) (hf : ∀ x, SignTypeExactsCondition (f x)) (hg : ∀ y, g y = 1) : SubmoduleCardCondition_10 s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, submoduleGt_5 H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : SubmoduleCardCondition_10 s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, CompCondition (ρ · i)) :
    SubmoduleCardCondition_10 s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, CompCondition fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).supportEqAlgebraMap Sum.inl, .existsArithmeticAbelianHeights _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => ownGt (l k) hl, fun x => e _⟩

lemma target (H : SubmoduleCardCondition_10 s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, CompCondition (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    SubmoduleCardCondition_10 s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => ownGt (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : SubmoduleCardCondition_10 s a f g) (H' : SubmoduleCardCondition_10 s' a' f' g') :
    SubmoduleCardCondition_10 (s + s') (a + a') (fun x => f x * f' x) (evalEqZero g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', leAddSelf, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (submoduleGt_5 p (Sum.map id .inl)).mul (submoduleGt_5 p' (Sum.map id .inr)),
    fun _ => (sg _).mul (leAddSelf _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).supportEqAlgebraMap _, (l' k).supportEqAlgebraMap _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [inlEqSum]
  simp only [e x, e' x, sum_mul_sum, e1, e2, evalEqZero, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma mprInProof [Fintype μ] {f : (ι ⊕ μ → F) → submoduleInProof_3} (H : SubmoduleCardCondition_10 s a f g) :
    SubmoduleCardCondition_10 s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    submoduleGt_5 p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).supportEqAlgebraMap _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [inlEqSum]
  simp only [e1, e]

lemma inlMemInr (Q : Type) [Fintype Q] (H : SubmoduleCardCondition_10 s a f g) : SubmoduleCardCondition_10 (card Q * s) (card Q * a) (existsCardValuationCondition Q f) (existsCardValuationCondition Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, submoduleGtProd fun q : Q => submoduleGt_5 p (Sum.map (q, ·) (q, ·)),
    fun _ => SignTypeExactsCondition.inlMemInr fun _ => sg _, fun k => (l k.2).supportEqAlgebraMap _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [existsCardValuationCondition, e, e1, ← prod_mul_distrib, ← sumIdentity_8, ← sumIdentity_10]

lemma prodGt_18 (T : ℕ) (H : SubmoduleCardCondition_10 s a f g) :
    SubmoduleCardCondition_4 s 0 a (fun x : zMod T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, StarCastGtCondition.detLog p, fun _ => SignTypeExactsCondition.inlMemInr fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sumIdentity_8]

lemma mvPolynomialEqAlgebraMap_3 (H : SubmoduleCardCondition_10 s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, CompCondition (ρ · i)) :
    SubmoduleCardCondition_10 (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : CompCondition fun x : ι' ⊕ Unit → F => x (.inr ()) := .existsArithmeticAbelianHeights _
  have Z : SubmoduleCardCondition_10 1 0 (fun x : ι' ⊕ Unit → F => adjoinEqTop (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    subringLinearMap (submoduleGt_2 v v v fun a _ _ => a = 0) (fun _ => SignTypeExactsCondition.adjoinEqTop _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).mprInProof.target (fun y k => y (.inr k)) (fun _ => .existsArithmeticAbelianHeights _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sumIdentity_4]

lemma elimInProof {realInProof_77 : Type} {g'' : (realInProof_77 → F) → submoduleInProof_3} (H : SubmoduleCardCondition_10 s a f (evalEqZero g (evalEqZero g' g''))) :
    SubmoduleCardCondition_10 s a f (evalEqZero (evalEqZero g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .existsArithmeticAbelianHeights _) fun _ => (mul_assoc ..).symm

lemma logGtRec {r : ℕ} (H : SubmoduleCardCondition_10 s a f (evalEqZero g (existsCardValuationCondition (Fin r) g))) : SubmoduleCardCondition_10 s a f (existsCardValuationCondition (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .existsArithmeticAbelianHeights _) fun y => by
    simp only [evalEqZero, existsCardValuationCondition, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end SubmoduleCardCondition_10

lemma InrInlCondition_7.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → submoduleInProof_3} {g : (κ → F) → submoduleInProof_3} {g' : (κ' → F) → submoduleInProof_3}
    (H : InrInlCondition_7 s a φ g) (H' : SubmoduleCardCondition_10 s' a' f g') :
    SubmoduleCardCondition_10 (s + s') (card μ + (a + a')) (fun x => f (φ x)) (evalEqZero g g') :=
  (SubmoduleCardCondition_10.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .existsArithmeticAbelianHeights _)).mprInProof.congr
    fun x => (sumIdentity_4 (φ x) f).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory

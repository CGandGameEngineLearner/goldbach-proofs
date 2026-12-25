module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.AddMonoidAlgebraFrame
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.Unfold
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.ValuationLeOne

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def adjoinEqTop (p : Prop) : K := if p then 1 else 0
lemma indepInProof_5 (p : Prop) [Decidable p] : (adjoinEqTop p : K) = if p then 1 else 0 := by
  unfold adjoinEqTop; congr
@[simp] lemma oneIdentity_4 : (adjoinEqTop True : K) = 1 := by simp [adjoinEqTop]
@[simp] lemma valueEqZero_75 : (adjoinEqTop False : K) = 0 := by simp [adjoinEqTop]
lemma mulIdentity_11 (p q : Prop) : (adjoinEqTop p * adjoinEqTop q : K) = adjoinEqTop (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma valueEqZero_9 {p : Prop} (h : ¬ p) : (adjoinEqTop p : K) = 0 := by simp [h]
lemma oneIdentity_2 {p : Prop} (h : p) : (adjoinEqTop p : K) = 1 := by simp [h]
lemma propextExactsEq {p q : Prop} (h : p ↔ q) : (adjoinEqTop p : K) = adjoinEqTop q := by rw [propext h]
lemma prodIdentityIndep {p : Prop} (h : (adjoinEqTop p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prodIdentity (p : X → Prop) : (∏ i, adjoinEqTop (p i) : K) = adjoinEqTop (∀ i, p i) := by
  simp only [indepInProof_5, prod_boole]; congr 1; simp
@[simp] lemma sumEqCountP (a : X) (f : X → K) : ∑ i, adjoinEqTop (a = i) * f i = f a := by simp [indepInProof_5]
@[simp] lemma sumIdentity_4 (a : X) (f : X → K) : ∑ i, adjoinEqTop (i = a) * f i = f a := by simp [indepInProof_5]
lemma sumIdentity_19 [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (adjoinEqTop (Q a) : K) = adjoinEqTop p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sumIdentity_8 {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma prodEqSum_2 {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma inlEqSum {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma rangeIdentity_6 {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, adjoinEqTop (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra hNeInProof
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (prodIdentityIndep (left_ne_zero_of_mul hNeInProof) y hy).symm
  · rw [propextExactsEq (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma sumEquivEquivGt {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sumIdentity_10 {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def SignTypeExactsCondition (w : K) : Prop := ∃ s : SignType, w = s
lemma SignTypeExactsCondition.adjoinEqTop (p : Prop) : SignTypeExactsCondition (adjoinEqTop p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma SignTypeExactsCondition.ackMembership : SignTypeExactsCondition (1 : K) := ⟨1, by simp⟩
lemma SignTypeExactsCondition.aevalIff : SignTypeExactsCondition (0 : K) := ⟨0, by simp⟩
lemma SignTypeExactsCondition.signTypeProdInduction : SignTypeExactsCondition (-1 : K) := ⟨-1, by simp⟩
lemma SignTypeExactsCondition.coe (s : SignType) : SignTypeExactsCondition (s : K) := ⟨s, rfl⟩
lemma SignTypeExactsCondition.mul {a b : K} (h : SignTypeExactsCondition a) (h' : SignTypeExactsCondition b) : SignTypeExactsCondition (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma SignTypeExactsCondition.inlMemInr {f : X → K} (h : ∀ i, SignTypeExactsCondition (f i)) : SignTypeExactsCondition (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => SignTypeExactsCondition.mul) SignTypeExactsCondition.ackMembership fun i _ => h i
lemma SignTypeExactsCondition.computableGt_2 {p : Prop} {_ : Decidable p} {a b : K} (h : SignTypeExactsCondition a) (h' : SignTypeExactsCondition b) : SignTypeExactsCondition (if p then a else b) := by
  split_ifs <;> assumption
macro "submoduleInProof_697" : tactic => `(tactic| (intros; repeat' first
  | exact SignTypeExactsCondition.adjoinEqTop _ | exact SignTypeExactsCondition.ackMembership | exact SignTypeExactsCondition.aevalIff | exact SignTypeExactsCondition.signTypeProdInduction | exact SignTypeExactsCondition.coe _ | assumption
  | apply SignTypeExactsCondition.computableGt_2 | apply SignTypeExactsCondition.mul))
end
end ArithmeticProofFramework.DyadicCycleBound

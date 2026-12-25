module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory

section equivFinInProof_7
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def existsMvPolynomialAeval (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma addEqEquivFin (w : I → ℕ) (i : I) :
    existsMvPolynomialAeval w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, existsMvPolynomialAeval, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma addBound_259 (h : Fintype.equivFin I i < Fintype.equivFin I i') : existsMvPolynomialAeval w i + w i ≤ existsMvPolynomialAeval w i' := by
  rw [addEqEquivFin, existsMvPolynomialAeval]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma addLeSum_2 (w : I → ℕ) (i : I) : existsMvPolynomialAeval w i + w i ≤ ∑ i, w i := by
  rw [addEqEquivFin]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma iIdentity_7 (hk : k < w i) (hk' : k' < w i') (h : existsMvPolynomialAeval w i + k = existsMvPolynomialAeval w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := addBound_259 (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := addBound_259 (w := w) e; omega

lemma addEqS (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ existsMvPolynomialAeval w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨existsMvPolynomialAeval w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (addLeSum_2 w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : existsMvPolynomialAeval w i + k = existsMvPolynomialAeval w i' + k' := congrArg Fin.val h
    obtain rfl := iIdentity_7 k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end equivFinInProof_7

variable {𝓦 : ZeroRelativeInequalityAtSubmodule} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def cardBound (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma cardBoundIdentity {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : cardBound en sl θ v (p, sl a) = θ a p := by
  simp only [cardBound, ite_eq_left h, hi.extend_apply]

lemma submoduleCompletionIdentity {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → submoduleInProof_3) : ∑ θ : S → P → 𝓦.W, Φ (cardBound en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, adjoinEqTop (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        adjoinEqTop (submoduleCompletion en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (cardBound (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← cardBoundIdentity (en := en) hi θ ⟨true, rfl⟩, h, cardBoundIdentity hi θ' ⟨true, rfl⟩]
  · by_contra hNeInProof
    have b1Impl := prodIdentityIndep (right_ne_zero_of_mul hNeInProof)
    have b2Impl := prodIdentityIndep (left_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [cardBoundIdentity hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(b1Impl p _ hQ.2).symm, rfl]
    · rw [b2Impl v (p, s) hQ, cardBound]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [oneIdentity_2, oneIdentity_2, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [cardBoundIdentity hi _ ⟨false, rfl⟩, cardBoundIdentity hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [cardBound]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def evalEqUniv (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma rowIdentity_6 {n : ℕ} (h : n < z) : (evalEqUniv z n : ℕ) = n := Nat.mod_eq_of_lt h

def submoduleInProof_188 (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → submoduleInProof_3) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : submoduleInProof_3 :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, evalEqUniv z (o + q.2))) else 1

lemma relativeInequalityAtSubmodule (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → submoduleInProof_3} (hA : ∀ v, 𝓦.RelativeInequalityAt _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.RelativeInequalityAt (Λ ⊕ P × Fin z) (submoduleInProof_188 eg A on o v) := by
  unfold submoduleInProof_188
  by_cases h : on
  · simpa only [h, ite_true] using ZeroRelativeInequalityAtSubmodule.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.coeffEqSupport 1 (.inr rfl)

lemma submoduleGt_27 (eg : V → E → P) (equivFinInProof_5 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → submoduleInProof_3) (hA : ∀ i v, 𝓦.RelativeInequalityAt _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (cardInProof_128 : M ≤ z) :
    RelativeInequalityAtElimCondition (card V * (card P * M + subgroupEquivEval on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => submoduleInProof_188 eg (A i) (on i) (existsMvPolynomialAeval wd i) v := by
  refine ⟨fun v i => relativeInequalityAtSubmodule eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (candLe fun i hi => ?_), fun x => ?_⟩
  · rw [sumIdentity_30]
    refine sum_le_card_nsmul _ _ _ fun p _ => (candLe fun s h => h.2).trans ?_
    simp [depIdentity_3, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => evalEqUniv z (existsMvPolynomialAeval wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have hAddIdentity_318 : ∀ a : Σ i : {i // on i}, Fin (m i), existsMvPolynomialAeval wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ addLeSum_2 wd a.1)
  have val : ∀ a, (sl a : ℕ) = existsMvPolynomialAeval wd a.1 + a.2 := fun a => rowIdentity_6 ((hAddIdentity_318 a).trans_le cardInProof_128)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (iIdentity_7 (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ hAddIdentity_318 a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := addEqS (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prodIdentity, id]
  rw [← submoduleCompletionIdentity hi hr fun y => ∏ v, ∏ i, submoduleInProof_188 eg (A i) (on i) (existsMvPolynomialAeval wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → submoduleInProof_3, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, submoduleInProof_188, ← prodEqSum_2]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (cardBoundIdentity hi θ (equivFinInProof_5 v e) ⟨i, k⟩).symm

lemma RelativeInequalityAtElimCondition.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → submoduleInProof_3} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → submoduleInProof_3} (h : RelativeInequalityAtElimCondition N en n g cl lv op) (supportLeLog : I → Prop) :
    RelativeInequalityAtElimCondition (N + card V * subgroupEquivEval supportLeLog) en n (fun x => adjoinEqTop (∀ i, ¬ supportLeLog i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => adjoinEqTop (¬ supportLeLog i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.coeffEqSupport _ (by by_cases h : supportLeLog i; exacts [.inl (valueEqZero_9 (not_not.2 h)), .inr (oneIdentity_2 h)])
  · simp only [inlIdentity_13, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => candLe fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => oneIdentity_2 h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prodIdentity,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction

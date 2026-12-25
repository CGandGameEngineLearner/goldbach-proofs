module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.RelativeInequalityAt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

def SubmoduleElimCondition_2 {ι κ : Type} (TwoFamGenSymData : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → submoduleInProof_3, SubmoduleValCondition s Φ ∧ ∀ x, TwoFamGenSymData x → ∀ b, Φ (Sum.elim x b) = adjoinEqTop (b = g x)

variable {ι κ μ : Type} {TwoFamGenSymData : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma submoduleInProof_4.on (h : submoduleInProof_4 s a) : SubmoduleElimCondition_2 TwoFamGenSymData s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma SubmoduleElimCondition_2.le {a' : (ι → F) → κ → F} (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (hs : s ≤ s') (e : ∀ x, TwoFamGenSymData x → a' x = a x) :
    SubmoduleElimCondition_2 TwoFamGenSymData s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, submoduleInProof_27 h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma SubmoduleElimCondition_2.ext (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) {Ψ : (κ ⊕ μ → F) → submoduleInProof_3} (h' : SubmoduleValCondition s' Ψ)
    (e : ∀ x, TwoFamGenSymData x → ∀ b, Ψ (Sum.elim (a x) b) = adjoinEqTop (b = g x)) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (submoduleGt_5 h1 (Sum.map id .inl)).mul (submoduleGt_5 h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, oneIdentity_2 rfl, one_mul]
    exact propextExactsEq (by simp [funext_iff, ← q])
  · rw [valueEqZero_9 q, zero_mul, valueEqZero_9 fun o => q (by rw [o]; rfl)]

lemma SubmoduleElimCondition_2.addGtElim (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) {f : (κ → F) → μ → F} (h' : submoduleInProof_4 s' f) (e : ∀ x, TwoFamGenSymData x → g x = f (a x)) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma SubmoduleElimCondition_2.proj [Fintype κ] [Fintype μ] (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (r : μ → κ) :
    SubmoduleElimCondition_2 TwoFamGenSymData (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, submoduleCard ((submoduleGt_5 h1 (Sum.map .inl id)).mul (submoduleGt_8 (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .existsArithmeticAbelianHeights _) fun _ => .existsArithmeticAbelianHeights _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sumIdentity_4, Sum.elim_inl, Sum.elim_inr]

lemma SubmoduleElimCondition_2.submoduleFrame_4 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : SubmoduleElimCondition_2 TwoFamGenSymData s a)
    (matrixInProof_58 : (κ → F) → Q → K → F) (detBound : (κ → F) → D → K → F) (vandermondeEqProd : (κ → F) → D → V → F)
    (lq : ∀ j k, CompCondition (matrixInProof_58 · j k)) (ld : ∀ j k, CompCondition (detBound · j k)) (lv : ∀ j k, CompCondition (vandermondeEqProd · j k))
    {key : Z → K → F} (hkeyImpl : key.Injective) (val : (ι → F) → Z → V → F) (isAlgebraicIff : (ι → F) → Q → Z)
    (cardIdentityEqZero : (ι → F) → D → Z) (e1 : ∀ x, TwoFamGenSymData x → ∀ j, matrixInProof_58 (a x) j = key (isAlgebraicIff x j))
    (e2 : ∀ x, TwoFamGenSymData x → ∀ j, detBound (a x) j = key (cardIdentityEqZero x j) ∧ vandermondeEqProd (a x) j = val x (cardIdentityEqZero x j))
    (e3Impl : ∀ x, TwoFamGenSymData x → ∀ j, ∃ d, cardIdentityEqZero x d = isAlgebraicIff x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (isAlgebraicIff x p.1) p.2 := by
  refine h.ext (submoduleInProof_27 (consMvPolynomial (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (matrixInProof_58 fun i => y (.inl i)) (detBound fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (vandermondeEqProd fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).supportEqAlgebraMap _, (ld j k).supportEqAlgebraMap _])
    (by rintro (j | j) k; exacts [.existsArithmeticAbelianHeights _, (lv j k).supportEqAlgebraMap _])) ?_) fun x hx b => propextExactsEq ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, hkeyImpl.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := e3Impl x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma SubmoduleElimCondition_2.evalDistinctElim [Fintype μ] (h : SubmoduleElimCondition_2 TwoFamGenSymData s g) (hG : submoduleInProof_4 s' fun x (_ : Unit) => adjoinEqTop (TwoFamGenSymData x)) :
    submoduleInProof_4 (1 + (s' + (10 * s + 10 * card μ))) fun x k => adjoinEqTop (TwoFamGenSymData x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : SubmoduleValCondition (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => adjoinEqTop ((fun k => y (.inl (.inr k))) = 0) :=
    submoduleGt_8 (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const _
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleInProof_4.use (hG.supportEqAlgebraMap (R := ι ⊕ μ) .inl)
    (submoduleIdentity_8 (.existsArithmeticAbelianHeights (.inr ())) (submoduleGt_5 h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, pIff]
  by_cases q : TwoFamGenSymData fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma submoduleInProof_4.submoduleGtAct_4 {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, CompCondition (act · j))
    (hJImpl : card J < 2 ^ w) : submoduleInProof_4 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => adjoinEqTop (wt (act x) ≤ n) := by
  have v : ∀ t, CompCondition fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  have hc : ∀ (p : J → Prop) t, normedFieldEqNorm (valuationLeOne w (addBound_2 p t)) = addBound_2 p t := fun p t => kIdentity ((card_le_univ _).trans_lt hJImpl)
  have hn : normedFieldEqNorm (valuationLeOne w (min n (card J))) = min n (card J) := kIdentity ((min_le_right ..).trans_lt hJImpl)
  have hw : ∀ x, wt (act x) ≤ n ↔ addBound_2 (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [addBoundIdentity, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGtAddBound (fun j => (ha j).supportEqAlgebraMap fun i => .inl (.inl i)) fun t k => v (t, k))
    (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 w (fun k => v (.last _, k)) (fun k => CompCondition.const (valuationLeOne w (min n (card J)) k))
      (CompCondition.const 1) (CompCondition.existsArithmeticAbelianHeights (.inl (.inr ()))))) (fun x p => valuationLeOne w (addBound_2 (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, iffAIdentity]
  refine ⟨fun h => ⟨funext fun p => congrFun (injectiveInProof ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma submoduleInProof_4.algebIdentity [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {lab : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    submoduleInProof_4 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      adjoinEqTop ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ LevelReduction.ValuationCondition σ lab fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let repEqZero := fun j : Fin k × Bool => {r // lab r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (repEqZero j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : submoduleInProof_4 (∑ j, 20 * (card (repEqZero j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      adjoinEqTop (wt (fun r : repEqZero j => x (e r)) ≤ σ) :=
    submoduleInProof_40 (submoduleInProof_14.prodMemCard fun j => submoduleGt_5 (submoduleInProof_4.submoduleGtAct_4 (w := w) σ (act := fun x (r : repEqZero j) => x (e r)) (fun _ => .existsArithmeticAbelianHeights _)
      (by have := Fintype.card_subtype_le fun r => lab r = some (i₀ + j.1, j.2); simp only [repEqZero]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prodIdentity, funext_iff]
  have h2 := submoduleInProof_4.submoduleGtAct_4 (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(CompCondition.existsArithmeticAbelianHeights _).map fun a => if ∃ r, e r = p then 0 else a, (CompCondition.existsArithmeticAbelianHeights _).map (· + 1)])
    (by simp; omega)
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleInProof_4.use (h1.supportEqAlgebraMap (R := ι ⊕ Unit) .inl)
    (submoduleGt_5 h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => propextExactsEq ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => propextExactsEq ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : repEqZero j => x (e r)) = logLeFinrank lab (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt logLeFinrank
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have b1Impl : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have b2Impl : ∀ p : Prop, (adjoinEqTop p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, b1Impl, b2Impl, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [logLeFinrank, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end ArithmeticProofFramework.DyadicCycleBound

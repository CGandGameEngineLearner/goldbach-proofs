module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.InlGt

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

namespace CompUnusedVariablesTheory_2
open LevelReduction
variable [Val] {ι J J' R submoduleSubmonoidEnd P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma submoduleGt_88 {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, submoduleInProof_14 (s j) fun x => adjoinEqTop (p j x)) :
    submoduleInProof_14 (∑ j, s j) fun x => adjoinEqTop (∀ j, p j x) := submoduleInProof_40 (submoduleInProof_14.prodMemCard h) fun _ => (prodIdentity _).symm

lemma sumGtProd_2 {s : J → ℕ} {Θ : J → (zMod T → ι → F) → submoduleInProof_3} (h : ∀ j, subalgebraInProof_7 (s j) (Θ j)) :
    subalgebraInProof_7 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, subalgebraInProof_7 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact submoduleArg (matrixInProof_12.loc (oneGt (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact submoduleArg (matrixInProof_12.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma submoduleGt_70 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, CompCondition (a · j)) (ho : CompCondition o) :
    submoduleInProof_14 (5 * card J + 1) fun x => adjoinEqTop (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine submoduleInProof_40 (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 (card J) (a := fun _ => 0) (fun _ => CompCondition.const _) (fun i => ha (e i)) (CompCondition.const 0) ho)
    fun x => propextExactsEq (iff_congr Iff.rfl ?_)
  have z : normedFieldEqNorm (0 : Fin (card J) → F) = 0 := by simp [sumIdentity]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, injectiveInProof.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases aIdentity_3 (a x (e i)) with h | h <;> simp [h]

lemma submoduleGt_94 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, CompCondition (a · j)) (ho : CompCondition o)
    (hJImpl : card J < 2 ^ w) : submoduleInProof_14 (1006 * (card J + w + 1)) fun x => adjoinEqTop (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine submoduleInProof_27 (submoduleGt_6 (B := Fin w) (submoduleGt_3 (submoduleGt_15 (fun j => (ha j).supportEqAlgebraMap Sum.inl) fun i => CompCondition.existsArithmeticAbelianHeights (.inr i))
    (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 w (fun i => CompCondition.const (valuationLeOne w (min σ (card J)) i)) (fun i => CompCondition.existsArithmeticAbelianHeights (.inr i)) (CompCondition.const 0)
      (ho.supportEqAlgebraMap Sum.inl))) (fun x => valuationLeOne w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    kIdentity ((min_le_right σ _).trans_lt hJImpl)]
  have e : normedFieldEqNorm u = wt (a x) ↔ u = valuationLeOne w (wt (a x)) := ⟨aIdentity_2, fun h => h ▸ kIdentity ((le x).trans_lt hJImpl)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : normedFieldEqNorm u = wt (a x) := h
  have := le x
  change min σ (card J) < normedFieldEqNorm u ↔ σ < wt (a x)
  omega

def toLinearMapToAddMonoidHom (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev ZModTailDistSigData (lab : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // lab r = some j}

variable {lab : R → Option (ℕ × Bool)}
lemma cardIdentity_16 (κ : R → F) (j) : logLeFinrank lab κ j = wt fun r : ZModTailDistSigData lab j => κ r := by
  rw [logLeFinrank, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma cardBound_171 : ∑ j : Fin k × Bool, card (ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma labEqJ (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, logLeFinrank lab κ j = 0) ∨ ∃ i : Fin k × Bool, toLinearMapToAddMonoidHom i₀ i = j := by
  by_cases h : ∃ r, lab r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [toLinearMapToAddMonoidHom]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma valuationConditionIffLab (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ ValuationCondition σ lab κ ↔ ∃ i : Fin k × Bool, σ < logLeFinrank lab κ (toLinearMapToAddMonoidHom i₀ i) := by
  simp only [ValuationCondition, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := labEqJ hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma labIff_3 (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := labEqJ hl j
  exacts [by simp [e], h i]

lemma distBoundLeN {σ₁ N : ℕ} (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) : distBound_5 (fun q => ¬ ValuationCondition σ₁ lab (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * distBound_5 (fun q => ¬ ValuationCondition σ₁ lab (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i) := by
        rw [distBound_5, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (valuationConditionIffLab hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma submoduleGtValuationCondition [Nonempty ι] (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, CompCondition (κ · r)) (ho : CompCondition o) :
    submoduleInProof_14 (3000 * (card R + (k + 1) * (w + 1))) fun x => adjoinEqTop (o x = 1 ↔ ¬ ValuationCondition σ lab (κ x)) := by
  refine submoduleInProof_27 (submoduleGt_6 (B := Fin k × Bool) (submoduleGt_3 (submoduleGt_88 fun i => submoduleGt_94 (σ := σ)
    (fun r : ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i) => (hκ r).supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (submoduleGt_70 (fun i => CompCondition.existsArithmeticAbelianHeights (.inr i)) (ho.supportEqAlgebraMap Sum.inl))) (fun x i => adjoinEqTop (σ < logLeFinrank lab (κ x) (toLinearMapToAddMonoidHom i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← cardIdentity_16, funext_iff, iffAIdentity, valuationConditionIffLab hl]
    exact and_congr_right fun h => by simp only [h]
  · have := cardBound_171 (lab := lab) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma labGt_3 {Q : Type} [Fintype Q] (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, CompCondition (κ · q r)) :
    subalgebraInProof_7 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : zMod T → ι → F =>
      adjoinEqTop (∀ j, ∑ q : zMod T × Q, logLeFinrank lab (κ (x q.1) q.2) j ≤ σ) := by
  refine submoduleArg (sumGtProd_2 fun i : Fin k × Bool => sumGt_7 (J := Q × ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (cardBound_171 (lab := lab) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prodIdentity, labIff_3 hl]
    simp only [cardIdentity_16, wt, card_filter, Fintype.sum_prod_type]

def encodeBound_2 (e : submoduleSubmonoidEnd ≃ Fin w) (n : ℕ) (t : submoduleSubmonoidEnd) : F := valuationLeOne w n (e t)
lemma encodeBoundIff (e : submoduleSubmonoidEnd ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : submoduleSubmonoidEnd → F) :
    t = encodeBound_2 e n ↔ normedFieldEqNorm (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, encodeBound_2] using kIdentity h, fun q => funext fun i => ?_⟩
  simpa [encodeBound_2] using congrFun (aIdentity_2 q) (e i)
lemma injectiveEncodeBound (e : submoduleSubmonoidEnd ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, encodeBound_2 e a = encodeBound_2 e b → a = b :=
  fun a ha b hb q => ((encodeBoundIff e (ha.trans_le h) _).1 rfl).symm.trans ((encodeBoundIff e (hb.trans_le h) _).1 q)

lemma elimGt_8 [Nonempty ι] [Fintype submoduleSubmonoidEnd] (e : submoduleSubmonoidEnd ≃ Fin w) (hJImpl : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ submoduleSubmonoidEnd → F} {c' : (ι → F) → J' → Bool ⊕ submoduleSubmonoidEnd → F} (hc : ∀ j t, CompCondition (c · j t))
    (hc' : ∀ j t, CompCondition (c' · j t)) :
    submoduleInProof_14 (10 * (card J + card J' + 1) * (w + 1)) fun x => adjoinEqTop (ElimCondInlCondition (encodeBound_2 e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, addBound_2 S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt hJImpl
  have v : ∀ t, CompCondition fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  refine (submoduleGt_13 (G := Fin (card J + 1)) (v := fun x g => addBound_2 (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        normedFieldEqNorm (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = encodeBound_2 e (equivFinInProof_3 j)) ∧
        (c' x j (.inl true) = 1 ↔ equivFinInProof_3 j < n (.last _)))
    (submoduleGtAddBound (fun j => (hc j _).supportEqAlgebraMap Sum.inl) fun t i => v (t, i))
    (submoduleInProof_40 (submoduleGt_3
      (submoduleGt fun j => submoduleGt_3 (submoduleGt_2 ((hc j (.inl false)).supportEqAlgebraMap Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (submoduleGt_8 (fun i => (hc j (.inr (e.symm i))).supportEqAlgebraMap Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (submoduleGt fun j => submoduleGt_3
        (submoduleGt_3 (submoduleGt_2 ((hc' j (.inl false)).supportEqAlgebraMap Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (submoduleGt_8 (fun t => (hc' j (.inr t)).supportEqAlgebraMap Sum.inl) fun t => .const (encodeBound_2 e (equivFinInProof_3 j) t)))
        (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 w (fun i => .const (valuationLeOne w (equivFinInProof_3 j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).supportEqAlgebraMap Sum.inl)))) fun x => ?_)).mono ?_ fun x => propextExactsEq ?_
  · simp only [injectiveInProof.eq_iff, zero_ne_one, and_false, or_false, kIdentity ((equivFinLtCard_2 _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, addBound_2 S (Fintype.equivFin J j).castSucc = finrankLeMinpoly S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, addBound_2 S (Fin.last (card J)) = distBound_5 S := addBoundIdentity
    have nonnegativeLtOne : ∀ (S : J → Prop) j, finrankLeMinpoly S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => encodeBoundIff e (nonnegativeLtOne S j) fun t => c x j (.inr t)]
    simp only [ElimCondInlCondition, funext_iff, elimCond_4, elimCond_3, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, aIdentity_14,
      and_true, iffAIdentity]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {recInl : (P ⊕ W₀ → F) → submoduleInProof_3} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma submoduleGt_21 [Nonempty ι] (h : SubmoduleValCondition s recInl) (ha : CompCondition a) (hp : ∀ i, CompCondition (p · i)) (hy : ∀ i, CompCondition (y · i)) :
    submoduleInProof_14 (10 * card W₀ + 10 * s) fun x => submoduleInProof_46 recInl (a x) (p x) (y x) :=
  submoduleIdentity_8 ha (submoduleGt_8 hy fun _ => .const 0) ((submoduleInProof_14.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma submoduleGt_32 [Nonempty ι] (h : SubmoduleValCondition s recInl) (ha : CompCondition a) (hp : ∀ i, CompCondition (p · i)) (hy : ∀ i, CompCondition (y · i)) :
    submoduleInProof_14 (10 * s + 10 * (card P + card W₀)) fun x => submoduleInProof_175 recInl (a x) (p x) (y x) :=
  submoduleIdentity_8 ha ((submoduleInProof_14.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (submoduleGt_3 (submoduleGt_8 hp fun _ => .const 0) (submoduleGt_8 hy fun _ => .const 0))

end CompUnusedVariablesTheory_2
end
end ArithmeticProofFramework.DyadicCycleBound

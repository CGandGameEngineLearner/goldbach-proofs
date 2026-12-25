module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def GateCondition (D j s : ℕ) (f : (ι → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  submoduleBinaryPolynomial s f ∧ ∀ a, CoeffSupportCondition j (j + 1) (f a) ∧ idealEqLog D (f a) ≤ 2 ^ (2 * s)

def ElimCondition_6 (g : (ι → submoduleInProof_6 l) → submoduleInProof_6 l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma ElimCondition_6.existsArithmeticAbelianHeights (i : ι) : ElimCondition_6 fun x : ι → submoduleInProof_6 l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma ElimCondition_6.opt (o : Option κ) (r : κ → ι) : ElimCondition_6 fun x : ι → submoduleInProof_6 l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma submoduleGtSum_5 {J : Type} [Fintype J] {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ c, submoduleInProof_14 s (Φ c)) :
    submoduleInProof_14 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hSubmoduleGtSubmoduleCard := submoduleGt_5 (submoduleCard_4 J fun b => adjoinEqTop (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := submoduleGtProd fun c => actOutMatrix _ _ _ _ (CompCondition.existsArithmeticAbelianHeights (Sum.inr c : ι ⊕ J)) (submoduleGt_5 (h c) Sum.inl)
  refine submoduleInProof_40 (submoduleCard (hSubmoduleGtSubmoduleCard.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra hNeInProof
    simpa [hNeInProof] using congrFun e c
  · exact mul_eq_zero_of_left (valueEqZero_9 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [oneIdentity_2 ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace GateCondition
variable {f g : (ι → submoduleInProof_6 l) → submoduleInProof_3}

lemma mono (h : GateCondition D j s f) (hs : s ≤ s') : GateCondition D j s' f :=
  ⟨submoduleInProof_27 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : GateCondition D j s f) (e : ∀ a, g a = f a) : GateCondition D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : GateCondition D j s f) {t : (κ → submoduleInProof_6 l) → ι → submoduleInProof_6 l} (ht : ∀ i, ElimCondition_6 (t · i)) :
    GateCondition D j s fun x => f (t x) := by
  refine ⟨submoduleInProof_14.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact CompCondition.const 0
  | some k => exact CompCondition.existsArithmeticAbelianHeights (k, q.2)

lemma inlMemInr {J : Type} [Fintype J] {f : J → (ι → submoduleInProof_6 l) → submoduleInProof_3} (h : ∀ c, GateCondition D j s (f c)) :
    GateCondition D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨submoduleGtProd fun c => (h c).1, fun a => ⟨CoeffSupportCondition.inlMemInr fun c _ => ((h c).2 a).1, (prodBound ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => valueNonneg ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma sumLePow_20 {J : Type} [Fintype J] {w : J → submoduleInProof_3} {n : ℕ} (hJImpl : card J ≤ 2 ^ n)
    (h : ∀ c, idealEqLog D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : idealEqLog D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (sumBound_2 ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast hJImpl
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma mprInProof {B : Type} [Fintype B] {f : (ι ⊕ B → submoduleInProof_6 l) → submoduleInProof_3} (h : GateCondition D j s f) :
    GateCondition D j (card B * 2 ^ l + s) fun x => ∑ b : B → submoduleInProof_6 l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨CoeffSupportCondition.mprInProof fun b _ => (h.2 _).1,
    sumLePow_20 (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleCard (B := B × zMod l) (submoduleGt_5 h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (zMod l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → submoduleInProof_6 l) → submoduleInProof_3} (h : ∀ c, GateCondition D j s (f c)) :
    GateCondition D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨submoduleGtSum_5 fun c => (h c).1, fun a => ⟨CoeffSupportCondition.mprInProof fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact sumLePow_20 Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    GateCondition D j (card J * 2 ^ l) fun x : ι → submoduleInProof_6 l => adjoinEqTop (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(SignTypeExactsCondition.adjoinEqTop _).epImpl, (oneBound_3 _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleGt fun c => submoduleGt fun p : zMod l => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (a c, p)) (CompCondition.existsArithmeticAbelianHeights (b c, p))
    (CompCondition.existsArithmeticAbelianHeights (a c, p)) fun u v _ => u = v) (by simp)) fun x => propextExactsEq ?_
  simp only [funext_iff]

end GateCondition

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction

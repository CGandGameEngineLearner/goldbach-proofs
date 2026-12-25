module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.EvalDistinctEqComapSubmodule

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

namespace mvPowerSeries_6

def SubmoduleParSubalgebraMatrixBindData (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => condInProof_2 v b = condInProof_2 v' b
def MaskCondition {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', SubmoduleParSubalgebraMatrixBindData ch v v' → d v e = d v' e

structure MaskedFourVertexModel (St E intermediateFieldInProof_6 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → intermediateFieldInProof_6 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace MaskedFourVertexModel
variable {St subgroupInProof_42 E intermediateFieldInProof_6 Y Bl subalgebraInProof_5 ι : Type} [Fintype E] [Fintype Bl] [Fintype intermediateFieldInProof_6] (S : MaskedFourVertexModel St E intermediateFieldInProof_6 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : submoduleInProof_3 :=
  ∑ d : Fin 4 → E → F, adjoinEqTop (MaskCondition (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def IsAlgebraicSubringCondition (Q : intermediateFieldInProof_6 → ℕ → Prop) (st : Bl → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def matrixNeNatAbs [Fintype St] (i : ℕ) (Q : intermediateFieldInProof_6 → ℕ → Prop) (x : Bl → Fin 4 → Y → F) : submoduleInProof_3 :=
  ∑ st : Bl → St, adjoinEqTop (S.IsAlgebraicSubringCondition Q st) * ∏ b, S.term i (st b) (x b)
def maskSubmodule (st : Bl → St) (ch : Option Bool) (p : Bl × E) : F := S.mask (st p.1) ch p.2
def trdegEqCardinal (i : ℕ) (v : Fin 4) (st : Bl → St) (x : Bl → Y → F) (d : Bl × E → F) : submoduleInProof_3 :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma maskSubmoduleEqMask (st : Bl → St) (ch) : wt (S.maskSubmodule st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma termMaskSubmodule (i : ℕ) (st : Bl → St) (x : Bl → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → Bl × E → F, adjoinEqTop (MaskCondition (S.maskSubmodule st) d) * ∏ v, S.trdegEqCardinal i v st (x · v) (d v) := by
  simp only [term, ← sumIdentity_8]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prodIdentity, prod_comm]
  refine congrArg₂ _ (propextExactsEq ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def encodeBound_2 (enc : St → subgroupInProof_42) (dec : subgroupInProof_42 → St) : MaskedFourVertexModel subgroupInProof_42 E intermediateFieldInProof_6 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma encodeBoundIdentity [Fintype St] [Fintype subgroupInProof_42] {enc : St → subgroupInProof_42} {dec : subgroupInProof_42 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : Bl → Fin 4 → Y → F) : (S.encodeBound_2 enc dec).matrixNeNatAbs i Q x = S.matrixNeNatAbs i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, encodeBound_2, hb, monoEqZero]
  · simp only [IsAlgebraicSubringCondition, term, encodeBound_2, h, if_true]

def signType_3 (S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y) (v : Fin 4) (y : subalgebraInProof_5 ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure IntermediateFieldValMaskMaskData (S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, SubmoduleMonoCondition V i (evalDistinctEqComapSubmodule fun c => S.mask c ch)
  flag : SubmoduleMonoCondition V i (evalDistinctEqComapSubmodule S.flag)
  τ : ∀ v, SubmoduleMonoCondition V i (S.signType_3 v)

lemma finrankEqValuationIdentity [Fintype subalgebraInProof_5] [Fintype Y] (S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y) {a R : ℕ} (h1 : card subalgebraInProof_5 + card intermediateFieldInProof_6 ≤ a)
    (h2 : card subalgebraInProof_5 + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.SrcCompatAevalIffTgtData i φ → S.IntermediateFieldValMaskMaskData V i := by
  obtain ⟨φ, k1Impl, k2Impl⟩ := existsCardIntermediateField (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, evalDistinctEqComapSubmodule fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, evalDistinctEqComapSubmodule S.flag⟩) fun v => ⟨_, S.signType_3 v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (subalgebraInProof_5 ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (subalgebraInProof_5 ⊕ intermediateFieldInProof_6) ≤ a)
      · exact (by simpa using h2 : card (subalgebraInProof_5 ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (valueEqZero_251 _ y)).trans_le (by simp)
      · exact (congrArg abs (valueEqZero_251 _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, k1Impl, fun V i h => ⟨fun ch => k2Impl V i h (.inl ch), k2Impl V i h (.inr (.inl ())),
    fun v => k2Impl V i h (.inr (.inr v))⟩⟩

section maskInProof
variable [V : Val] {S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → Bl → subalgebraInProof_5 → F}

lemma submoduleGt_22 (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) (Q : intermediateFieldInProof_6 → ℕ → Prop) :
    submoduleInProof_14 (5000 * (card intermediateFieldInProof_6 + 1) * (card Bl + 1)) fun x => adjoinEqTop (S.IsAlgebraicSubringCondition Q (cd x)) := by
  refine submoduleInProof_27 (submoduleGtElim hS.flag hc (submoduleGt fun k : intermediateFieldInProof_6 => submoduleGt_17 (a := fun x b => x (.inr (b, k)))
    (fun b => CompCondition.existsArithmeticAbelianHeights _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card Bl * card intermediateFieldInProof_6)]

lemma submoduleGt_34 (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) (v : Fin 4) {y : (ι → F) → Bl → Y → F}
    (hy : ∀ b k, CompCondition (y · b k)) {d : (ι → F) → Bl × E → F} (hd : ∀ p, CompCondition (d · p)) :
    submoduleInProof_14 (card Bl) fun x => S.trdegEqCardinal i v (cd x) (y x) (d x) :=
  submoduleInProof_27 (submoduleGtProd fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma submoduleGtMaskSubmodule (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) {d : (ι → F) → Fin 4 → Bl × E → F}
    (hd : ∀ v p, CompCondition (d · v p)) : submoduleInProof_14 (3 * card Bl + 51 * card (Bl × E)) fun x => adjoinEqTop (MaskCondition (S.maskSubmodule (cd x)) (d x)) := by
  have := submoduleGt fun ch : Option Bool => submoduleGtElim (hS.mask ch) hc (submoduleGt fun p : Bl × E =>
    submoduleGt fun v : Fin 4 => submoduleGt fun v' : Fin 4 => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inr p)) ((hd v p).supportEqAlgebraMap Sum.inl)
      ((hd v' p).supportEqAlgebraMap Sum.inl) fun m a b => m = 1 → SubmoduleParSubalgebraMatrixBindData ch v v' → a = b)
  refine submoduleInProof_40 (submoduleInProof_27 this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => propextExactsEq ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma submoduleGt_23 [Fintype subalgebraInProof_5] (hS : S.IntermediateFieldValMaskMaskData V i) (Q : intermediateFieldInProof_6 → ℕ → Prop) {y : (ι → F) → Bl → Fin 4 → Y → F}
    (hy : ∀ b v k, CompCondition (y · b v k)) : submoduleInProof_14 (card (Bl × subalgebraInProof_5) + 5000 * (card intermediateFieldInProof_6 + 2) * (card Bl + 1) + 55 * card (Bl × E))
      fun x => S.matrixNeNatAbs i Q (y x) := by
  let A := (ι ⊕ Bl × subalgebraInProof_5) ⊕ Fin 4 × Bl × E
  have h1 : submoduleInProof_14 _ fun x : A → F => adjoinEqTop (MaskCondition (S.maskSubmodule fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.trdegEqCardinal i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (submoduleGtMaskSubmodule hS (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ _ => CompCondition.existsArithmeticAbelianHeights _).mul (submoduleGtProd fun v => submoduleGt_34 hS (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) v
      (fun b k => (hy b v k).supportEqAlgebraMap fun j => (.inl (.inl j) : A)) fun _ => CompCondition.existsArithmeticAbelianHeights _)
  have h2 := submoduleCard ((submoduleGt_22 (ι := ι ⊕ Bl × subalgebraInProof_5) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) Q).mul
    (submoduleCard h1))
  refine submoduleInProof_40 (submoduleInProof_27 h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [matrixNeNatAbs, termMaskSubmodule, Sum.elim_inl, Sum.elim_inr]
    rw [← sumIdentity_10]
    refine sum_congr rfl fun c _ => ?_
    rw [← sumIdentity_10 (A := Fin 4)]
end maskInProof
end MaskedFourVertexModel
end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.ArithmeticAction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace submoduleMatrix_23
variable (C : submoduleMatrix_23 π)
def fderivIdentityInl (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev InlCondition := {p : J × Bool // ¬ C.toPArithmeticAction p.2 p.1}
lemma iffExtIffConjIdentity (p : J × Bool) : C.fderivIdentityInl p = p ↔ C.σ p.2 p.1 = p.1 := by simp [fderivIdentityInl, Prod.ext_iff]
lemma pIdentity_14 (p : J × Bool) : C.fderivIdentityInl (C.fderivIdentityInl p) = p := by simp [fderivIdentityInl, C.inv]
lemma conjIdentity (p : J × Bool) : C.fderivIdentityInl (C.fderivIdentityInl p) = p ∧ (C.fderivIdentityInl p = p → ¬ C.toPArithmeticAction p.2 p.1) ∧
    (C.fderivIdentityInl p ≠ p → (¬ C.toPArithmeticAction (C.fderivIdentityInl p).2 (C.fderivIdentityInl p).1 ↔ ¬ ¬ C.toPArithmeticAction p.2 p.1)) :=
  ⟨C.pIdentity_14 p, fun h t => C.yDistinct t ((C.iffExtIffConjIdentity p).1 h), fun h => not_congr (C.iffAevalIffYDistinct (mt (C.iffExtIffConjIdentity p).2 h))⟩
def rep (p : J × Bool) : C.InlCondition :=
  if h : C.toPArithmeticAction p.2 p.1 then ⟨C.fderivIdentityInl p, fun t => (C.iffAevalIffYDistinct (C.yDistinct h)).1 t h⟩ else ⟨p, h⟩
lemma repEqR (r : C.InlCondition) : C.rep r.1 = r := dif_neg r.2
lemma repIdentity_7 (p : J × Bool) : C.rep (C.fderivIdentityInl p) = C.rep p := by
  have := C.conjIdentity p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma repIdentity_11 (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.fderivIdentityInl p := by
  unfold rep; split_ifs <;> simp

lemma iccEqRange {V : Type} [Fintype V] (G : (J × Bool → V) → submoduleInProof_3) :
    ∑ m : J × Bool → V, adjoinEqTop (∀ p, m p = m (C.fderivIdentityInl p)) * G m = ∑ μ : C.InlCondition → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.InlCondition → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.repEqR] using congrFun e r
  · refine mul_eq_zero_of_left (valueEqZero_9 fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.repIdentity_11 p with t | t <;> simp only [t, ← e]
  · rw [oneIdentity_2 fun p => by simp only [C.repIdentity_7], one_mul]
end submoduleMatrix_23

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (submoduleInProof_75 R w ⊕ Bool × L → F) → submoduleInProof_3) (c : J → Option (Bool × Fin τ) → F)

def inlGt (x : J × Bool × L → F) (y : (J × submoduleInProof_25 R) × BtImpl R τ w → F) : submoduleInProof_3 :=
  ∏ j, argInProof_2 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def matrixInProof_73 (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def submoduleMatrix_23.idealInProof (C : submoduleMatrix_23 π) (m : J × Bool → submoduleInProof_75 R w → F) : (J × submoduleInProof_25 R) × BtImpl R τ w → F :=
  cardLeN e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def submoduleMatrix_23.mvPolynomialEqAeval (C : submoduleMatrix_23 π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : submoduleInProof_75 R w → F) : submoduleInProof_3 :=
  if C.fderivIdentityInl r = r then adjoinEqTop (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.fderivIdentityInl r) r)))

def ElimCondition_5 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma inrEqZero_8 (h2 : ElimCondition_5 A) {g g' m x} (h : existsNumberFieldMvPolynomial A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [existsNumberFieldMvPolynomial, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (aIdentity_3 _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (prodIdentityIndep h).1 (.inr (j, i))]

lemma submoduleConditionIff (hk : card J ≤ 2 ^ k) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (y : (J × submoduleInProof_25 R) × BtImpl R τ w → F)
    (m : J → Bool × submoduleInProof_75 R w → F) : (∀ j, SubmoduleCondition_50 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = cardLeN e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.condIdentity hk _ _)] using (C.lab C.a).2 rfl (π⁻¹ j)
  · simp [submoduleMatrix_23.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem centerInvariant (hk : card J ≤ 2 ^ k) (h2 : ElimCondition_5 A) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (x y) :
    inlGt e₁ e₂ e₃ A c x y * PrImpl y = ∑ v, ∑ m : J × Bool → submoduleInProof_75 R w → F, adjoinEqTop (∀ p, m p = m (C.fderivIdentityInl p)) *
      (adjoinEqTop (y = C.idealInProof e₁ e₂ e₃ c m) *
        ∏ p, existsNumberFieldMvPolynomial A (adjoinEqTop (C.toPArithmeticAction p.2 p.1)) (adjoinEqTop (C.toPArithmeticAction p.2 (C.σ p.2 p.1))) (m p) (matrixInProof_73 x v p)) := by
  simp only [inlGt, argInProof_2, ← sumIdentity_8, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sumIdentity_10]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, existsIdealMvPolynomial, prod_mul_distrib, prodIdentity] at n
    have ok := prodIdentityIndep n.1.1
    obtain rfl : y = cardLeN e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact uIdentity_7 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (sumEquivEquivGt _).trans (sum_congr rfl fun m _ => ?_)
  simp only [existsIdealMvPolynomial, prod_mul_distrib, prodIdentity, Sum.elim_inl, Sum.elim_inr, submoduleConditionIff e₁ e₂ e₃ hk h C, C.condIdentity_2 hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change PrImpl y * (adjoinEqTop (y = C.idealInProof e₁ e₂ e₃ c m) * ∏ j, ∏ s, existsNumberFieldMvPolynomial A _ _ (m (j, s)) (matrixInProof_73 x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := prodIdentityIndep (left_ne_zero_of_mul z)
  refine (inlIdentityRecEq e₁ e₂ e₃ hk h C _ fun s y j i t => inrEqZero_8 h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (propextExactsEq ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma repEqInlCondition (C : submoduleMatrix_23 π) (μ : C.InlCondition → submoduleInProof_75 R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, existsNumberFieldMvPolynomial A (adjoinEqTop (C.toPArithmeticAction p.2 p.1)) (adjoinEqTop (C.toPArithmeticAction p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.InlCondition, C.mvPolynomialEqAeval A X r (μ r) := by
  rw [prod_pair C.conjIdentity]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.repIdentity_7, C.repEqR, submoduleMatrix_23.mvPolynomialEqAeval]
  by_cases n : C.fderivIdentityInl r = r
  · simp [existsNumberFieldMvPolynomial, n, (C.iffExtIffConjIdentity _).1 n, r.2, funext_iff (α := L)]
  · have := (C.iffAevalIffYDistinct (mt (C.iffExtIffConjIdentity _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [existsNumberFieldMvPolynomial, submoduleMatrix_23.fderivIdentityInl, r.2, this, mul_comm]

theorem idealGtRep (hk : card J ≤ 2 ^ k) (h2 : ElimCondition_5 A) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (x)
    (G : ((J × submoduleInProof_25 R) × BtImpl R τ w → F) → submoduleInProof_3) : ∑ y, G y * (inlGt e₁ e₂ e₃ A c x y * PrImpl y) =
      ∑ v, ∑ μ : C.InlCondition → submoduleInProof_75 R w → F, G (C.idealInProof e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.InlCondition, C.mvPolynomialEqAeval A (matrixInProof_73 x v) r (μ r) := by
  simp only [centerInvariant e₁ e₂ e₃ hk h2 h C, C.iccEqRange, repEqInlCondition, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sumIdentity_4]

lemma idealIdentity_22 (hk : card J ≤ 2 ^ k) (h2 : ElimCondition_5 A) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) {x y}
    (n : inlGt e₁ e₂ e₃ A c x y * PrImpl y ≠ 0) :
    ∃ m : J × Bool → submoduleInProof_75 R w → F, (∀ p, m p = m (C.fderivIdentityInl p)) ∧ y = C.idealInProof e₁ e₂ e₃ c m := by
  rw [centerInvariant e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prodIdentityIndep (left_ne_zero_of_mul n), prodIdentityIndep (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma submoduleEqMatrix_4 (C : submoduleMatrix_23 π) (x : J × Bool × L → F) :
    (adjoinEqTop (∀ y i, x (y, false, i) = x (π y, true, i)) : submoduleInProof_3) =
      ∑ v, adjoinEqTop (∀ p i, matrixInProof_73 x v p (false, i) = matrixInProof_73 x v (C.fderivIdentityInl p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, matrixInProof_73, submoduleMatrix_23.fderivIdentityInl, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sumIdentity_19 (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl

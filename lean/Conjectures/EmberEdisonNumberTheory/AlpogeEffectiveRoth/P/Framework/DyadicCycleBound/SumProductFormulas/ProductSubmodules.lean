module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CutOutInWeight

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def SubmoduleConditionCondition_28 (c : S → C) (v : S → submoduleInProof_3) (n : A → C) (v' : A → submoduleInProof_3) : Prop :=
  ∀ k, ∑ s, adjoinEqTop (c s = k) * v s = ∑ a, adjoinEqTop (n a = k) * v' a

namespace SubmoduleConditionCondition_28
variable {c : S → C} {v : S → submoduleInProof_3} {n : A → C} {v' : A → submoduleInProof_3}

private lemma pairEqExpBound (G : C → submoduleInProof_3) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, adjoinEqTop (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [valueEqZero_9 hk.symm, zero_mul, mul_zero], oneIdentity_2 rfl,
    one_mul]

lemma expBound (h : SubmoduleConditionCondition_28 c v n v') (G : C → submoduleInProof_3) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [pairEqExpBound G (T := univ.image c ∪ univ.image n) (by simp),
    pairEqExpBound G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma productSubmodules {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → submoduleInProof_3} {n : J → A → C}
    {v' : J → A → submoduleInProof_3} (h : ∀ j, SubmoduleConditionCondition_28 (c j) (v j) (n j) (v' j)) :
    SubmoduleConditionCondition_28 (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prodIdentity, ← prod_mul_distrib]
  rw [sumIdentity_8 fun j s => adjoinEqTop (c j s = k j) * v j s, sumIdentity_8 fun j a => adjoinEqTop (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end SubmoduleConditionCondition_28
end

def submoduleCondition_18 {U : Type} [Fintype U] (st : U → addMonoidAlgebra) (c : Bool) : ℕ := #{v | st v = some c}

def SubmoduleCondition_53 (D i : ℕ) (p : AddMonoidAlgebraData) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : submoduleInProof_3) (w' : A → submoduleInProof_3)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → submoduleInProof_3) (I : Y → U → Prop) (g : Y → U → addMonoidAlgebra → submoduleInProof_3),
    (∀ y, CoeffSupportCondition 0 i (L y)) ∧ ∑ y, idealEqLog D (L y) ≤ 2 ^ m ∧ (∀ y v, ConstVarSaturationData D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, adjoinEqTop (I y v) ∧
    ∀ G : (Bool → ℕ) → submoduleInProof_3, ∑ y, L y * ∑ st : U → addMonoidAlgebra, G (submoduleCondition_18 st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma cardFilterSumCompGt (e : U' ≃ U) (st : U → addMonoidAlgebra) : submoduleCondition_18 (fun v => st (e v)) = submoduleCondition_18 st := by
  funext c
  simp only [submoduleCondition_18, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma elimIdentity_46 (st : U → addMonoidAlgebra) : submoduleCondition_18 (Sum.elim st fun _ : U' => none) = submoduleCondition_18 st := by
  funext c
  simp only [submoduleCondition_18, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma sumIdentity_431 (st : J × U → addMonoidAlgebra) : submoduleCondition_18 st = ∑ j, submoduleCondition_18 fun v => st (j, v) := by
  funext c
  simp only [submoduleCondition_18, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma sumProdTypeMulSumEq (L : Y → submoduleInProof_3) (g : Y → U → addMonoidAlgebra → submoduleInProof_3) (G : (Bool → ℕ) → submoduleInProof_3) :
    ∑ y, L y * ∑ st : U → addMonoidAlgebra, G (submoduleCondition_18 st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → addMonoidAlgebra), G (submoduleCondition_18 t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace SubmoduleCondition_53
variable {D i u m m' : ℕ} {p : AddMonoidAlgebraData} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : submoduleInProof_3} {w' : A → submoduleInProof_3} {n : A → Bool → ℕ}

lemma rename (h : SubmoduleCondition_53 D i p U m w w' n) (e : U' ≃ U) : SubmoduleCondition_53 D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => adjoinEqTop (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← cardFilterSumCompGt e, ← e.prod_comp]
    simp

lemma mvPolynomialIdentity_6 (h : SubmoduleCondition_53 D i p U m w w' n) (U' : Type) [Fintype U'] : SubmoduleCondition_53 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => adjoinEqTop (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, ConstVarSaturationData.sumSmallGt p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [inlEqSum]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prodIdentity, ← funext_iff, ← mul_assoc,
      mul_comm _ (adjoinEqTop _)]
    simp only [mul_assoc]
    rw [sumIdentity_4 (fun _ => none) fun st' : U' → addMonoidAlgebra => G (submoduleCondition_18 (Sum.elim st st')) * ∏ v, g y v (st v),
      elimIdentity_46]

lemma fin (h : SubmoduleCondition_53 D i p U m w w' n) (hu : card U ≤ u) : SubmoduleCondition_53 D i p (Fin u) m w w' n :=
  (h.mvPolynomialIdentity_6 (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma inlMemInr {w : J → submoduleInProof_3} {w' : J → A → submoduleInProof_3} {n : J → A → Bool → ℕ} (h : ∀ j, SubmoduleCondition_53 D i p U m (w j) (w' j) (n j)) :
    SubmoduleCondition_53 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => CoeffSupportCondition.inlMemInr fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, idealEqLog D (L j (y j)) := sum_le_sum fun y _ => prodBound _ _
      _ = ∏ j, ∑ y, idealEqLog D (L j y) := sumIdentity_8 fun j y => idealEqLog D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => valueNonneg _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sumIdentity_8, prod_mul_distrib, Fintype.prod_prod_type]
  · have hSubmoduleConditionGt j : SubmoduleConditionCondition_28 (fun t : Y j × (U → addMonoidAlgebra) => submoduleCondition_18 t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (sumProdTypeMulSumEq (L j) (g j) fun c => adjoinEqTop (c = k)).symm.trans (hG j fun c => adjoinEqTop (c = k))
    rw [← (SubmoduleConditionCondition_28.productSubmodules hSubmoduleConditionGt).expBound fun k => G (∑ j, k j), sumProdTypeMulSumEq]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, sumIdentity_431 t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma comapAlgebraMap {w : B → submoduleInProof_3} {w' : B → A → submoduleInProof_3} {n : B → A → Bool → ℕ} (h : ∀ b, SubmoduleCondition_53 D i p U m (w b) (w' b) (n b))
    (M : B → submoduleInProof_3) (he : ∀ b, CoeffSupportCondition 0 i (M b)) (hM : ∑ b, idealEqLog D (M b) ≤ 2 ^ m') :
    SubmoduleCondition_53 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, idealEqLog D (M y.1) * idealEqLog D (L y.1 y.2) := sum_le_sum fun y _ => mulLeCard
      _ = ∑ b, idealEqLog D (M b) * ∑ y, idealEqLog D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, idealEqLog D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (valueNonneg _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end SubmoduleCondition_53

end
end ArithmeticProofFramework.DyadicCycleBound

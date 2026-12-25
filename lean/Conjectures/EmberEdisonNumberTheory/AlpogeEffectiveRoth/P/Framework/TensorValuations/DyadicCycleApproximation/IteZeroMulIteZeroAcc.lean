module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.SignTypeAcc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory

variable {Q X A B : Type}

def mvPolynomialLeCard [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def topBound_3 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => mvPolynomialLeCard 0 1 2 3
  | false => mvPolynomialLeCard 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem integralInProof_25 (a b c d : Fin 4) : Integral (mvPolynomialLeCard (Q := Q) a b c d) := fun x => by
  unfold mvPolynomialLeCard
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem polynomialInProof_67 [Nonempty Q] (F : TensorValuation (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (labelledTensor (mvPolynomialLeCard (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : ProtectedCondition (mvPolynomialLeCard (Q := Q) a b c d) (tensorKroneckerProduct (equalityTensor (A := Q) {a, b}) (equalityTensor (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), equalityTensor {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [equalityTensor, h]
    refine ⟨MaxCondition.sub' (fun _ x => (x, x)) fun x => ?_, MaxCondition.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [mvPolynomialLeCard, tensorKroneckerProduct, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (neIffArbitrary _) (neIffArbitrary _), F.logCard_4, F.logCard_4, add_mul]
  rfl

theorem topBoundNeIff [Nonempty Q] {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) :
    MemExpCondition O (mvPolynomialLeCard (Q := Q) 0 2 1 3) (sumMemSubmodule (topBound_3 (Q := Q))) := by
  have hNeInProof : topBound_3 (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [topBound_3, mvPolynomialLeCard]⟩
  refine MemExpCondition.expBound_12 (Integral.sumMemSubmodule fun i => by cases i <;> exact integralInProof_25 _ _ _ _)
    ((MaxCondition.subInProof_44 _ true).finrankBound.lamNeZero hNeInProof) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have differentiableOnEqExp := Real.log_natCast_nonneg (Fintype.card Q)
  rw [polynomialInProof_67 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.isEmptyOrNonemptyFinrankBoundLe _ id true)
    rw [topBound_3, polynomialInProof_67 F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.isEmptyOrNonemptyFinrankBoundLe _ id false)
    rw [topBound_3, polynomialInProof_67 F ![true, false, false, true] (by decide)]
    gcongr

end

theorem integralGt_2 {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    applyTensorMaps A (tensorPower l (sumMemSubmodule T)) =
      ∑ ω : Fin l → ι, applyTensorMaps (fun v x y => A v x fun k => ⟨ω k, y k⟩) (integralInProof fun k => T (ω k)) := by
  have h : tensorPower l (sumMemSubmodule T) = ∑ ω : Fin l → ι, integralInProof fun k => sigmaInProof_3 T (ω k) := funext fun z => by
    simp only [tensorPower, integralInProof, sumIdentity_60, Finset.sum_apply, Fintype.prod_sum]
  rw [h, sumIdentity_29]
  refine sum_congr rfl fun ω _ => ?_
  rw [sumIdentityGt (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [integralInProof, diteEqLeftGt]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => rangeMembership_3 (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  mvPolynomialLeCard 0 1 2 3 (fun v => (z v).1) * mvPolynomialLeCard 0 3 1 2 fun v => (z v).2

theorem sumProdTypeProdUnivFour [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : cardInProof_7 (X := fun _ => X) T ring x = signType_2 (fun v x i k => T v x (i, k)) x := by
  rw [cardInProof_7, sumIdentity_57 _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [signType_2, Fintype.sum_prod_type, Fin.prod_univ_four, ring, mvPolynomialLeCard]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, mvPolynomialLeCard, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem integralInProof_21 (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    integralInProof (X := fun _ _ => Q) (fun k => topBound_3 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      mvPolynomialLeCard a b c d y = ∏ k, mvPolynomialLeCard a b c d fun v => y v k := fun a b c d y => by
    simp only [mvPolynomialLeCard, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [integralInProof, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem existsIntegralTopBound (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, SignTypeCondition_2 (L * l) f ∧ ∀ x,
      cardInProof_7 (X := fun _ => X) T (integralInProof (X := fun _ _ => Q) fun k => topBound_3 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨signType_2 fun v x i k => T v x (e.symm (i, k)), embeddingNonemptyOfCardLe_3 _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← sumProdTypeProdUnivFour fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [integralInProof_21, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem topBoundAcc (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : SignTypeCardCondition θ acc J (tensorPower l (mvPolynomialLeCard (Q := Q) 0 2 1 3)) (tensorPower l (sumMemSubmodule (topBound_3 (Q := Q))))) :
    CardAccCondition_2 (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf hvalImpl using fun (j : Fin J) (ω : Fin l → Bool) =>
    existsIntegralTopBound hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : tensorPower l (mvPolynomialLeCard (Q := Q) 0 2 1 3) x = mvPolynomialGtBit x := by
    simp only [tensorPower, mvPolynomialLeCard, mvPolynomialGtBit, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, cardInProof_7 (T j) (tensorPower l (sumMemSubmodule (topBound_3 (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [cardInProof_7, integralGt_2, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => hvalImpl j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory

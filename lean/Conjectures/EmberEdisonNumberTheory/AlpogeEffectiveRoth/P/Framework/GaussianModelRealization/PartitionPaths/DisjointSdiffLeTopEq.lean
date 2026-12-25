module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimActCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.NegMulLogHright

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ElimCondition

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem valuePos_22 {p : A → Prop} {a : A} (h : p a) : 0 < ContinuousDifferentiableCondition.degreeOfEqMinpoly p := by
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem valuePosLt (f : A → α) (a : A) : 0 < ContinuousDifferentiableCondition.degreeOfEqMinpoly fun u => f u = f a := valuePos_22 (a := a) rfl

private theorem mulIdentity_783 (p : A → Prop) (q : B → Prop) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun z : A × B => p z.1 ∧ q z.2) = ContinuousDifferentiableCondition.degreeOfEqMinpoly p * ContinuousDifferentiableCondition.degreeOfEqMinpoly q := by
  classical
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem addIdentity_364 [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    ContinuousDifferentiableCondition.H (fun z : A × B => (f z.1, g z.2)) = ContinuousDifferentiableCondition.H f + ContinuousDifferentiableCondition.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hptImpl : ∀ z : A × B, -Real.log (ContinuousDifferentiableCondition.degreeOfEqMinpoly fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (ContinuousDifferentiableCondition.degreeOfEqMinpoly fun a => f a = f z.1) + -Real.log (ContinuousDifferentiableCondition.degreeOfEqMinpoly fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [mulIdentity_783 (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (valuePosLt f _).ne' (valuePosLt g _).ne', neg_add]
  rw [ContinuousDifferentiableCondition.logIdentity_25, ContinuousDifferentiableCondition.logIdentity_25 f, ContinuousDifferentiableCondition.logIdentity_25 g]
  simp only [hptImpl, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem cardCastPosEq {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : ContinuousDifferentiableCondition.H f ≤ ContinuousDifferentiableCondition.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (ContinuousDifferentiableCondition.degreeOfEqMinpoly fun u => f u = f b) ≤ ContinuousDifferentiableCondition.degreeOfEqMinpoly fun u => g u = g b := fun b => by
    unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (ContinuousDifferentiableCondition.degreeOfEqMinpoly fun u => g u = g b) ≤ -Real.log (ContinuousDifferentiableCondition.degreeOfEqMinpoly fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (valuePosLt f b) (hpr b))
  rw [ContinuousDifferentiableCondition.logIdentity_25, ContinuousDifferentiableCondition.logIdentity_25, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (valuePosLt g a') (valuePosLt f a') (neg_injective heq)
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have hsetImpl := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [hsetImpl]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' : SamplePartition N}

theorem valuationBoundGt (I : Finset N) (ω : SampleSpace N) : coordinatePartition I (extendByZero I fun n => ω n) ω :=
  valuationBoundIff.2 fun n hn => by simp [extendByZero, hn]

theorem sizeGtQuotient (I : Finset N) (Y : SamplePartition N) :
    partitionEntropy I Y = ContinuousDifferentiableCondition.H fun a : (n : I) → Fin (CoordinateAlphabet.size (n : N)) => Quotient.mk Y (extendByZero I a) := by
  rw [partitionEntropy, ContinuousDifferentiableCondition.logIdentity_25, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem quotientSoundLe (I : Finset N) (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := by
  rw [sizeGtQuotient, sizeGtQuotient]
  exact ContinuousDifferentiableCondition.leAntisymmLe fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem topEqZero_2 (I : Finset N) : partitionEntropy I (⊤ : SamplePartition N) = 0 := by
  rw [partitionEntropy]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem yIdentity_13 (hY : Y.IsSupportedOn I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') : Y = Y' := by
  rw [sizeGtQuotient, sizeGtQuotient] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (valuationBoundGt I a)
  have hb := hY (valuationBoundGt I b)
  have key := cardCastPosEq (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem unionEqAdd_2 (hd : Disjoint I I') (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I') :
    partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (CoordinateAlphabet.size n)) hd
  have left : ∀ z, Y (extendByZero (I ∪ I') (e z)) (extendByZero I z.1) := fun z => hY (valuationBoundIff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [extendByZero, extendByZero, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (extendByZero (I ∪ I') (e z)) (extendByZero I' z.2) := fun z => hY' (valuationBoundIff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [extendByZero, extendByZero, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [sizeGtQuotient, sizeGtQuotient, sizeGtQuotient, ← addIdentity_364, ← ContinuousDifferentiableCondition.unfoldCardCongrEq e]
  refine ContinuousDifferentiableCondition.leAntisymmUnfoldEq fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem disjointSdiffLeTopEq (h : I ⊆ I') (hY : Y.IsSupportedOn I) : partitionEntropy I' Y = partitionEntropy I Y := by
  have := unionEqAdd_2 (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, topEqZero_2, add_zero] at this

end ArithmeticProofFramework.DisjointUnusedSectionVarsTheory

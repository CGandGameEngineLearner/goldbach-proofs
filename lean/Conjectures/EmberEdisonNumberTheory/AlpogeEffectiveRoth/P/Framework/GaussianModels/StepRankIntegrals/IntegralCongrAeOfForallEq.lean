module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.FromColsIntervalIntegrableConst

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 FromColsISupSumTheory
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem diteEqLeftOfFintypeGt {N : Type} [CoordinateAlphabet N] [DecidableEq N] (F : PartitionPath N → M.F) (s : FilteredColumnSystem N ρ κ) :
    integratedColumnRank F s = jd s.v (fun i => F (s.x i)) s.β := by
  rw [integratedColumnRank, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v)
include hm hvImpl
theorem integrableInProof_2 (y : κ → M.F) (β : κ → ℝ) : Integrable (stepCard v y β) :=
  stepIdentity_12 hm hvImpl y β ▸ L2Filtration.integrableGtStep_5 _
theorem natAbsIdentity_12 (y : κ → M.F) (β : κ → ℝ) : jd v y β = jd v (fun i => (y i).shift (β i)) 0 := by
  rw [stepIdentityEq_2 hm hvImpl, stepIdentityEq_2 hm hvImpl]
  congr 1
  ext1
  funext b
  simp only [stepIdentity_14, L2Filtration.natAbsEqStep, Pi.zero_apply, sub_zero]
private theorem subLeDist_38 (y y' : κ → M.F) (β : κ → ℝ) : jd v y β - jd v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => RealValuedLattice.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    L2Filtration.integrableGtRel_2 ((y i).shift (β i)) ((y' i).shift (β i))
  calc jd v y β - jd v y' β = ∫ b, (stepCard v y β b - stepCard v y' β b) :=
        (integral_sub (integrableInProof_2 hm hvImpl y β) (integrableInProof_2 hm hvImpl y' β)).symm
    _ ≤ ∫ b, ∑ i, RealValuedLattice.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrableInProof_2 hm hvImpl y β).sub (integrableInProof_2 hm hvImpl y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (subLeRel v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← L2Filtration.distIdentity_17 (y i) (y' i) (β i)]
        exact L2Filtration.relLeDist_3 (L := M.Sub Unit) hm ((y i).shift (β i)) ((y' i).shift (β i))
theorem subLeDist_8 (y y' : κ → M.F) (β : κ → ℝ) : |jd v y β - jd v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨subLeDist_38 hm hvImpl y y' β, by simpa only [dist_comm] using subLeDist_38 hm hvImpl y' y β⟩
theorem mulIdentity_317 (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * jd v y β := by
  rw [stepIdentityEq_2 hm hvImpl, stepIdentityEq_2 hm hvImpl, mulIdentity_310, L2Filtration.mulIdentity_2]
theorem convexOnUniv (y : κ → M.F) : ConvexOn ℝ Set.univ (jd v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := L2Filtration.measureIdentityIntegralMonoAeLe
    (stepBoundInProof_20 hvImpl y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, L2Filtration.mulIdentity_2, ← stepIdentityEq_2 hm, ← stepIdentityEq_2 hm, ← stepIdentityEq_2 hm] at le
end

theorem maxIdentity_9 (hm : M.mass = 1) (y y' : M.F) (ϑ : ℝ) :
    jd (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂ L2Filtration.jointRankMeasure y y' := by
  have hvImpl : GaussianRealCondition (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have submoduleSystemEqU : ∀ U : M.Sub Unit, SubmoduleSystem.Sub.columnImage (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (SubmoduleSystem.Sub.matrixEqS U)
  have measurableGtENNReal : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [stepIdentityEq_2 hm hvImpl, L2Filtration.firstMoment, L2Filtration.measureExtOfIciEq _ (μ := (L2Filtration.jointRankMeasure y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map measurableGtENNReal.aemeasurable (by fun_prop)]
  have step : (subInProof_98 hvImpl (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (stepIdentity_14 hvImpl _ _ b).trans ?_
    simp only [columnSpan, submoduleSystemEqU, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := L2Filtration.jointRankMeasure y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, L2Filtration.jointRankMeasure_Ici_prod_Ici, L2Filtration.measureEqStep_2,
    L2Filtration.measureEqStep_3] at union
  rw [map_measureReal_apply measurableGtENNReal measurableSet_Ici, pre, step]
  rw [sup_comm (y'.step (b - ϑ)) (y.step b)]
  linarith only [union, RealValuedLattice.val_sup_add_val_inf (y.step b) (y'.step (b - ϑ))]
theorem matrixEqSum_3 [DecidableEq ρ] (hm : M.mass = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    jd (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).firstMoment + β j) := by
  have e : ∀ j, (y j).firstMoment + β j = ((y j).shift (β j)).firstMoment := fun j => by
    rw [L2Filtration.natAbsEqAdd, show totalRank (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [L2Filtration.stepIdentity_7]
  rw [← integral_finsetSum _ fun j _ => L2Filtration.integrableGtStep_5 _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, matrixEqSum_8, Finset.sum_sub_distrib, show totalRank (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem tendstoGtElim {I : Type*} (l : Filter I) {A : Type} (M : I → FiniteMassSubmoduleSystem.{u} K) (hM : ∀ i, (M i).mass = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteMassSubmoduleSystem.{u} K) (hN : N.mass = 1) (z : A → N.F) (sumLeMul : ∀ a b, (z a).rankMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      GaussianRealCondition v → Tendsto (fun i => jd v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (jd v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subInProof_78 (y i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subInProof_78 z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : FiniteMassSubmoduleSystem.{u} K} (x : A → P.F), FiniteMassSubmoduleSystem.rank (columnSpan v fun k => (a k).elim ⊤ (subInProof_78 x)) =
      stepInProof_6 v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [stepInProof_6]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, subInProof_78, L2Filtration.stepEqBot]
  simp only [read]
  refine tendstoGt_15 (fun i => antitoneStep _ _ _) (antitoneStep _ _ _)
    (continuousAtStep _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, L2Filtration.stepEqBot, hc.le]
    · exact L2Filtration.continuousAtGtStep _ (by simpa [a', hk] using sumLeMul _ _)
  · simp only [fun i => stepEqCard (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      stepEqCard hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (matrixFromCols_2 v)).sub (h _ a' _ (matrixFromCols_2 v))).const_sub _

section Laws
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {M : FiniteMassSubmoduleSystem.{u} ℚ} (hm : M.mass = 1) (Q : PartitionPath N → Prop)
  (F : PartitionPath N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem elimIdentity_76 {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (b : ℝ) : stepCard t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      stepCard s.v (fun i => F (s.x i)) s.β b + stepCard s'.v (fun i => F (s'.x i)) s'.β b +
        (FiniteMassSubmoduleSystem.rank (columnSpan t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (F (s.x i)).step (b - s.β i)) +
            FiniteMassSubmoduleSystem.rank (columnSpan s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [stepCard, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem addIdentity_88 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) :
    integratedColumnRank F (s.directSum s') = integratedColumnRank F s + integratedColumnRank F s' := by
  rw [diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt, jd, jd, jd,
    ← integral_add (integrableInProof_2 hm h.2 _ _) (integrableInProof_2 hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (elimIdentity_76 F _ s s' b).trans ?_)
  rw [show (s.directSum s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, matrixEqInl_3]
  simp
theorem cardMatrixLe {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (s' : FilteredColumnSystem N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.IsAdmissible Q)
    (h' : s'.IsAdmissible Q) (e : p * p' = 1) (e' : p' * p = 1) (hvImpl : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integratedColumnRank F s' ≤ integratedColumnRank F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt]
  refine integral_mono (integrableInProof_2 hm h'.2 _ _) (integrableInProof_2 hm h.2 _ _) fun b => ?_
  rw [stepCard, stepCard, card, hvImpl, Matrix.mul_assoc, ← mulIdentity_349]
  refine sub_le_sub_right ((subBound_3 _ _).trans (powLePowLeftSuccLeSuccLe (mulBoundInProof_94 _ _ fun i i' hNeInProof => ?_))) _
  rw [(hq i i' hNeInProof).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' hNeInProof).2 b)
theorem addIdentityIntegralAddLe {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FilteredColumnSystem N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem N ρ' κ') (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) (h'' : (s.blockUpperTriangular w s').IsAdmissible Q) :
    integratedColumnRank F (s.directSum s') ≤ integratedColumnRank F (s.blockUpperTriangular w s') := by
  rw [addIdentity_88 hm Q F s s' h h', diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt, jd, jd, jd,
    ← integral_add (integrableInProof_2 hm h.2 _ _) (integrableInProof_2 hm h'.2 _ _)]
  refine integral_mono ((integrableInProof_2 hm h.2 _ _).add (integrableInProof_2 hm h'.2 _ _))
    (integrableInProof_2 hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (elimIdentity_76 F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (inlLeMatrix s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem addEqCard_2 [DecidableEq ρ] (s : FilteredColumnSystem N ρ κ) (c : ℝ) (h : s.IsAdmissible Q) :
    integratedColumnRank F (s.withShifts fun i => s.β i + c) = integratedColumnRank F s + Fintype.card ρ * c := by
  have hvImpl : GaussianRealCondition s.v := h.2
  rw [diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt, stepIdentityEq_2 hm hvImpl, mul_comm, ← subEqCard_3 hm, ← L2Filtration.natAbsEqAdd, ← addEqNatAbs]
  exact stepIdentityEq_2 hm hvImpl _ _
theorem integralCongrAeOfForallEq_2 [DecidableEq κ] (s : FilteredColumnSystem N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integratedColumnRank F (s.scaleAndShiftColumn i q 0) = integratedColumnRank F s := by
  rw [diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, columnSpan, FilteredColumnSystem.scaleAndShiftColumn, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using matrixEqMul_24 (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end ArithmeticProofFramework

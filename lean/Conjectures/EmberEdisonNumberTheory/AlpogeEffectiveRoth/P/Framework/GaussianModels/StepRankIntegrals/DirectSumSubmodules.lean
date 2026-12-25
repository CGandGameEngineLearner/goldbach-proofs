module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.AlgebraMapIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubalgebraIsFractionRingCondition
set_option warn.classDefReducibility false
universe u

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convexOnIci (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.normLeN S) :=
  SubalgebraIsFractionRingCondition.convexOnIci hS ho
private theorem IsPure.relEqENNReal_26 (h : T.IsPure S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.localRank S) :=
  (relIdentity_17 h hφ).trans (relEqENNReal_6 h hφ)
private theorem valueNonneg_36 (S : T.Sub ι) : 0 ≤ T.localRank S := ENNReal.toReal_nonneg
private theorem matrixZModTendstoNhdsUnique (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ} (h : ∀ φ, 0 ≤ φ → T.normLeN S φ = φ * r) :
    T.IsPure S := by
  have hr : matrixZMod T S = r := tendsto_nhds_unique (tendstoGtAtTop_43 hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le : T.scale t S ≤ S ⊓ T.scale t (T.o.pow ι) := le_inf (T.scale_le t ht S hS) ((monotoneInProof t hS hSSIdentityMem).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.rel_inf, relEqENNReal_23 hS ho ht, ← eNNRealIdentity_3 ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
theorem mulIdentity_63 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.IsPure S ↔ ∀ φ, 0 ≤ φ → T.normLeN S φ = φ * T.localRank S :=
  ⟨fun h φ hφ => by rw [normLeN, h.relEqENNReal_26 hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (valueNonneg_36 S))],
    matrixZModTendstoNhdsUnique hS ho⟩
theorem cardIdentity_5 : T.IsPure (T.o.pow ι) ∧ T.localRank (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨hSSIdentityMem, le_rfl, fun t ht => inf_eq_right.2 (T.scale_le t ht _ hSSIdentityMem)⟩, by
    rw [localRank, relEqENNReal_13 zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
theorem subEqZero_3 : T.IsPure (⊥ : T.Sub ι) ∧ T.localRank (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, subEqBot_4]⟩, by
    rw [localRank, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]⟩
theorem IsPure.degreeOfLeN (h : T.IsPure S) (h' : T.IsPure S') : T.IsPure (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [infMemHSEq t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
theorem IsPure.comapSubmodule_2 (h : T.IsPure S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.IsPure B) :
    T.IsPure (S ⊓ B.comap g) := by
  refine ⟨T.inf_comap_mem_C g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.scale t (T.o.pow ι) ≤ (T.scale t (T.o.pow κ)).comap g := by
    rw [← SubmoduleSystem.Sub.comapSubmoduleIff, ← mapMatrixEqUnits t g hSSIdentityMem]
    exact (monotoneInProof t (T.map_mem_C g _ hSSIdentityMem) hSSIdentityMem).2 (monoIdentityLe g le_rfl)
  rw [comapSubmoduleIdentity_8 t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, SubmoduleSystem.Sub.comapSubmoduleIdentity_3, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
theorem IsPure.directSumSubmodules (h : T.IsPure S) {B : T.Sub κ} (hB : T.IsPure B) :
    T.IsPure (S.directSum B) ∧ T.localRank (S.directSum B) = T.localRank S + T.localRank B := by
  have e : ∀ t, T.scale t (T.o.pow (ι ⊕ κ)) = (T.scale t (T.o.pow ι)).directSum (T.scale t (T.o.pow κ)) := fun t => by
    rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_7 t hSSIdentityMem hSSIdentityMem]
  refine ⟨⟨T.directSum_mem_C S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity_2]
    exact SubmoduleSystem.Sub.directSumSubmodulesBound h.2.1 hB.2.1
  · rw [e, SubmoduleSystem.Sub.directSumSubmodulesIdentity_3, h.2.2 t ht, hB.2.2 t ht, directSumSubmodulesIdentity_7 t h.1 hB.1]
  · rw [localRank, e, T.relIdentity_13, ENNReal.toReal_add (relDistinct_2 h.2.1 zero_le_one)
      (relDistinct_2 hB.2.1 zero_le_one), localRank, localRank]
private theorem IsPure.relEqENNReal_47 (h : T.IsPure S) (h' : T.IsPure S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.subInProof φ S') = ENNReal.ofReal (φ * (T.localRank S - T.localRank S')) := by
  have e := relIdentity_18 le φ
  rw [h.relEqENNReal_26 hφ, h'.relEqENNReal_26 hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (valueNonneg_36 S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem IsPure.sIdentity_3 (h : T.IsPure S) (h' : T.IsPure S') (le : S ≤ S') (e : T.localRank S' ≤ T.localRank S) : S = S' :=
  le_antisymm le <| sBound h'.1 h.1 fun φ => T.strict <| by
    rw [h'.relEqENNReal_47 h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
theorem IsPure.relEqENNReal (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * T.localRank S) := relEqENNReal_6 h ht
theorem IsPure.relLeENNReal_2 (h : T.IsPure S) (h' : T.IsPure S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.subInProof φ S') ≤ ENNReal.ofReal (φ * (T.localRank S - T.localRank (S ⊓ S'))) :=
  (T.relBound S (sup_le_sup_right inf_le_right _)).trans_eq (h.relEqENNReal_47 (h.degreeOfLeN h') inf_le_left hφ)

private theorem rangeGeInrBound (hS : S ∈ T.C ι) :
    T.SubSubConditionCondition (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.scale (-t) S) (T.inrBound S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.inrBound S) (T.subInProof φ (T.o.pow ι ⊓ T.scale (-t) S))) atTop (𝓝 0) :=
  rangeGtRel_2 (fun _ => (T.C ι).inf_mem hSSIdentityMem (T.scale_mem_C _ S hS))
    (fun _ _ h => inf_le_inf_left _ (subAddCancelSubNonnegLe (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) hSSIdentityMem fun _ => inf_le_left
private theorem relIdentity_65 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.inrBound S) (T.scale φ (T.o.pow ι)) = T.rel S (T.scale φ S) := by
  have lim := ((rangeGeInrBound hS).2 φ).add ((tendstoGtAtTop_47 hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, subringIdentity_4 hS]
  exact relIdentity_18 ((rangeGeInrBound hS).1.2.1 _ ⟨t, rfl⟩) φ
private theorem inrBoundEqMatrixZMod (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.localRank (T.inrBound S) = matrixZMod T S := by
  rw [localRank, relIdentity_65 hS ho zero_le_one, matrixZMod]
theorem inrBoundBound (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.IsPure (T.inrBound S) ∧ S ≤ T.inrBound S ∧
    Tendsto (fun φ => T.normLeN S φ / φ) atTop (𝓝 (T.localRank (T.inrBound S))) := by
  obtain ⟨mem, up, least⟩ := (rangeGeInrBound hS).1
  refine ⟨matrixZModTendstoNhdsUnique mem (least _ hSSIdentityMem (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := matrixZMod T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), inrBoundEqMatrixZMod hS ho ▸ tendstoGtAtTop_43 hS ho⟩
  · rw [normLeN, relIdentity_65 hS ho hφ, relEqENNReal_23 hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (matrixZModNonneg S))]
  · simpa only [NNReal.coe_zero, neg_zero, sIdentity hS, le_inf_iff, le_refl, and_true] using ho
theorem inrBoundBound_2 (hS : S ∈ T.C ι) (h' : T.IsPure S') (le : S ≤ S') : T.inrBound S ≤ S' := by
  refine (rangeGeInrBound hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.scale_mem_C (-t) S hS
  rw [← monotoneInProof t ((T.C ι).inf_mem hSSIdentityMem ht) h'.1, infMemHSEq t hSSIdentityMem ht, ← singleEqMul _ _ hS, add_neg_cancel,
    sIdentity hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
theorem inrBoundIdentity_4 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.inrBound (S ⊓ S') = T.inrBound S ⊓ T.inrBound S' := by
  obtain ⟨p, le, -⟩ := inrBoundBound hS ho
  obtain ⟨p', le', -⟩ := inrBoundBound hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (inrBoundBound hi (inf_le_left.trans ho)).1.sIdentity_3 (p.degreeOfLeN p') (inrBoundBound_2 hi (p.degreeOfLeN p') (inf_le_inf le le')) ?_
  have e := matrixZModIdentity_15 p.1 p.2.1 p'.1 p'.2.1
  rw [← matrixZModIdentity_12 p, ← matrixZModIdentity_12 p', inrBoundEqMatrixZMod hS ho, inrBoundEqMatrixZMod hS' ho', ← matrixZModIdentity_15 hS ho hS' ho'] at e
  rw [inrBoundEqMatrixZMod hi (inf_le_left.trans ho), matrixZModIdentity_12 (p.degreeOfLeN p')]
  linarith [matrixZModBound ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
theorem inrBoundIdentity_5 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.inrBound ((T.inrBound S).map g) = T.inrBound (S.map g) := by
  obtain ⟨p, le, -⟩ := inrBoundBound hS ho
  obtain ⟨q, le', -⟩ := inrBoundBound (T.map_mem_C g _ p.1) (monoIdentityLe g p.2.1)
  have hg := T.map_mem_C g S hS
  refine ((inrBoundBound hg (monoIdentityLe g ho)).1.sIdentity_3 q (inrBoundBound_2 hg q ((SubmoduleSystem.Sub.monoIdentity g le).trans le')) ?_).symm
  have e := matrixZModIdentity_17 g p.1 p.2.1
  rw [← matrixZModIdentity_12 p, inrBoundEqMatrixZMod hS ho, matrixZModIdentity_17 g hS ho] at e
  rw [inrBoundEqMatrixZMod hg (monoIdentityLe g ho), inrBoundEqMatrixZMod (T.map_mem_C g _ p.1) (monoIdentityLe g p.2.1)]
  linarith [matrixZModBound (submoduleSystemMembership_3 g hS) (submoduleSystemMembership_3 g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
theorem inrBoundIdentity_2 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.localRank (T.inrBound S) = T.localRank (T.inrBound (S.map g)) + T.localRank (T.inrBound (S ⊓ SubmoduleSystem.Sub.comap g ⊥)) := by
  rw [inrBoundEqMatrixZMod hS ho, inrBoundEqMatrixZMod (T.map_mem_C g S hS) (monoIdentityLe g ho), inrBoundEqMatrixZMod (submoduleSystemMembership_3 g hS) (inf_le_left.trans ho),
    matrixZModIdentity_17 g hS ho]
theorem inrBoundIdentity_3 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.localRank (T.inrBound (S ⊔ S')) + T.localRank (T.inrBound (S ⊓ S')) = T.localRank (T.inrBound S) + T.localRank (T.inrBound S') := by
  rw [inrBoundEqMatrixZMod hS ho, inrBoundEqMatrixZMod hS' ho', inrBoundEqMatrixZMod ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    inrBoundEqMatrixZMod ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), matrixZModIdentity_15 hS ho hS' ho']

theorem rangeEqCard {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n ∧
      T.toLatticeSystem.logIndex n = ∫ b, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  SubalgebraIsFractionRingCondition.rangeEqCard hA anti int
set_option linter.unusedVariables false in
theorem isLUBGt_2 {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.scale (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := existsIsLUB (Set.forall_mem_range.2 fun b => T.scale_mem_C (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.L_le_C ι hN) lub.1).trans (lub.2 hU)⟩
end ClosedSubmoduleSystem

end ArithmeticProofFramework

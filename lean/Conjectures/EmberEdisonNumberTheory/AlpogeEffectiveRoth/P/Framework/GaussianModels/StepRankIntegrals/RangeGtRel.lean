module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ClosedSubmoduleSystem
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem hSSIdentityMem : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
theorem sBound (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.subInProof φ S') : S ≤ S' :=
  StrictSupLeSupRightTheory.sBound hS hS' h
theorem sIdentity (hS : S ∈ T.C ι) : T.scale 0 S = S :=
  StrictSupLeSupRightTheory.sIdentity_16 (T.scale_mem_C 0 S hS) hS fun φ => by
    rw [StrictSupLeSupRightTheory.subIdentity_22 0 φ hS, StrictSupLeSupRightTheory.sIdentity_23 (StrictSupLeSupRightTheory.hSMem _ hS), sub_zero]
theorem singleEqMul (s t : ℝ) (hS : S ∈ T.C ι) : T.scale (s + t) S = T.scale s (T.scale t S) :=
  StrictSupLeSupRightTheory.sIdentity_16 (T.scale_mem_C _ S hS) (T.scale_mem_C s _ (T.scale_mem_C t S hS)) fun φ => by
    rw [StrictSupLeSupRightTheory.subIdentity_22 _ φ hS, StrictSupLeSupRightTheory.subIdentity_22 s φ (T.scale_mem_C t S hS), StrictSupLeSupRightTheory.subIdentity_22 t _ hS,
      StrictSupLeSupRightTheory.addIdentity_191 s t (StrictSupLeSupRightTheory.hSMem _ hS), sub_sub]
private theorem aIdentity_33 (t : ℝ) (hS : S ∈ T.C ι) : T.scale (-t) (T.scale t S) = S := by
  rw [← singleEqMul _ _ hS, neg_add_cancel, sIdentity hS]
private theorem sIdentity_65 (t : ℝ) (hS : S ∈ T.C ι) : T.scale t (T.scale (-t) S) = S := by
  rw [← singleEqMul _ _ hS, add_neg_cancel, sIdentity hS]
private theorem sBoundHSLe (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.scale t S ≤ T.scale t S' :=
  sBound (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS') fun n => (StrictSupLeSupRightTheory.isAdmissibleReflLe n _).trans <| by
    rw [StrictSupLeSupRightTheory.subIdentity_22 t _ hS, StrictSupLeSupRightTheory.subIdentity_22 t _ hS']
    exact StrictSupLeSupRightTheory.shiftIdentityHSLe t (StrictSupLeSupRightTheory.hSMem _ hS) (StrictSupLeSupRightTheory.hSMem _ hS') (StrictSupLeSupRightTheory.supLeSupRightLe _ h)
theorem monotoneInProof (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t S ≤ T.scale t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, sBoundHSLe t hS hS'⟩
  simpa only [aIdentity_33 t hS, aIdentity_33 t hS'] using sBoundHSLe (-t) (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS') h
private theorem iffMonotoneHS (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t S ≤ S' ↔ S ≤ T.scale (-t) S' := by
  rw [← monotoneInProof t hS (T.scale_mem_C _ S' hS'), sIdentity_65 t hS']
private theorem iffMonotoneHS_2 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.scale t S' ↔ T.scale (-t) S ≤ S' := by
  rw [← monotoneInProof t (T.scale_mem_C _ S hS) hS', sIdentity_65 t hS]
theorem subAddCancelSubNonnegLe {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.scale t S ≤ T.scale s S := by
  rw [← sub_add_cancel t s, singleEqMul _ _ hS]
  exact T.scale_le _ (sub_nonneg.2 h) _ (T.scale_mem_C s S hS)
theorem subEqBot_4 (t : ℝ) : T.scale t (⊥ : T.Sub ι) = ⊥ :=
  StrictSupLeSupRightTheory.sIdentity_16 (T.scale_mem_C t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [StrictSupLeSupRightTheory.subIdentity_22 t φ (T.bot_mem' ι), subInProof, subInProof, bot_sup_eq, bot_sup_eq, StrictSupLeSupRightTheory.addIdentity_61]
theorem supMemHSEq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t (S ⊔ S') = T.scale t S ⊔ T.scale t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS')
  exact le_antisymm
    ((iffMonotoneHS t hs ht).2 (sup_le ((iffMonotoneHS t hS ht).1 le_sup_left) ((iffMonotoneHS t hS' ht).1 le_sup_right)))
    (sup_le (sBoundHSLe t hS hs le_sup_left) (sBoundHSLe t hS' hs le_sup_right))
theorem infMemHSEq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t (S ⊓ S') = T.scale t S ⊓ T.scale t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS')
  exact le_antisymm (le_inf (sBoundHSLe t hs hS inf_le_left) (sBoundHSLe t hs hS' inf_le_right))
    ((iffMonotoneHS_2 t ht hs).2 (le_inf ((iffMonotoneHS_2 t ht hS).1 inf_le_left) ((iffMonotoneHS_2 t ht hS').1 inf_le_right)))
theorem mapMatrixEqUnits (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.scale t (S.map g) = (T.scale t S).map g := by
  have hg := T.map_mem_C g S hS
  refine StrictSupLeSupRightTheory.sIdentity_16 (T.scale_mem_C t _ hg) (T.map_mem_C g _ (T.scale_mem_C t S hS)) fun φ => ?_
  rw [StrictSupLeSupRightTheory.subIdentity_22 t φ hg, StrictSupLeSupRightTheory.monotoneSubmoduleSystemEq, StrictSupLeSupRightTheory.shiftIdentityMatrixEq t g (StrictSupLeSupRightTheory.hSMem _ hS) (StrictSupLeSupRightTheory.hSMem_2 _), StrictSupLeSupRightTheory.addIdentity_61,
    StrictSupLeSupRightTheory.monotoneSubmoduleSystemEq, StrictSupLeSupRightTheory.subIdentity_22 t φ hS]
theorem comapSubmoduleIdentity_8 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale t (S ⊓ B.comap g) = T.scale t S ⊓ (T.scale t B).comap g := by
  have hs := T.inf_comap_mem_C g S hS B hB
  have ht := T.inf_comap_mem_C g _ (T.scale_mem_C t S hS) _ (T.scale_mem_C t B hB)
  refine le_antisymm (le_inf (sBoundHSLe t hs hS inf_le_left) (SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_))
    ((iffMonotoneHS_2 t ht hs).2 (le_inf ((iffMonotoneHS_2 t ht hS).1 inf_le_left) (SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_)))
  · rw [← mapMatrixEqUnits t g hs]
    exact sBoundHSLe t (T.map_mem_C g _ hs) hB (SubmoduleSystem.Sub.comapSubmoduleIff.2 inf_le_right)
  · rw [← mapMatrixEqUnits _ g ht]
    exact (iffMonotoneHS_2 t (T.map_mem_C g _ ht) hB).1 (SubmoduleSystem.Sub.comapSubmoduleIff.2 inf_le_right)
theorem directSumSubmodulesIdentity_7 (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale t (S.directSum B) = (T.scale t S).directSum (T.scale t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.directSum Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← SubmoduleSystem.Sub.directSumSubmodulesIdentity, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, SubmoduleSystem.Sub.matrixEqS]
  rw [e, e, supMemHSEq t (T.map_mem_C _ S hS) (T.map_mem_C _ B hB), mapMatrixEqUnits t _ hS, mapMatrixEqUnits t _ hB]
private theorem supMembership {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem supIdentity_19 (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.scale t (s.sup A) = s.sup fun j => T.scale t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact subEqBot_4 t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, supMemHSEq t (h j) (supMembership s h), ih]
private theorem univIdentity_12 (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (matrixInProof_76 ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => SubmoduleSystem.Sub.comapSubmoduleIff_4.2 (SubmoduleSystem.Sub.aevalMemSubmodule_3.1 hx j))
    (SubmoduleSystem.Sub.univLeB _ _ (matrixEqOne_16 ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (matrixInProof_76 ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [SubmoduleSystem.Sub.nIdentity] using SubmoduleSystem.Sub.arithmeticActionSumMemLe (matrixInProof_76 ℤ fun _ : Unit => j).transpose n
theorem comapLinearMap {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [univIdentity_12]
  exact supMembership _ fun _ => T.map_mem_C _ n h
theorem subUnivIdentityMem {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := LatticeSystem.comapLinearMap h
theorem univIdentitySupIdentityEq (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.scale t (n.pow ι) = (T.scale t n).pow ι := by
  rw [univIdentity_12, univIdentity_12, supIdentity_19 t _ fun _ => T.map_mem_C _ n h]
  simp only [mapMatrixEqUnits t _ h]
theorem nIdentity (n : T.Sub Unit) : n.pow Unit = n := SubmoduleSystem.Sub.nIdentity n
theorem submoduleSystemMembership_2 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    SubmoduleSystem.Sub.isUnitGtElim v V ∈ T.C ι := supMembership _ fun i => T.map_mem_C _ _ (h i)
theorem submoduleSystemIdentity_24 (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.scale t (SubmoduleSystem.Sub.isUnitGtElim v V) = SubmoduleSystem.Sub.isUnitGtElim v fun i => T.scale t (V i) :=
  (supIdentity_19 t _ fun i => T.map_mem_C _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => mapMatrixEqUnits t _ (h i))
theorem hSTendstoMem (t : ℝ) (hS : S ∈ T.L ι) : T.scale t S ∈ T.L ι := StrictSupLeSupRightTheory.hSTendstoMem t hS
private theorem tendstoGtRel_20 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.subInProof φ S) (T.subInProof φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := StrictSupLeSupRightTheory.monotoneGtRel S S'
  rw [StrictSupLeSupRightTheory.relIdentity_25 hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem relEqENNReal (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.scale t S) (T.scale t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendstoGtRel_20 (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS'))
    (((tendstoGtRel_20 hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [StrictSupLeSupRightTheory.subIdentity_22 t φ hS, StrictSupLeSupRightTheory.subIdentity_22 t φ hS', StrictSupLeSupRightTheory.relIdentity_47 t (StrictSupLeSupRightTheory.hSMem _ hS) (StrictSupLeSupRightTheory.hSMem _ hS'), sub_eq_add_neg]
  rfl
theorem integralIdentityIdentity_6 (t : ℝ) (hS : S ∈ T.L ι) :
    T.toLatticeSystem.logIndex (T.scale t S) = T.toLatticeSystem.logIndex S - t * Fintype.card ι := by
  rw [StrictSupLeSupRightTheory.shiftIdentity_9 t hS, LatticeSystem.integralIdentityIdentity_9, neg_mul, sub_eq_add_neg]
theorem relIff (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, StrictSupLeSupRightTheory.sMembership_11 hS⟩
theorem relDistinct_3 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := StrictSupLeSupRightTheory.relDistinct_3 hS
theorem tendstoGtIntegralIdentity (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toLatticeSystem.logIndex (T.subInProof φ S)) atTop (𝓝 (T.toLatticeSystem.logIndex S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.scale φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toLatticeSystem.logIndex S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := LatticeSystem.integralIdentityEqRel (N := T.toLatticeSystem) ⟨_, StrictSupLeSupRightTheory.hSMem φ (T.L_le_C ι hS)⟩ ⟨S, hS⟩
  rw [T.rel_eq_zero_of_le (StrictSupLeSupRightTheory.isAdmissibleReflLe φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toMeasuredSubmoduleSystem.relIdentity_7 _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem tendstoGtRel_2 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.subInProof φ S) (T.subInProof φ S')) atTop (𝓝 (T.rel S S')) := tendstoGtRel_20 hS hS'
theorem comapDistinctEqIntegralIdentity (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.comapDistinct S S' = T.toLatticeSystem.logIndex S - T.toLatticeSystem.logIndex S' :=
  (LatticeSystem.integralIdentityEqRel (N := T.toLatticeSystem) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem comapDistinctEqRel_4 {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (powLeAck : T.rel S' D ≠ ∞) :
    T.comapDistinct S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.rel_inf] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at powLeAck
  rw [comapDistinct, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add powLeAck.1 powLeAck.2, inf_comm S' S]
  ring
theorem comapDistinctIdentity_2 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.comapDistinct S U = T.comapDistinct S S' + T.comapDistinct S' U := by
  have powLeAck : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.relBound_2 _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.rel_inf]
    · rw [T.rel_inf]
      exact T.toMeasuredSubmoduleSystem.relBound_3 inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, powLeAck⟩) (T.relBound_2 _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [comapDistinctEqRel_4 l₁ inf_le_right (fin S h₁) (fin U h₄), comapDistinctEqRel_4 l₁ l₂ (fin S h₁) powLeAck,
    comapDistinctEqRel_4 l₂ inf_le_right powLeAck (fin U h₄)]
  ring
theorem rangeGtRel {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.SubCondition_4 (Set.range A) (T.subInProof_56 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.subInProof φ (T.subInProof_56 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := StrictSupLeSupRightTheory.subConditionGtRel hA anti
  rw [StrictSupLeSupRightTheory.sIdentity_39 hS]
  exact ⟨hS, lim⟩
theorem rangeGtRel_2 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.SubSubConditionCondition (Set.range A) (T.subInProof_81 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.subInProof_81 (Set.range A)) (T.subInProof φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := StrictSupLeSupRightTheory.rangeGtRel_3 hA mono hU le
  rw [StrictSupLeSupRightTheory.sIdentity_25 hS]
  exact ⟨hS, lim⟩
end ClosedSubmoduleSystem

end ArithmeticProofFramework

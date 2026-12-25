module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.Lift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ToOrderEmbeddingOfMapLEIffTheory
set_option warn.classDefReducibility false
universe u

namespace ClosedSubmoduleSystem

structure DepSubalgebraEndDegreeDepData (T : ClosedSubmoduleSystem) (K : Type) [Field K] where
  M : FiniteMassSubmoduleSystem.{0} K
  mass : M.mass = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  hMem_5 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → FiniteMassSubmoduleSystem.rank (M := M) (ρ S) = T.localRank S
  hMem_16 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.subInProof 1 S) = ρ S
  hMem_7 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  matrixInProof_369 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (intMatrixCast K t)
  matrixInProof_553 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.subInProof 1 S ⊓ (T.subInProof 1 B).comap t) = ρ S ⊓ (ρ B).comap (intMatrixCast K t)
  hBBound_3 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.directSum B) = ((ρ S).directSum (ρ B) : M.Sub (ι ⊕ κ))

section hoInProof_2
variable {T : ClosedSubmoduleSystem} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def idealInclusion (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.subInProof 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem aboveIdentity_4 (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (idealInclusion l S) = T.subInProof 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.subInProof 1 S)).2 ⟨hSMem hS, le_sup_right, matrixGt_10 ho⟩
  have e : idealInclusion l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]

private def massIdealInclusion (l : Lift T K) : T.DepSubalgebraEndDegreeDepData K where
  M := l.M
  mass := l.eNNRealLeMetric
  ρ := idealInclusion l
  surj B := ⟨l.above B, l.zModIff B, l.aboveBound B,
    l.above.injective ((aboveIdentity_4 l (l.zModIff B) (l.aboveBound B)).trans (sIdentity_30 (l.lowBound B)))⟩
  hMem_5 S hS ho := by rw [l.logLeNatAbs, aboveIdentity_4 l hS ho, localRank, subInProof, T.relIdentity, localRank]
  hMem_16 S hS ho := l.above.injective <| by
    rw [aboveIdentity_4 l (hSMem hS) (matrixGt_10 ho), aboveIdentity_4 l hS ho]
    exact sIdentity_30 le_sup_right
  hMem_7 {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [aboveIdentity_4 l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.aboveIdentity, aboveIdentity_4 l hS ho, aboveIdentity_4 l hS' ho']
    exact sup_sup_distrib_right _ _ _
  matrixInProof_369 t S hS ho := l.above.injective <| by
    rw [aboveIdentity_4 l (T.map_mem_C t S hS) (monoIdentityLe t ho), l.map, aboveIdentity_4 l hS ho, subInProof, subInProof, SubmoduleSystem.Sub.subDirectSumSubmodules,
      sup_assoc, sup_eq_right.2 (lowBound_5 t)]
  matrixInProof_553 t S hS ho B hB ho' := l.above.injective <| by
    rw [aboveIdentity_4 l (T.inf_comap_mem_C t _ (hSMem hS) _ (hSMem hB)) (inf_le_of_left_le (matrixGt_10 ho)), l.aboveIdentity_2,
      l.comap, aboveIdentity_4 l hS ho, aboveIdentity_4 l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (matrixGt_10 ho))]
    exact sIdentity_30 (le_inf le_sup_right (SubmoduleSystem.Sub.comapSubmoduleIff.1 ((lowBound_5 t).trans le_sup_right)))
  hBBound_3 S hS ho B hB ho' := l.above.injective <| by
    rw [aboveIdentity_4 l (T.directSum_mem_C S hS B hB) (directSumSubmodulesBound_2 ho ho'), l.aboveIdentity_3, aboveIdentity_4 l hS ho,
      aboveIdentity_4 l hB ho', subInProof, subInProof, subInProof, SubmoduleSystem.Sub.directSumSubmodulesIdentity_5, ← lowIdentity_3]
end hoInProof_2

theorem closedPrime (T : ClosedSubmoduleSystem) (h : T.SubmoduleSystemSubCondition_2) : Nonempty (T.DepSubalgebraEndDegreeDepData ℚ) :=
  (liftInProof_11 h).map massIdealInclusion
theorem zMod_102 (T : ClosedSubmoduleSystem) (P : ℕ) [Fact P.Prime] (h : T.SubmoduleSystemSubCondition P) :
    Nonempty (T.DepSubalgebraEndDegreeDepData (ZMod P)) := (liftZMod P h).map massIdealInclusion

namespace DepSubalgebraEndDegreeDepData
variable {T : ClosedSubmoduleSystem} {K : Type} [Field K] (r : T.DepSubalgebraEndDegreeDepData K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem topIdentity_14 : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
theorem relIdentity_46 {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.subInProof 1 S') := by
  have add : T.rel (S ⊔ S') (low T ι) = T.rel S (T.subInProof 1 S') + T.rel S' (low T ι) := by
    rw [← T.relIdentity, sup_assoc, T.rel_add (le_sup_right : low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.relIdentity, T.relIdentity, subInProof]
  have fin : T.rel S (T.subInProof 1 S') ≠ ∞ := ne_top_of_le_ne_top (relDistinct_7 ho) (T.relBound S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (FiniteMassSubmoduleSystem.relDistinct _ _) fin, ← r.M.relIdentity,
    FiniteMassSubmoduleSystem.relEqSub le_sup_right, ← r.hMem_7 S hS ho S' hS' ho', r.hMem_5 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.hMem_5 _ hS' ho', localRank, localRank, add, ENNReal.toReal_add fin (relDistinct_7 ho'), add_sub_cancel_right]
private theorem subEqBot_19 : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.matrixInProof_369 (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
theorem submoduleSystemIdentity_13 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (SubmoduleSystem.Sub.isUnitGtElim v V) = SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast K v) fun i => r.ρ (V i) := by
  classical
  suffices part : ∀ s : Finset κ, ∀ S, S = (s.sup fun i => SubmoduleSystem.Sub.columnImage (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => SubmoduleSystem.Sub.columnImage (fun j => intMatrixCast K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.subEqBot_19⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.map_mem_C (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := monoIdentityLe (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.hMem_7 _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.matrixInProof_369 _ _ (h i).1 (h i).2))⟩

private theorem iffStrictRelIdentity {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.ρ S ≤ r.ρ S' ↔ S ≤ T.subInProof 1 S' :=
  ⟨fun h => T.strict ((r.relIdentity_46 hS ho hS' ho').symm.trans (r.M.rel_eq_zero_of_le h)),
    fun h => (r.ρ.monotone h).trans (r.hMem_16 S' hS' ho').le⟩

section Action
variable {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {S S' : T.Sub ι}

private theorem appBound_5 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  ((a.valuationIffComap g hS hSSIdentityMem).2 ho).trans (a.o g ι).le
private theorem appEqLow : a.app g (low T ι) = low T ι := by rw [a.scale g 1 _ hSSIdentityMem, a.o]
private theorem appIdentity_45 (hS : S ∈ T.C ι) : a.app g (T.subInProof 1 S) = T.subInProof 1 (a.app g S) := by
  rw [subInProof, a.sup g S hS _ lowMembership, appEqLow, subInProof]
private theorem appIdentity_58 (hS : S ∈ T.C ι) : T.localRank (a.app g S) = T.localRank S := by
  rw [localRank, localRank, ← a.rel g S hS _ lowMembership, appEqLow]

private theorem appBound_3 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.iffStrictRelIdentity (a.mem g S hS) (appBound_5 a g hS ho) (a.mem g S' hS') (appBound_5 a g hS' ho'), ← appIdentity_45 a g hS',
    a.valuationIffComap g hS (hSMem hS')]
  exact (r.iffStrictRelIdentity hS ho hS' ho').1 h

private def transitionMapImpl (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem transitionMapEqApp (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : r.transitionMapImpl a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.appBound_3 a g hS' ho' hS ho e.le) (r.appBound_3 a g hS ho hS' ho' e.ge)

private theorem adjoinEqTop_7 : r.transitionMapImpl a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.topIdentity_14, r.transitionMapEqApp a g hSSIdentityMem le_rfl, a.o]
private theorem transitionMapEqBot : r.transitionMapImpl a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.subEqBot_19, r.transitionMapEqApp a g (T.bot_mem' ι) bot_le, a.numberFieldEqOne]
private theorem transitionMapIdentity_3 (X Y : r.M.Sub ι) : r.transitionMapImpl a g (X ⊔ Y) = r.transitionMapImpl a g X ⊔ r.transitionMapImpl a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.hMem_7 S hS ho S' hS' ho', r.transitionMapEqApp a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.transitionMapEqApp a g hS ho,
    r.transitionMapEqApp a g hS' ho', a.sup g S hS S' hS',
    r.hMem_7 _ (a.mem g S hS) (appBound_5 a g hS ho) _ (a.mem g S' hS') (appBound_5 a g hS' ho')]
private theorem transitionMapIdentity (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.transitionMapImpl a g (X.map (intMatrixCast K t)) = (r.transitionMapImpl a g X).map (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.matrixInProof_369 t S hS ho, r.transitionMapEqApp a g (T.map_mem_C t S hS) (monoIdentityLe t ho), r.transitionMapEqApp a g hS ho, a.map g t S hS,
    r.matrixInProof_369 t _ (a.mem g S hS) (appBound_5 a g hS ho)]
private theorem transitionMapIdentity_6 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.transitionMapImpl a g (X ⊓ Y.comap (intMatrixCast K t)) = r.transitionMapImpl a g X ⊓ (r.transitionMapImpl a g Y).comap (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.matrixInProof_553 t S hS ho B hB ho',
    r.transitionMapEqApp a g (T.inf_comap_mem_C t _ (hSMem hS) _ (hSMem hB)) (inf_le_of_left_le (matrixGt_10 ho)), r.transitionMapEqApp a g hS ho,
    r.transitionMapEqApp a g hB ho', a.inf_comap g t _ (hSMem hS) _ (hSMem hB), appIdentity_45 a g hS, appIdentity_45 a g hB,
    r.matrixInProof_553 t _ (a.mem g S hS) (appBound_5 a g hS ho) _ (a.mem g B hB) (appBound_5 a g hB ho')]
private theorem transitionMapIdentity_2 (X Y : r.M.Sub ι) : r.transitionMapImpl a g (X ⊓ Y) = r.transitionMapImpl a g X ⊓ r.transitionMapImpl a g Y := by
  classical
  simpa using r.transitionMapIdentity_6 a g (1 : Matrix ι ι ℤ) X Y
private theorem transitionMapIdentity_4 (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.transitionMapImpl a g (Y.comap (intMatrixCast K t)) = (r.transitionMapImpl a g Y).comap (intMatrixCast K t) := by
  simpa only [top_inf_eq, adjoinEqTop_7] using r.transitionMapIdentity_6 a g t ⊤ Y
end Action

theorem subEqApp (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ] (a : T.Action Γ) :
    ∃ b : SubmoduleSystem.Action Γ r.M.toSubmoduleSystem,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), FiniteMassSubmoduleSystem.rank (M := r.M) ((b.hom g).app ι B) = FiniteMassSubmoduleSystem.rank B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {α β : Type} (t : Matrix α β K), ∃ t', intMatrixCast K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.transitionMapImpl a g, r.transitionMapIdentity_3 a g⟩, r.transitionMapIdentity_2 a g⟩, r.adjoinEqTop_7 a g, r.transitionMapEqBot a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.transitionMapEqApp a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.transitionMapIdentity a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.transitionMapIdentity_4 a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.transitionMapEqApp a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.transitionMapImpl a (g * h) _ = r.transitionMapImpl a g (r.transitionMapImpl a h _)
    rw [r.transitionMapEqApp a _ hS ho, r.transitionMapEqApp a h hS ho, r.transitionMapEqApp a g (a.mem h S hS) (appBound_5 a h hS ho), a.mul g h S hS]
  · change FiniteMassSubmoduleSystem.rank (r.transitionMapImpl a g _) = _
    rw [r.transitionMapEqApp a g hS ho, r.hMem_5 _ (a.mem g S hS) (appBound_5 a g hS ho), r.hMem_5 S hS ho, appIdentity_58 a g hS]
end DepSubalgebraEndDegreeDepData
end ClosedSubmoduleSystem

end ArithmeticProofFramework

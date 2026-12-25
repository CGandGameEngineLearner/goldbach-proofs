module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory
open SubmoduleSystem SubmoduleSystem.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem scalarColumnImageBound_2 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).columnImage (fun j => v j i) ≤ isUnitGtElim v U :=
  Finset.le_sup (f := fun i => (U i).columnImage fun j => v j i) (Finset.mem_univ i)

theorem iSupMonoLe (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : isUnitGtElim v U ≤ isUnitGtElim v V :=
  Finset.sup_mono_fun fun i _ => scalarColumnImageInclusion _ (h i)

theorem scalarColumnImageBound (v : ρ → R) (U : M.Sub Unit) : U.columnImage v ≤ U.pow ρ :=
  (Sub.monoIdentity _ (nIdentity U).ge).trans (arithmeticActionSumMemLe _ U)

theorem supLeLe (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    isUnitGtElim v U ≤ V.pow ρ := Finset.sup_le fun i _ => (scalarColumnImageInclusion _ (h i)).trans (scalarColumnImageBound _ V)

theorem matrixEqInl_4 [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : isUnitGtElim (Matrix.fromCols v 1) U = isUnitGtElim v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (scalarColumnImageBound_2 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (scalarColumnImageBound _ _).trans le_sup_right
  · exact scalarColumnImageBound_2 (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => scalarColumnImageBound_2 (Matrix.fromCols v 1) U (.inr j)
      (scalarColumnImageIff.2 ⟨x j, h j ▸ aevalMemSubmodule_3.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem relBound_22 {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toSubmoduleSystem.Sub Unit) {V : κ → M.toSubmoduleSystem.Sub Unit} {B : M.toSubmoduleSystem.Sub ρ}
    (h : ∀ i, (V i).columnImage (fun j => v j i) ≤ B) : M.rel (isUnitGtElim v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold isUnitGtElim
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.relBound_19 _ _ B)).trans
      (add_le_add ((M.relBound _ (h i)).trans (M.relBound_5 _ _ _)) ih)

theorem eNNRealToRealSum {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v U) - FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v V) ≤ ∑ i, (FiniteMassSubmoduleSystem.rank (U i) - FiniteMassSubmoduleSystem.rank (V i)) := by
  simp only [← FiniteMassSubmoduleSystem.relEqSub (h _), ← FiniteMassSubmoduleSystem.relEqSub (iSupMonoLe v h)]
  rw [← ENNReal.toReal_sum fun i _ => FiniteMassSubmoduleSystem.relDistinct _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => FiniteMassSubmoduleSystem.relDistinct _ _)
    (relBound_22 M.toMeasuredSubmoduleSystem v U (scalarColumnImageBound_2 v V))

section Closed
variable {T : ClosedSubmoduleSystem} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem relDistinct_17 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.scale φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ClosedSubmoduleSystem.hSTendstoMem φ (T.pow_mem ρ))).2 (T.relBound_3 ho _)

theorem eNNRealToRealMonoLe (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (relDistinct_17 ho φ) (T.relBound_3 le _)

theorem inrBoundBound_3 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.localRank (T.inrBound S) ≤ T.localRank (T.inrBound S') := by
  refine le_of_tendsto_of_tendsto (ClosedSubmoduleSystem.inrBoundBound hS (le.trans ho)).2.2 (ClosedSubmoduleSystem.inrBoundBound hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (eNNRealToRealMonoLe ho le φ) hφ

theorem inrBoundEqCard : T.localRank (T.inrBound (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (ClosedSubmoduleSystem.inrBoundBound_2 ClosedSubmoduleSystem.hSSIdentityMem ClosedSubmoduleSystem.cardIdentity_5.1 le_rfl) (ClosedSubmoduleSystem.inrBoundBound ClosedSubmoduleSystem.hSSIdentityMem le_rfl).2.1,
    ClosedSubmoduleSystem.cardIdentity_5.2]

theorem monotoneOnGtIoi (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.normLeN S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.normLeN S 0 = 0 := by
    rw [ClosedSubmoduleSystem.normLeN, ClosedSubmoduleSystem.sIdentity ClosedSubmoduleSystem.hSSIdentityMem, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (ClosedSubmoduleSystem.convexOnIci hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem inrBoundLeSum (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.IsPure (U i)) (hV : ∀ i, T.IsPure (V i))
    (h : ∀ i, V i ≤ U i) :
    T.localRank (T.inrBound (isUnitGtElim v U)) - T.localRank (T.inrBound (isUnitGtElim v V)) ≤ ∑ i, (T.localRank (U i) - T.localRank (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.IsPure (U i)) → isUnitGtElim v U ≤ T.o.pow ρ :=
    fun hU => supLeLe v fun i => (hU i).2.1.trans (nIdentity _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.IsPure (U i)) →
      Tendsto (fun φ => T.normLeN (isUnitGtElim v U) φ / φ) atTop (𝓝 (T.localRank (T.inrBound (isUnitGtElim v U)))) :=
    fun hU => (ClosedSubmoduleSystem.inrBoundBound (ClosedSubmoduleSystem.submoduleSystemMembership_2 v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.localRank (U i) - T.localRank (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (relDistinct_17 (hU i).2.1 1) (T.relBound_3 (h i) _)))
  have subInProof : T.rel (isUnitGtElim v U) (T.subInProof φ (isUnitGtElim v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.localRank (U i) - T.localRank (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (relBound_22 T.toMeasuredSubmoduleSystem v U (V := fun i => T.subInProof φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := nIdentity T.o ▸ ClosedSubmoduleSystem.hSSIdentityMem
      simp only [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.univIdentitySupIdentityEq φ hC, nIdentity]
      exact (SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _).trans_le (sup_le_sup (scalarColumnImageBound_2 v V i) (scalarColumnImageBound _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).relLeENNReal_2 (hV i) hφ.le
  have triImpl := T.relBound_2 (isUnitGtElim v U) (T.subInProof φ (isUnitGtElim v V)) (T.scale φ (T.o.pow ρ))
  rw [ClosedSubmoduleSystem.subInProof, T.relIdentity] at triImpl
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, relDistinct_17 (o hV) φ⟩)
    (triImpl.trans (add_le_add subInProof le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (relDistinct_17 (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end ArithmeticProofFramework.AntitoneIoiTheory

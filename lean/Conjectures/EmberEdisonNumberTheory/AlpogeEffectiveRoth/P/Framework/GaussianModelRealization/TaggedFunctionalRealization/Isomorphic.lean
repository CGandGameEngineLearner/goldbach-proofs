module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.GenDirectSumSubmodules
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.InstCompleteSpaceSub

@[expose] public section

open Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

namespace GenDirectSumSubmodulesMatrixSubCases
variable {R : Type} [CommRing R] {A : Type} {M : CompleteMeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def evalDistinctEqComapSubmodule (U V : A → M.toSubmoduleSystem.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι) :=
  closure (Set.range fun e : GenDirectSumSubmodulesMatrixSubCases R A ι => (e.eval U, e.eval V))

def isAlgClosedIsLocalRing (U : A → M.toSubmoduleSystem.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleSystem.Sub ι) := {S | (S, S) ∈ evalDistinctEqComapSubmodule U U ι}

def RelEvalCondition (U V : A → M.toSubmoduleSystem.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : GenDirectSumSubmodulesMatrixSubCases R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toSubmoduleSystem.Sub Unit} {S S' T T' : M.toSubmoduleSystem.Sub ι} {B B' : M.toSubmoduleSystem.Sub κ}

theorem evalMembership_2 (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : (e.eval U, e.eval V) ∈ evalDistinctEqComapSubmodule U V ι := subset_closure ⟨e, rfl⟩

theorem evalIdentityEvalMembershipMem (a : A) : ((U a).pow ι, (V a).pow ι) ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, he⟩ := evalIdentity_21.{u} (R := R) a ι
  simpa only [he] using e.evalMembership_2 (U := U) (V := V)

theorem tendstoGtEval_3 : (S, S') ∈ evalDistinctEqComapSubmodule U V ι ↔ ∃ e : ℕ → GenDirectSumSubmodulesMatrixSubCases R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [evalDistinctEqComapSubmodule, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem directSumSubmodulesMembership (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S.directSum B, S'.directSum B') ∈ evalDistinctEqComapSubmodule U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval_3.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendstoGtEval_3.1 h'
  exact tendstoGtEval_3.2 ⟨fun n => (e n).directSumSubmodules (e' n), EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtDirectSumSubmodules h₁ h₁', EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtDirectSumSubmodules h₂ h₂'⟩

theorem tendstoGtMem {t : Matrix κ ι R} (ht : ValuationSubringFintyCondition t) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S.map t, S'.map t) ∈ evalDistinctEqComapSubmodule U V κ := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval_3.1 h
  exact tendstoGtEval_3.2 ⟨fun n => (e n).map t ht, EMetricSpaceEqOfEdistEqZeroTheory.tendstoGt_4 t h₁, EMetricSpaceEqOfEdistEqZeroTheory.tendstoGt_4 t h₂⟩

theorem comapSubmoduleMembership (t : Matrix κ ι R) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S ⊓ B.comap t, S' ⊓ B'.comap t) ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval_3.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendstoGtEval_3.1 h'
  exact tendstoGtEval_3.2 ⟨fun n => .elimFromRows t (e n) (e' n),
    EMetricSpaceEqOfEdistEqZeroTheory.tendstoGt_2 h₁ (EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtComapSubmodule t h₁'), EMetricSpaceEqOfEdistEqZeroTheory.tendstoGt_2 h₂ (EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtComapSubmodule t h₂')⟩

theorem subMem (t : Matrix κ ι R) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ evalDistinctEqComapSubmodule U V κ := by
  classical
  simpa only [directSumSubmodulesIdentity, Sub.matrixEqS] using tendstoGtMem (matrixFromCols t) (directSumSubmodulesMembership h h')

theorem comapSubmoduleMembership_3 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (htsImpl : t * s = 1)
    (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) : (S.comap s, S'.comap s) ∈ evalDistinctEqComapSubmodule U V κ := by
  have hle : ∀ X : M.toSubmoduleSystem.Sub ι, X.map t ⊓ X.comap s = X.comap s := fun X => inf_eq_right.2 <| by
    rw [← Sub.matrixEqS (X.comap s), ← htsImpl, ← Sub.hIdentity]
    exact monoIdentity t (comapSubmoduleLeB s X)
  simpa only [hle] using comapSubmoduleMembership s (tendstoGtMem (matrixIff_11.2 ⟨s, htsImpl⟩) h) h

theorem subSubMemMem (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ evalDistinctEqComapSubmodule U V ι := by
  classical
  simpa only [Sub.matrixEqS] using subMem 1 h h'

theorem subMem_2 (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ evalDistinctEqComapSubmodule U V ι := by
  classical
  simpa only [Sub.comapIffValuation_4] using comapSubmoduleMembership 1 h h'

theorem sBound_12 (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.evalBoundInProof_7 hUV) EMetricSpaceEqOfEdistEqZeroTheory.isClosedBound h

theorem algebraicIndependentIffIsAlgebraic_2 : S ∈ isAlgClosedIsLocalRing U ι ↔ ∃ e : ℕ → GenDirectSumSubmodulesMatrixSubCases R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [isAlgClosedIsLocalRing, Set.mem_ofPred_eq, tendstoGtEval_3, and_self]

theorem isClosedInProof_7 : IsClosed (isAlgClosedIsLocalRing U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem evalIdentityMem {f : A → A} (h : (S, S') ∈ evalDistinctEqComapSubmodule V (U ∘ f) ι) : S' ∈ isAlgClosedIsLocalRing U ι :=
  let ⟨e, _, h₂⟩ := tendstoGtEval_3.1 h
  algebraicIndependentIffIsAlgebraic_2.2 ⟨fun n => (e n).genDirectSumSubmodules f, by simpa only [evalIdentity_73] using h₂⟩

theorem edistStrictBound (h : S ∈ isAlgClosedIsLocalRing U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := algebraicIndependentIffIsAlgebraic_2.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace RelEvalCondition

theorem idealIdentity_5 (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval_3.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendstoGtEval_3.1 h'
  exact tendsto_nhds_unique (EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtRel h₂ h₂')
    ((EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtRel h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem edistIdentity (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    edist S' T' = edist S T := by
  rw [EMetricSpaceEqOfEdistEqZeroTheory.edistEqRel, EMetricSpaceEqOfEdistEqZeroTheory.edistEqRel, hI.idealIdentity_5 h h', hI.idealIdentity_5 h' h]

theorem valuationIffComap (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.idealIdentity_5 h h' ▸ M.rel_eq_zero_of_le hle), fun hle => M.strict (hI.idealIdentity_5 h h' ▸ M.rel_eq_zero_of_le hle)⟩

theorem isomorphicImpl (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (S, T') ∈ evalDistinctEqComapSubmodule U V ι) : S' = T' :=
  le_antisymm ((hI.valuationIffComap h h').2 le_rfl) ((hI.valuationIffComap h' h).2 le_rfl)

theorem existsIsomSMembership (hI : RelEvalCondition U V) (h : S ∈ isAlgClosedIsLocalRing U ι) : ∃ S', (S, S') ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, he⟩ := algebraicIndependentIffIsAlgebraic_2.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.edistIdentity (evalMembership_2 _) (evalMembership_2 _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', tendstoGtEval_3.2 ⟨e, he, hS'⟩⟩

theorem sMembership_6 (hI : RelEvalCondition U V) {f : A → A} {S'' : M.toSubmoduleSystem.Sub ι} (h : (S, S') ∈ evalDistinctEqComapSubmodule U (U ∘ f) ι)
    (h' : (S', S'') ∈ evalDistinctEqComapSubmodule U V ι) : (S, S'') ∈ evalDistinctEqComapSubmodule U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval_3.1 h
  refine tendstoGtEval_3.2 ⟨e, h₁, ?_⟩
  simp only [← evalIdentity_73] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.edistIdentity (evalMembership_2 _) h'] using h₂
end RelEvalCondition
end GenDirectSumSubmodulesMatrixSubCases

end ArithmeticProofFramework

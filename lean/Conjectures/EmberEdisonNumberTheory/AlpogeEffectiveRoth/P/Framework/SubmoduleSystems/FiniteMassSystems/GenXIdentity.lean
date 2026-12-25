module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem RadialMetricAction

variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cardIdentity_119 (x y : M.F) : L2Filtration.jointRankMeasure (subInProof_49 ι x) (subInProof_49 ι y) = (Fintype.card ι : ℝ≥0) • L2Filtration.jointRankMeasure x y :=
  L2Filtration.measureIdentity _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, L2Filtration.jointRankMeasure_Ici_prod_Ici, stepIdentity_9, stepIdentity_9, ← subSubmoduleEq, subCardEq, subCardEq, subEqCard_2,
      NNReal.coe_natCast]

theorem cardIdentity_83 (x : M.F) : (subInProof_49 ι x).rankMeasure = (Fintype.card ι : ℝ≥0) • x.rankMeasure := by
  rw [L2Filtration.rankMeasure, cardIdentity_119, Measure.map_smul _ (by fun_prop), L2Filtration.rankMeasure]

theorem lawCardIdentityEq (x y : M.F) : subInProof_49 ι (x ⊞₂ y) = subInProof_49 ι x ⊞₂ subInProof_49 ι y := by
  have law : (subInProof_49 ι (x ⊞₂ y)).rankMeasure = (subInProof_49 ι x ⊞₂ subInProof_49 ι y).rankMeasure := by
    rw [cardIdentity_83, L2Filtration.measureIdentity_9, L2Filtration.measureIdentity_9, cardIdentity_119, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (RealValuedLattice.aEqB_3 ?_ (by rw [← L2Filtration.rankMeasure_Ici_eq_val_step, ← L2Filtration.rankMeasure_Ici_eq_val_step, law])).symm
  refine L2Filtration.stepBoundInProof_5 (fun a b => ?_) c
  rw [stepIdentity_9, stepIdentity_9, stepIdentity_9, ← subSubmoduleEq]
  exact spanBound_2 (L2Filtration.stepBoundInProof_3 x y a b)

theorem valueEqZero_665 : subInProof_49 ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [stepIdentity_9, L2Filtration.stepEqBot, L2Filtration.stepEqBot]
  split_ifs
  exacts [subEqTop_3, subEqBot_8]

theorem atomInProof {x x' : M.F} (h : L2Filtration.IsOpposite x x') : L2Filtration.IsOpposite (subInProof_49 ι x) (subInProof_49 ι x') := by
  rw [L2Filtration.IsOpposite, ← lawCardIdentityEq, h, valueEqZero_665]

theorem xIdentity_28 (x : M.F) : subInProof_49 Unit x = x := L2Filtration.ext (funext fun a => nIdentity (x.step a))

theorem subIff_33 {x x' : M.F} (h : L2Filtration.IsOpposite x x') : ∃ E : Set M.toSubmoduleSystem.subalgebraEnd,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') S ↔ ∀ e ∈ E, S.subInProof_3 e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.rankMeasure {a} = 0) => mulEqSub (h.isComplLinearMap ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.subInProof_3 (e a ha) ≤ S ↔ S = S ⊓ (subInProof_49 ι x).step a ⊔ S ⊓ (subInProof_49 ι x').step (-a) := fun ι _ S a ha => by
    rw [subIff_10 (he a ha), subIdentity_68, subIdentity_68 (1 - e a ha), h₁, h₂, stepIdentity_9, stepIdentity_9]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((atomInProof h).sEqStep_2 S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [cardIdentity_83, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [cardIdentity_83, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem subIffSub {x x' : M.F} (h : L2Filtration.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') S) : L2Filtration.PairingsCancelAt (subInProof_49 κ x) (subInProof_49 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := subIff_33 h
  refine (hE κ _).2 fun e he => ?_
  rw [subtypeSubmoduleEq]
  exact Sub.monoIdentity t ((hE ι S).1 hS e he)

theorem comapSubmodule_13 {x x' : M.F} (h : L2Filtration.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : L2Filtration.PairingsCancelAt (subInProof_49 κ x) (subInProof_49 κ x') S) : L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') (S.comap t) := by
  obtain ⟨E, hE⟩ := subIff_33 h
  refine (hE ι _).2 fun e he => ?_
  rw [← comapSubmoduleIff, ← subtypeSubmoduleEq]
  exact (monotoneLLe e (comapSubmoduleLeB t S)).trans ((hE κ S).1 hS e he)

theorem genXIdentity {x x' : M.F} (h : L2Filtration.IsOpposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, L2Filtration.PairingsCancelAt x x' U)
    {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') S := by
  induction hS with
  | gen hU => rw [xIdentity_28, xIdentity_28]; exact h𝒰 _ hU
  | bot => exact (atomInProof h).supClosedInclusion.1
  | inf _ _ a b => exact (atomInProof h).supClosedInclusion.2.2.2.1 a b
  | sup _ _ a b => exact (atomInProof h).supClosedInclusion.2.2.1 a b
  | map t _ a => exact subIffSub h t a
  | comap t _ a => exact comapSubmodule_13 h t a

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory

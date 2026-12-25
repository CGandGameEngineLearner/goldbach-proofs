module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.AMemIntermediateField
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.MvPolynomialEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittExtensionAxioms.ExistsAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.FinsuppSingle
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.MaxIdentity

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : aevalIdentity_3 (insert β T) = Pi.single β 1 + aevalIdentity_3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [aevalIdentity_3, e, h]
  · simp [aevalIdentity_3, e]

namespace CardSubMembershipCondition
variable (d : CardSubMembershipCondition ζ κ j E)

private theorem insertIdentity_4 (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionRingSubring ζ j E z (aevalIdentity_3 (insert β T)) 0 = (d.prodIdentity_5 β (z β)).up ⊞₂ fractionRingSubring ζ j E z (aevalIdentity_3 T) 0 := by
  rw [← d.singleEqProdIdentity_2, ← d.addIdentity_143, insertEqSingle h, add_zero]

include d in
private theorem inductionOnEmptyEq_2 {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    fractionRingSubring ζ j E z (aevalIdentity_3 T) 0 = fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.aevalEqU z fun _ => le_rfl).trans (d.aevalEqU z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.insertIdentity_4 z hβ, d.insertIdentity_4 z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem mvPolynomialIffMatrix (β β' : σ) (h : β ≠ β') (w w') :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').up ∧ (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').totalDegreeIffEval := d.prodIdentity_15 h w w'

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D c)

private def overInProof_8 (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) : (mvPolynomialMatrix W.M)ˣ :=
  valInvMulIdentity d.mvPolynomialIffMatrix (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem overIdentity_5 (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) : (overInProof_8 u ξ).1 = univToList fun β => ((u β).U (ξ β)).1 := rfl
private theorem overIdentity_4 (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) : (overInProof_8 u ξ)⁻¹.1 = univToList fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem overEqOne : overInProof_8 u 0 = 1 := Units.ext (by simp only [overIdentity_5, Pi.zero_apply, PrimeZModWittVectorStabData.U_zero]; exact oneIdentity_48)

private theorem cellOverGt {f : σ → WittVector p (intermediateFieldAlgebraicClosure p) → mvPolynomialMatrix W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → mvPolynomialMatrix W.M}
    (hf : ∀ β ξ, Over (d.prodIdentity_5 β) (f β ξ)) (grImpl : ∀ β, IsLocalRingIdealCondition (d.prodIdentity_5 β 0) D (f β) (co β)) :
    d.aMemIntermediateField.SubalgebraEndSupportCondition D fun ξ => univToList fun β => f β (ξ β) := fun k k' => by
  have cell := d.aMemIntermediateField.maxIdentity_11 d.cellIff_2.hCellEqProdIdentity d.cellIff_2.hCellEqProdIdentity_2 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.prodIdentity_5 β) ((d.prodIdentity_5 β 0).degreeOfEqMinpoly p D (k β)) := fun _ _ => .instMulIdentityCard 0 _
  obtain ⟨x, wt, val⟩ := prodMemAddSubmonoid (fun β => (grImpl β).mulMemAddSubmonoid (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mulIdentity_210 d.mvPolynomialIffMatrix (pr k') fun β => hf β _,
      mulIdentity_210 d.mvPolynomialIffMatrix (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem stabOver {S : W.M.Sub Unit} (h : ∀ β w, (d.prodIdentity_5 β w).MeasurableSetCellCondition S) (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) :
    Stab (overInProof_8 u ξ).1 S := stabProd (fun β => (u β).stabInProof_10 _ (h β)) _

private theorem commuteOver (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (overInProof_8 u ξ).1 (d.aMemIntermediateField.e (morGt ⁻¹' F)) :=
  d.aMemIntermediateField.commuteInProof_16 (measurableMorGt hF) (stabOver u (fun β w => d.prodIdentityCell β w hF) ξ)
    (stabOver u (fun β w => d.prodIdentityCell β w hF.compl) ξ)

private theorem cellIdentity_14 (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).subInProof_3 (overInProof_8 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.cellIff_2.hCellEqStep, ← d.singleIdentity_38 0]
  exact aEqB_4 (stabOver u (fun β' w => d.lamInProof_4 β' w 0 rfl a) ξ) (appIdentitySubalgebraEnd _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem overProdIdentity (ξ ε : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) :
    LocSubmoduleCondition_2 ((overInProof_8 u ε)⁻¹ * (overInProof_8 u ξ)⁻¹ * overInProof_8 u (ξ + ε)).1 (d.prodIdentity_5 β 0).up (d.prodIdentity_5 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) β, Over (d.prodIdentity_5 β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).fderivIdentity
  rw [Units.val_mul, Units.val_mul, overIdentity_4, overIdentity_4, overIdentity_5, mulIdentity_210 d.mvPolynomialIffMatrix (inv ε) (inv ξ),
    mulIdentity_210 d.mvPolynomialIffMatrix (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine prodInProof_3 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (subgroupSubIff.1 ((u β').castGtDistinct (ξ β') (ε β'))).1
  · have comapBoundZeroLeOneLe := fun a w => (d.prodIdentity_15 h w 0).1 a
    refine (LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => ?_).mono (by positivity)
    exact (((u β').stabInProof_3 _ (comapBoundZeroLeOneLe a)).mul ((u β').stabInProof_3 _ (comapBoundZeroLeOneLe a))).mul ((u β').stabInProof_10 _ (comapBoundZeroLeOneLe a))

private theorem offIteEqRight {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : LocSubmoduleCondition_2 ((u β).U (z' β)).1 (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0) (c / (p : ℝ) ^ D) := by
  have sumMemSubmodule_2 : ∀ T : Finset σ, β ∉ T → LocSubmoduleCondition_2 ((u β).U (z' β)).1 (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0) 0 :=
    fun T hT => by
    rw [d.inductionOnEmptyEq_2 (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .subZeroSubmoduleSystem fun a => (u β).stabInProof_10 _ fun w => d.lamInProof_4 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, d.insertIdentity_4 z (T.notMem_erase β), d.insertIdentity_4 z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (subgroupSubIff.1 ((u β).pt (z' β))).1.box (sumMemSubmodule_2 _ (T.notMem_erase β))
  · exact (sumMemSubmodule_2 T hβ).mono (by positivity)

private theorem prodGt_25 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    LocSubmoduleCondition_2 (l.map fun β => ((u β).U (z β)).1).prod (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E (fun β => if β ∈ l then z β else 0) (aevalIdentity_3 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => Stab.ackMembership ((fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := offIteEqRight u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem overWittVector (z : σ → ℤ) (T : Finset σ) : LocSubmoduleCondition_2 (overInProof_8 u (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)).1 (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0)
    (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := prodGt_25 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end CardSubMembershipCondition

theorem CardSubMembershipCondition.existsAtTop (d : CardSubMembershipCondition ζ κ j E) (hp : p ≠ 2) : ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (SubalgebraEndPolyMeasurableSetCell d.aMemIntermediateField D c) := by
  choose c hc using fun β => existsAtTop_2 hp (d.b.X β) (d.b.logLeNatAbs β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := overInProof_8 u
            zero := overEqOne u
            poly := cellOverGt (fun β => (u β).over) fun β => (u β).submoduleIdentity
            hGt_5 := cellOverGt (fun β ξ => ((u β).over ξ).fderivIdentity) fun β => (u β).hGt_6
            measurableSetCommute := fun ξ _ => commuteOver u ξ
            hCellIdentity_3 := cellIdentity_14 u
            castGtDistinct := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ overWittVector u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.cellIff_2.hCellEqProdIdentity β a)).trans_le
    ((overProdIdentity u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.cellIff_2.hCellEqProdIdentity β _).symm)

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

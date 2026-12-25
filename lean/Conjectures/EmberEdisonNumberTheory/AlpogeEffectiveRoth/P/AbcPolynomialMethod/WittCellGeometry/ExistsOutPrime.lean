module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.ClosedConditionDimCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.MemLiftValues

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem cardEqNcard (j s : B → ℕ) :
    Fintype.card (submoduleInProof_39 p j s) = {I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) | ∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card]
  unfold submoduleInProof_39
  exact Nat.card_coe_set_eq
    {I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) |
      ∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I β ≤ s β}

private theorem cardPos_11 (j s : B → ℕ) : 0 < Fintype.card (submoduleInProof_39 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WittCoordinatePolynomials.mapDomainEqDegree]⟩⟩

theorem existsOutPrime_2 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (w : SubReadSurjReadData M j c), Nonempty (LiftSubLiftInfCellData w s η) := by
  obtain ⟨s, castNonnegDivNonneg⟩ := ncardBound_4 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← cardEqNcard j s, ← cardEqNcard j fun β => s β + c * p ^ j β] at castNonnegDivNonneg
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (submoduleInProof_39 p j s) := Nat.cast_pos.2 (cardPos_11 j s)
  obtain ⟨C⟩ := algebraicNumbersEqConj w s
  obtain ⟨Z⟩ : Nonempty (ProbabilityTheoryRepMemTheory.FieldCharZeroCharZeroData C.𝕄 (Fintype.card (submoduleInProof_39 p j s) : ℝ)⁻¹) :=
    ProbabilityTheoryRepMemTheory.tendstoDistinctRep C.𝕄 (Fintype.card (submoduleInProof_39 p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (cardPos_11 j s).ne'))
  obtain ⟨a, ha⟩ := ProbabilityTheoryRepMemTheory.existsRepIdentitySubmoduleIdentity C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.infinitePlaceEqFinrank, lift_top := Z.liftEqCastSucc
            hLiftBound S := ?_, logLePow S := ?_, liftBound := ha.liftBound bound, liftLePow := ha.liftLePow bound, move := ha.move }⟩
  ·
    let incl : submoduleInProof_39 p j s → submoduleInProof_39 p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.depLeLift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ rank S := ENNReal.toReal_nonneg
    refine (Z.liftLeDep (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 castNonnegDivNonneg) nonneg

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

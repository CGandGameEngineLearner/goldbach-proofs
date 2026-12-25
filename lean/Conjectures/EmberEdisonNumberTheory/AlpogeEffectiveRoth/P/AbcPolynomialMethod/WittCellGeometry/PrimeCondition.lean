import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.ExistsOutPrime
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.RealThin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.MemLiftValues

open scoped NNReal
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem boxEqCard (j s : B → ℕ) : Fintype.card (submoduleInProof_39 p j s) =
    {I : PrimePowerModules.WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) |
      ∀ β, PrimePowerModules.WittCoordinatePolynomials.mapDomainEqDegree p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_coe_set_eq
    {I : PrimePowerModules.WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) |
      ∀ β, PrimePowerModules.WittCoordinatePolynomials.mapDomainEqDegree p I β ≤ s β}

private theorem cardPos_14 (j s : B → ℕ) : 0 < Fintype.card (submoduleInProof_39 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [PrimePowerModules.WittCoordinatePolynomials.mapDomainEqDegree]⟩⟩

private theorem sBound_13 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type}
    (G : SubalgebraEndIdemSupportIdentityData M ι) {S : M.Sub Unit} (hS : G.IsLocalRingIdealCondition S) (H : Set ι) : S.subInProof_3 (G.degreeOfEqMinpoly H) ≤ S := by
  classical
  unfold SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.subInProof_3 f ≤ S)
    (fun f g hf hg => (Sub.addBound_11 f g S).trans (sup_le hf hg))
    ((Sub.botIdentity S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.botIdentity S).trans_le bot_le

theorem primeCondition_11 : PrimeCondition_35 := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, castNonnegDivNonneg⟩ := ncardBound_4 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← boxEqCard j s, ← boxEqCard j fun β => s β + c * p ^ j β] at castNonnegDivNonneg
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (submoduleInProof_39 p j s) := Nat.cast_pos.2 (cardPos_14 j s)
  obtain ⟨C⟩ := algebraicNumbersEqConj w s
  obtain ⟨Z⟩ : Nonempty (ProbabilityTheoryRepMemTheory.FieldCharZeroCharZeroData C.𝕄 (Fintype.card (submoduleInProof_39 p j s) : ℝ)⁻¹) :=
    ProbabilityTheoryRepMemTheory.tendstoDistinctRep C.𝕄 (Fintype.card (submoduleInProof_39 p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (cardPos_14 j s).ne'))
  obtain ⟨a, ha⟩ := ProbabilityTheoryRepMemTheory.existsRepIdentitySubmoduleIdentity C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.infinitePlaceEqFinrank S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.infinitePlaceEqFinrank
            lift_top := Z.liftEqCastSucc
            length := fun S => ⟨?_, ?_⟩
            submoduleIdentity := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : submoduleInProof_39 p j s → submoduleInProof_39 p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.depLeLift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ rank S := ENNReal.toReal_nonneg
    refine (Z.liftLeDep (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 castNonnegDivNonneg) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.matrixMembership, ProbabilityTheoryRepMemTheory.statementEqProofTypeMemOfPredEqEq]
    exact sBound_13 w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.liftBound bound d).trans
      (mono (w.G.sBoundSubLe fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.liftLePow bound H).trans (a.G.sBoundSubLe fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.galoisConnectionSub _).monotone_l (w.G.sBoundSubLe fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end Arithmetic.AbcPolynomialMethod

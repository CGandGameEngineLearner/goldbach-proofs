module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.MatrixMembershipRepIdealSpanRepMem

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ}
  {w : SubReadSurjReadData M j c} {s : B → ℕ} {C : ClosedConditionDimCondition_2 w s} {r : ℝ} {Z : FieldCharZeroCharZeroData C.𝕄 r} {a : SubalgebraEndRepCellData Z.N j}

namespace MatrixMembershipRepIdealSpanRepMem
variable (ha : MatrixMembershipRepIdealSpanRepMem C Z a)
include ha

theorem rangeNonneg {d : B → ℕ} {y : Z.N.toSubmoduleSystem.W} (hy : (fun _ : Unit => y) ∈ (a.G.intermediateFieldGt {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.intermediateFieldGt {h | repMem I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [iffInterIdentityInterSelf, a.G.inlIdentitySumEqSingleEq] at hy
  rw [← fixed, ha.matrixMembership, statementEqProofTypeMemOfPredEqEq]
  exact disjointComplRightMem _ _ _

theorem liftBound {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.intermediateFieldGt {d} ≤ Z.lift (w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.sBoundSubLe ?_ (ha.rangeNonneg hy I)
  rintro h rfl - β
  exact ⟨(powLeRepMem I h β).1, (powLeRepMem I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem liftLePow {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.intermediateFieldGt H) ≤
    a.G.intermediateFieldGt {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine disjointComplRightUnionComplSelfMem a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | repMem I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(powLeRepMem I h β).1, (powLeRepMem I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.matrixMembership, statementEqProofTypeMemOfPredEqEq, ← (iffInterIdentityInterSelf w.G).1 ((Z.mem_lift _ y).1 hy I), interIdentity_4, empty, emptyEqZero, map_zero]
  rfl

theorem move (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (d : B → ℕ) : (a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan a.T ε) ≤
    Z.lift ((w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).subInProof_3 (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.sBoundSubLe ?_ (ha.rangeNonneg hy I)
    rintro h rfl - β
    exact (powLeRepMem I h β).1
  have values : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p),
      (fun _ : Unit => mvPolynomialMonomial ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((idealSpan a.T ε).1 (y ())) I)) ∈
        (w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [mapSumMapSmulGt, ha.val]
    refine hiLinearMapMem w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (sumSumMemMem low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.castGtDistinct ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, xIdentityValuesMem w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end MatrixMembershipRepIdealSpanRepMem

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory

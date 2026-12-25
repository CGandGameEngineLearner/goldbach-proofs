module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod

@[expose] public section

open scoped ENNReal

noncomputable section

namespace ArithmeticProofFramework.AddNeTopToRealLeAddTheory
open ClosedSubmoduleSystem SubalgebraIsFractionRingCondition

variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem relDistinct_4 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.subInProof φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (relDistinct_2 ho hφ) (T.relBound S le_sup_right)

theorem relBound_47 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.subInProof φ Z) ≤ T.rel X (T.subInProof φ Y) + T.rel Y (T.subInProof φ Z) := by
  refine (T.relBound_2 X (T.subInProof φ Y) _).trans_eq (congrArg _ ?_)
  rw [subInProof, sup_comm]
  exact T.relIdentity_9 le_sup_right Y

theorem relBound_23 (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.relBound_2 B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.relBound_19 S S' X)))

private theorem relBound_14 (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.relBound_2 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.relBound_7 X Y Y') le_rfl

private theorem relEqENNReal_26 (h : T.IsPure S) (hφ : 0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.localRank S) := by
  rw [← eNNRealIdentity_3 h.2.1 hφ, (mulIdentity_63 h.1 h.2.1).1 h φ hφ]

private theorem valueNonneg_36 (S : T.Sub ι) : 0 ≤ T.localRank S := ENNReal.toReal_nonneg

private theorem relIdentity_91 (h : T.IsPure S) (h' : T.IsPure S') (hB : T.IsPure B)
    (rk : T.localRank B + T.localRank (S ⊓ S') = T.localRank S + T.localRank S') (hφ : 0 ≤ φ) :
    T.rel B (T.scale φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.scale φ (T.o.pow ι)) =
      T.rel S (T.scale φ (T.o.pow ι)) + T.rel S' (T.scale φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (valueNonneg_36 X)
  rw [relEqENNReal_26 h hφ, relEqENNReal_26 h' hφ, relEqENNReal_26 hB hφ, relEqENNReal_26 (h.degreeOfLeN h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem relBound_35 (h : T.IsPure S) (h' : T.IsPure S') (hB : T.IsPure B)
    (rk : T.localRank B + T.localRank (S ⊓ S') = T.localRank S + T.localRank S') (hφ : 0 ≤ φ) :
    T.rel (T.subInProof φ S ⊓ T.subInProof φ S') (T.subInProof φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := relIdentity_18 (S := T.subInProof φ S ⊓ T.subInProof φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have cNePow := T.relIdentity_5 (A := T.subInProof φ S) (B := T.subInProof φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, subInProof, subInProof, T.relIdentity, T.relIdentity, ← sup_sup_distrib_right, T.relIdentity,
    ← relIdentity_91 h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (relDistinct_2 (h.degreeOfLeN h').2.1 hφ)] at cNePow
  have triangle := T.relBound_2 B (S ⊔ S') (T.scale φ (T.o.pow ι))
  rw [cNePow, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (relDistinct_2 (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem relBound_36 (h : T.IsPure S) (h' : T.IsPure S') (hB : T.IsPure B)
    (rk : T.localRank B + T.localRank (S ⊓ S') = T.localRank S + T.localRank S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.subInProof φ (S ⊓ S')) ≤ T.rel X (T.subInProof φ S) + T.rel X (T.subInProof φ S') + T.rel B (S ⊔ S') :=
  (T.relBound_2 X (T.subInProof φ S ⊓ T.subInProof φ S') _).trans
    (add_le_add (relBound_14 X _ _) (relBound_35 h h' hB rk hφ))

theorem eNNRealLeRel (h' : T.IsPure S') (hB : T.IsPure B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.localRank B - T.localRank S')) ≤ T.rel S (T.subInProof φ S') + T.rel B (S ⊔ S') := by
  have split := relIdentity_18 le φ
  rw [relEqENNReal_26 hB hφ, relEqENNReal_26 h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (valueNonneg_36 S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.subInProof φ S') = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using relBound_23 B S S' (T.subInProof φ S')

end ArithmeticProofFramework.AddNeTopToRealLeAddTheory

import Conjectures.Goldbach.Ogp06SquareMobius.RP.M20
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M02

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M21.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
-- Reopen Mathlib names before entering the local namespace.
open WeierstrassCurve
open RamanujanPetersson
namespace OgpMobiusProof
-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Geometric.Count.TorsionOrder
section
noncomputable section
namespace RamanujanPeterssonGeneral
open WeierstrassCurve.Affine
section
variable {K : Type*} [Field K] [DecidableEq K] {a b : K}
lemma tnf_negY (x y : K) : (tnf a b).toAffine.negY x y = -y - a * x - b := by
  simp [WeierstrassCurve.Affine.negY, tnf]
lemma tnf_b_ne_zero (h : (tnf a b).Δ ≠ 0) : b ≠ 0 := by
  rintro rfl
  apply h
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, tnf]
lemma tnf_add_some {x₁ y₁ x₂ y₂ x y : K} {h₁ : (tnf a b).toAffine.Nonsingular x₁ y₁}
    {h₂ : (tnf a b).toAffine.Nonsingular x₂ y₂}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (tnf a b).toAffine.negY x₂ y₂))
    (hx : (tnf a b).toAffine.addX x₁ x₂ ((tnf a b).toAffine.slope x₁ x₂ y₁ y₂) = x)
    (hy : (tnf a b).toAffine.addY x₁ x₂ y₁ ((tnf a b).toAffine.slope x₁ x₂ y₁ y₂) = y) :
    ∃ h, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x y h := by
  rw [Point.add_some hxy]
  subst hx hy
  exact ⟨_, rfl⟩
variable (h : (tnf a b).Δ ≠ 0)
include h
lemma two_smul_origin :
    ∃ h2, (2 : ℕ) • tnfOrigin a b h = Point.some (-b) (a * b - b) h2 := by
  have hb := tnf_b_ne_zero h
  rw [two_nsmul, tnfOrigin]
  have hy : (0 : K) ≠ (tnf a b).toAffine.negY 0 0 := by
    rw [tnf_negY]; simpa using hb
  have hs : (tnf a b).toAffine.slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne rfl hy]; simp [tnf]
  refine tnf_add_some (fun hh => hy hh.2) ?_ ?_
  · rw [hs]; simp [WeierstrassCurve.Affine.addX, tnf]
  · rw [hs]; simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, tnf, tnf_negY]
lemma three_smul_origin :
    ∃ h3, (3 : ℕ) • tnfOrigin a b h = Point.some (1 - a) (a - b - 1) h3 := by
  have hb := tnf_b_ne_zero h
  obtain ⟨h2, e2⟩ := two_smul_origin h
  have : (3 : ℕ) • tnfOrigin a b h = tnfOrigin a b h + (2 : ℕ) • tnfOrigin a b h := by
    rw [← succ_nsmul']
  rw [this, e2, tnfOrigin]
  have hx : (0 : K) ≠ -b := fun e => hb (by linear_combination e)
  have hs : (tnf a b).toAffine.slope 0 (-b) 0 (a * b - b) = 1 - a := by
    rw [slope_of_X_ne hx]; field_simp; ring
  refine tnf_add_some (fun hh => hx hh.1) ?_ ?_
  · rw [hs]; simp [WeierstrassCurve.Affine.addX, tnf]; ring
  · rw [hs]
    have : (tnf a b).toAffine.addX 0 (-b) (1 - a) = 1 - a := by
      simp [WeierstrassCurve.Affine.addX, tnf]; ring
    simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, this, tnf, tnf_negY]
    ring
lemma origin_ne_zero : tnfOrigin a b h ≠ 0 := by
  simp [tnfOrigin]
theorem five_iff : addOrderOf (tnfOrigin a b h) = 5 ↔ b = a - 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [addOrderOf_eq_prime_iff]
  obtain ⟨h2, e2⟩ := two_smul_origin h
  obtain ⟨h3, e3⟩ := three_smul_origin h
  have h5 : (5 : ℕ) • tnfOrigin a b h = (2 : ℕ) • tnfOrigin a b h + (3 : ℕ) • tnfOrigin a b h := by
    rw [← add_nsmul]
  rw [h5, add_eq_zero_iff_eq_neg, e2, e3, Point.neg_some, Point.some.injEq, tnf_negY]
  simp only [origin_ne_zero h, ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨h1, -⟩
    linear_combination -h1
  · intro hb
    subst hb
    constructor <;> ring
end
end RamanujanPeterssonGeneral
end
end
-- RamanujanPetersson.EllipticCurve.VariableChangeTrace
section
section
namespace RamanujanPetersson
open WeierstrassCurve WeierstrassCurve.Affine
section
variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)
lemma equation_variableChange_iff (x y : F) :
    (C • W).toAffine.Equation x y ↔ W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]
  simp only [Units.val_inv_eq_inv_val]
  have key : ∀ A B : F, B = (C.u : F) ^ 6 * A → (A = 0 ↔ B = 0) := by
    intro A B h
    rw [h]; simp [hu]
  apply key
  field_simp
  ring
variable [W.IsElliptic]
noncomputable def pointEquivVariableChange : (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        (equation_iff_nonsingular.mp
          ((equation_variableChange_iff W C x y).mp (equation_iff_nonsingular.mpr h)))
  invFun
    | .zero => .zero
    | .some X Y h => .some ((C.u : F)⁻¹ ^ 2 * (X - C.r))
        ((C.u : F)⁻¹ ^ 3 * (Y - C.t - C.s * (X - C.r)))
        (equation_iff_nonsingular.mp
          ((equation_variableChange_iff W C _ _).mpr (by
            have hu : (C.u : F) ≠ 0 := C.u.ne_zero
            have e1 : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (X - C.r)) + C.r = X := by
              field_simp; ring
            have e2 : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (Y - C.t - C.s * (X - C.r))) +
                (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (X - C.r)) + C.t = Y := by
              field_simp; ring
            rw [e1, e2]
            exact equation_iff_nonsingular.mpr h)))
  left_inv P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [Point.some.injEq]
      constructor <;> field_simp <;> ring
  right_inv P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => rfl
    | some X Y h =>
      simp only [Point.some.injEq]
      constructor <;> field_simp <;> ring
end
theorem traceFrob_variableChange {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] (C : WeierstrassCurve.VariableChange F) :
    traceFrob (C • W) = traceFrob W := by
  unfold traceFrob
  rw [Nat.card_congr (pointEquivVariableChange W C)]
end RamanujanPetersson
end
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open Classical in
theorem levelPointCount_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) {N : ℕ} (hN1 : N ≠ 1) :
    levelPointCount W N =
      (Finset.univ.filter fun xy : K × K => OrdAt W N xy.1 xy.2).card := by
  unfold levelPointCount
  rw [natCard_point_pred W (fun P => addOrderOf P = N)
    (fun P hP h0 => hN1 (by rw [h0, addOrderOf_zero] at hP; omega))]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
end RamanujanPeterssonGeneral

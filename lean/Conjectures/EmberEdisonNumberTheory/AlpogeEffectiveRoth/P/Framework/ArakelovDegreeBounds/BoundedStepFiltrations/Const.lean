module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace BinaryForms.IsIntegerStepWithin
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z : M.F} {r r' : ℕ}

theorem existsComputableEffectiveCase (h : IsIntegerStepWithin z r) : z.LowStepFtopData r where
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem lowLeRfl (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.LowStepFtopData r) : IsIntegerStepWithin z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem lamInProof_2 (h : IsIntegerStepWithin z r) (le : r ≤ r') : IsIntegerStepWithin z r' := lowLeRfl h.1 (h.existsComputableEffectiveCase.mono (Nat.cast_le.2 le))

theorem stepEqIoc (h : IsIntegerStepWithin z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (supportMonomialIff.2 h).stepEqIoc one_pos χ h₀ h₁ (r := r) (by simp)

theorem castAddBox {y : M.F} (hy : IsIntegerStepWithin y r) (hz : IsIntegerStepWithin z r') : IsIntegerStepWithin (y ⊞₂ z) (r + r') :=
  supportMonomialIff.1 (Nat.cast_add (R := ℝ) r r' ▸ (supportMonomialIff.2 hy).box one_pos (supportMonomialIff.2 hz))
end BinaryForms.IsIntegerStepWithin

namespace ArithmeticGaussianGeometry.SubmoduleSubmoduleConditionCondition_2
variable {A : ArithmeticGaussianGeometry} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem lamInProof_2 (h : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (le : c ≤ c') : A.SubmoduleSubmoduleConditionCondition_2 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.lamInProof_2 (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c' z) : A.SubmoduleSubmoduleConditionCondition_2 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.castAddBox (hz J).2⟩

theorem valuationStrictBound (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (g : ℕ → renamingGroup MixedAlphabetIndex) : A.SubmoduleSubmoduleConditionCondition_2 lam c fun J => A.toGaussianGeometry.actFiltration (g J) (y J) :=
  fun J => ⟨(hy J).1.valuationStrictBound _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (SubmoduleSystem.Hom.appEqTop _), (congrArg _ (hy J).2.2.2).trans (SubmoduleSystem.Hom.appEqBot _)⟩

theorem const (A : ArithmeticGaussianGeometry) (lam : ℕ → ℕ) : A.SubmoduleSubmoduleConditionCondition_2 lam 1 fun J => L2Filtration.const (lam J) := fun J => by
  refine ⟨by simpa only [L2Filtration.natAbsEqConst] using IsFiniteStepGenerated.aevalIff.natAbsInProof (lam J), .lowLeRfl (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [L2Filtration.constEqBot, this]
  · exact fun a ha => L2Filtration.constEqTop_2 (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => L2Filtration.constEqBot_3 (by simpa using ha)

theorem existsComputableEffectiveCase (h : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).LowStepFtopData c := by
  refine ((h J).2.existsComputableEffectiveCase.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end ArithmeticGaussianGeometry.SubmoduleSubmoduleConditionCondition_2

theorem L2Filtration.stepIdentity_33 {L : Type*} [CompleteRankLattice L] {n : ℕ} (hn : n ≠ 0) (y : L2Filtration L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [L2Filtration.stepBoundInProof (by simpa using hn)]
  simp

end ArithmeticProofFramework

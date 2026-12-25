import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.Comp

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (idealMvPowerSeries K (depInProof r n))}

private theorem mapAddAddMem {θ : ℝ} {A B : idealMvPowerSeries K (depInProof r n)} (hA : ArithmeticCondition_40 p q θ A) (hB : ArithmeticCondition_40 p q θ B) :
    ArithmeticCondition_40 p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem idealSumMem {s t : ℝ} {A B : idealMvPowerSeries K (depInProof r n)} (hA : ArithmeticCondition_40 p q s A) (hB : ArithmeticCondition_40 p q t B) :
    ArithmeticCondition_40 p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [mulEqHasAntidiagonal]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hdegImpl : asIdealEqP p 1 x.1 + asIdealEqP p 1 x.2 = asIdealEqP p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, mLeAdd]
  by_cases h₁ : asIdealEqP p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem baseExistsEqAddOfLe : PrimeIdealCondition := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ idealDep p c Q, ArithmeticCondition_40 p q δ A := fun A hA I hI =>
    hq (FinsuppWeightTheory.idealDepBound (by linarith) Q (FinsuppWeightTheory.idealDepMembership hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : ArithmeticCondition_40 p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => idealSumMem (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => mapAddAddMem hx hy
    convert h using 2
    push_cast
    ring

end Arithmetic.WittCoordinateVanishing

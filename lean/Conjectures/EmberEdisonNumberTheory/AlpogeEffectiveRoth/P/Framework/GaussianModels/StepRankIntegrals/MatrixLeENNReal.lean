module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.Local
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.HpurePure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem PowerInvariantGaussianModel.matrixLeENNReal (Z : PowerInvariantGaussianModel) (D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.massRep.stepSubspaces) (h0 : S 0 = BinaryForms.piSubspace U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ SubmoduleSystem.Sub.columnImage (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, IsRowAllocation (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FiniteMassSubmoduleSystem.rank (U j)) fun i : Fin n => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (D ℓ).R.T.rel ((D ℓ).grpOverPrimes_2.grpOver (S (i + 1)))
        ((D ℓ).grpOverPrimes_2.grpOver (S i) ⊔ SubmoduleSystem.Sub.columnImage (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext e
  have h : SupCommLeSupOfLeLeftTheory.MatrixSubStepIntervalIntegralData (fun j => Z.F (x j)) b v S := ⟨h0.trans (SupCommLeSupOfLeLeftTheory.supportMonomialEqMatrix_2 _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := SupCommLeSupOfLeLeftTheory.eNNRealBound_5 (A := Finset Nat.Primes × Set.Ioi (0 : ℝ))
    (h.elimEqCard_2 Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) * SupCommLeSupOfLeLeftTheory.relGrpOver_10 (D ℓ) v S a.2)
    fun a ε hε => SupCommLeSupOfLeLeftTheory.eNNRealBound_7 hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (SupCommLeSupOfLeLeftTheory.tendstoGt_18 (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ hValuePos_4 using le (P, ⟨ϑ, hValuePos_4⟩)

end ArithmeticProofFramework

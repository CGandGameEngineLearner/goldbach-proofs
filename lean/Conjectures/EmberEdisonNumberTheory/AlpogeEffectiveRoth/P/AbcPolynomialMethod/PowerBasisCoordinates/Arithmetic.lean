import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ExistsPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.MvPolynomialEqNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.MvPolynomialEqAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.WittVectorEqNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.MulLtAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.WittVectorSubfield
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory


theorem arithmeticInProof_72 : Arithmetic.BlockSizeCardCondition explicitBounds_14 := by
  refine ⟨powBoundInProof_260, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk hn0Impl hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ hJImpl hz hρ hu hM hMJ
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := existsPolynomial_4 F d hF
  obtain ⟨Nf, hTotalDegreeLeD, arithmeticCoeff_2, hEvalEqNorm⟩ := mvPolynomialEqNorm_3 hT
  have hQ : (0 : ℝ) < ((Q + 1) * explicitBounds_14 k : ℕ) := by
    have : 0 < explicitBounds_14 k := by
      unfold explicitBounds_14 explicitBounds_13; positivity
    positivity
  obtain ⟨ρ', normInProof_3, arithmeticInProof_374, finiteIndexInProof_51⟩ :=
    mvPolynomialEqAeval_13 hT k ρ (J / ((Q + 1) * explicitBounds_14 k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, hDvdMulOfDvdLeft_4, hkp, hvan⟩ := mulLtAdd_2 F d ι κ n s k J₀ Q θ f Δ co
    Nf ρ' J z ρ u g τ γ M hT hdk hn0Impl hnk hTotalDegreeLeD arithmeticCoeff_2 hEvalEqNorm normInProof_3 arithmeticInProof_374 finiteIndexInProof_51 hC hJ₀ hJImpl hz hρ hu
    hM hMJ
  have integerInProof_22 : ¬ (p : ℤ) ∣ Δ := fun h => hDvdMulOfDvdLeft_4 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := wittVectorEqNorm hT p integerInProof_22
  refine ⟨p, hp, σ, fun h => hDvdMulOfDvdLeft_4 (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    wittVectorSubfield_12 hT hEvalEqNorm (fun i => (hρ i).1) finiteIndexInProof_51 integerInProof_22 hσ hvan⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (powBoundInProof_260 k) |>.trans_lt hkp

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

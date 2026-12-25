module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.AddSubmonoid
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Below
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.MonoHs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

open AddSubmonoidBddBelowTheory in
theorem existsLogLogPos (I : Finset BinaryIndex) (E : Finset ℝ) (J : ColumnFunctional BinaryIndex) (haddImpl : IsAdmissibleLocalCondition I E J)
    (hdiag : LocalWittVectorCondition I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → ColumnFunctional BinaryIndex)
    (hq : ∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (q ℓ) J ℓ ∧ IsAdmissibleLocalCondition_3 I E (q ℓ) ∧ IsAdmissibleLocalCondition_4 I E (q ℓ)) (hstar : IsAdmissibleLocalCondition_2 I E J P q) :
    ∃ Δ : ℕ → ColumnFunctional BinaryIndex, (∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (Δ ℓ) J ℓ ∧ IsAdmissibleLocalCondition I E (Δ ℓ) ∧ LocalWittVectorCondition I E (Δ ℓ)) ∧
      IsAdmissibleLocalCondition_2 I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, MatrixIsAdmissibleCondition I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have torsionPoints : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → PartitionPath BinaryIndex} (hx : ∀ j, LocalImpl I E (x j)) (β : ρ → ℝ),
      (AddSubmonoidBddBelowTheory.idealInclusion (isAdmissibleInProof hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        addSubmonoidInProof_7 haddImpl hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (FilteredColumnSystem.identitySystem x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨isAdmissibleInProof hx β⟩, rfl, hW ▸ belowWittVector hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (isAdmissibleInProof hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := sumBound_47 (B := addSubmonoidInProof_7 haddImpl hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => quotientOutInProof (q ℓ))
    (fun ℓ a b => a.adjoinEqTop fun hs => b.adjoinEqTop fun ht => by
      rw [idealInclusionIdentity_5, quotientOutIdentity (hmono ℓ), quotientOutIdentity (hmono ℓ), quotientOutIdentity (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.adjoinEqTop fun hs => by
      rw [idealInclusionIdentity_5, quotientOutIdentity (hmono ℓ), quotientOutIdentity (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.adjoinEqTop fun hs => by
      obtain ⟨x, β, hx, h⟩ := AddSubmonoidBddBelowTheory.tendstoBound_2 hs
      exact ⟨_, _, (torsionPoints hx β).1, fun ℓ => (quotientOutIdentity (hmono ℓ) _).trans_le ((torsionPoints hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (rLeLog.1 hstar _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [quotientOutIdentity (hmono ℓ)])
  let D' : ℕ → MvPolynomialSubringCondition I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => matrixInProof_282 (D' ℓ), fun ℓ hℓ => ?_, rLeLog.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨monoHs_2 (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, hsBetaReduce _, fun x β hx => ?_⟩
    refine (matrixEqIdealInclusion _ (isAdmissibleInProof hx β)).trans (rIdentity_3 hw (fun ℓ => ?_) (hB _ (torsionPoints hx β).1) _)
    rw [← matrixEqIdealInclusion (D ℓ) (isAdmissibleInProof hx β)]
    exact (idealInclusionZeroAddLe (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (isAdmissibleInProof hx β)).trans ((torsionPoints hx β).2 ℓ)
  · refine (hB (AddSubmonoidBddBelowTheory.idealInclusion hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, matrixEqIdealInclusion _ hs]

end ArithmeticProofFramework.FlatRealization

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

noncomputable section
namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic

private def mvPolynomialInProof_450 (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (EncodingVar r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

private theorem mvPolynomialLePow_10 (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (mvPolynomialInProof_450 r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : EncodingVar r, (X x : MvPolynomial (EncodingVar r) ℤ).totalDegree ≤ r ^ 2 + 1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ complexInProof_28 : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (EncodingVar r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

theorem aevalIdentityAeval_2 : PrimePlaceCarrierCondition := by
  intro p _ K _ r m v e
  set U := aevalIdentity p (fun _ : EncodingVar r => m + 1) K
  set z : Pt p (Fin 3) (idealMvPowerSeries K fun _ : EncodingVar r => m + 1) := fun l => aeval U
      (mvPolynomialInProof_450 r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [depEqCoeff]
    simp [hz, mvPolynomialInProof_450, U, aevalIdentity, succPos]
  · intro γ Q _ hQ
    have hzI : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : EncodingVar r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : EncodingVar r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        fun i => (depMembership_3 Finset.univ i m).of_eqImpl (by simp)
      have h := ArithmeticAllDegreesFormCondition.totalDegreeAeval SigDepTheory.monotoneDep zero_le_one hu
          (mvPolynomialLePow_10 r v e l)
      simpa using h
    have := SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) P
    have hmapImpl : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (depInProof 3 (m + 1)) z : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* _)
            (aevalIdentity p (depInProof 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => wittVectorIdentity_2 (K := K)
              (dep := depInProof 3 (m + 1)) z l
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (EncodingVar r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (EncodingVar r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (EncodingVar r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (placeCarrier p K r m v) =
        WittVector.truncate (m + 1) (aeval U (abcForm r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, mvPolynomialInProof_450]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    simp only [Pi.add_apply, Pt.map, sigInProof]
    fin_cases v <;> fin_cases i <;> simp [ArithmeticProofFramework.PrimePowerModules.sig] <;> simp only
        [hmapImpl, h0] <;> simp_all [abcForm]

end ExplicitBounds.EffectiveInequalities.RationalAbc

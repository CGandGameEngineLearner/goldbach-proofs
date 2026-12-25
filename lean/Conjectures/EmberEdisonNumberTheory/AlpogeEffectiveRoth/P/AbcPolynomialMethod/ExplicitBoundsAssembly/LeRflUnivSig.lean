import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector

namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem totalDegreeLePow (r : ℕ) (v : Fin 3) :
    (factorizationRelation r v).totalDegree ≤ r ^ 2 + 1 := by
  have hform : (abcForm r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [abcForm, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have hprodImpl : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (EncodingVar r) ℤ) ^
      ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (EncodingVar r) ℤ) ^
        ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (hform.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

private theorem univGt {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (aevalIdentity p (fun _ : ι => m + 1) K i) :=
  (depMembership_3 (p := p) (K := K) (dep := fun _ : ι => m + 1)
      (n := m + 1) Finset.univ i m).of_eqImpl (by simp)

private theorem univSig (v : Fin 3) (e : ℕ) (l : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depInProof 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
        (sigInProof p K m v e l) := by
  set z := aevalIdentity p (depInProof 3 (m + 1)) K
  have hm := SigDepTheory.monotoneDep (p := p) (dep := depInProof 3 (m + 1)) (K := K) (n := m + 1)
      (T := Finset.univ)
  have hA : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depInProof 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2) :=
    (((univGt p K m 1).pow e).mul (univGt p K m 2)).of_eqImpl (by push_cast; ring)
  have hB : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depInProof 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (univGt p K m 0).mono hm (by omega)
  have hC : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depInProof 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.existsCharZeroIsAlgClosed
  have hxo : sigInProof p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v,
      ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

private theorem univGt_7 (r : ℕ) (v : Fin 3) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : EncodingVar r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (placeCarrier p K r m v) :=
  (ArithmeticAllDegreesFormCondition.totalDegreeAeval (SigDepTheory.monotoneDep) zero_le_one (univGt p K m)
      (totalDegreeLePow r v)).of_eqImpl
    (by push_cast; ring)

end Prime

theorem leRflUnivSig : PrimeSubmoduleDepCondition_4 := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) (fun l => univSig p K m v e l) hP
    simpa using h
  · have h := SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) (fun l => univGt_7 p K m r l) hQ
    simpa using h

end ExplicitBounds.EffectiveInequalities.RationalAbc

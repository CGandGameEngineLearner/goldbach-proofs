import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.WittVectorMemMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

namespace Arithmetic.ChartVanishingPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem aevalIdentityMemMvPolynomial (g : ℕ → ℤ) {u : elimInr (depInProof 2 (m + 1)) → ℤ}
    (hu : ∀ v : elimInr (depInProof 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (aevalIdentity p (depInProof 2 (m + 1)) K l).coeff j ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (g j) := by
  rw [DepWittVectorTheory.aevalIdentityIdentity (dep := depInProof 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert WittVectorDegrees.mvPolynomialMembership_2 (R := K) u (DepWittVectorTheory.elimInrDep_4 l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (DepWittVectorTheory.elimInrDep_4 l j (Nat.lt_succ_of_le hj))).symm

private theorem arithmeticActionMemMvPolynomial_2 [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : elimInr (depInProof 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : elimInr (depInProof 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (v : elimInr (depInProof 2 (m + 1))) :
    (WittVectorDegrees.arithmeticActionImpl B' (aevalIdentity p (depInProof 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (u v) := by
  rw [hu v]
  exact WittVectorDegrees.AnalyticAtCondition.arithmeticActionImpl (fun c => WittVectorDegrees.mvPolynomialMembership u c) B'
    (fun l j hj => aevalIdentityMemMvPolynomial (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

private theorem arithmeticActionMemMvPolynomial [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : elimInr (depInProof 2 (m + 1)) → ℤ)
    (hu : ∀ v : elimInr (depInProof 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (v : elimInr (depInProof 2 (m + 1))) :
    (WittVectorDegrees.arithmeticActionImpl B' (aevalIdentity p (depInProof 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (u v) := by
  have h := WittVectorDegrees.CoeffCondition_3.arithmeticActionImpl (S := idealMvPowerSeries K (depInProof 2 (m + 1))) (γ := 0) (WittVectorDegrees.monotoneMvPolynomial u)
    (fun c => WittVectorDegrees.mvPolynomialMembership u c) B'
    (fun l j hj => by simpa only [zero_add] using
      aevalIdentityMemMvPolynomial          (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

theorem elimInrFinsupp_2 : PrimeCharPCondition_98 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : elimInr (depInProof 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : elimInr (depInProof 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    finsuppBound_9 (arithmeticActionMemMvPolynomial_2 B' u γ hu) a b hb
  have hupImpl := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have hdownImpl := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [WittVectorDegrees.finsuppIdentity_2 (w := fun v : elimInr (depInProof 2 (m + 1)) => p ^ v.1.2),
    WittVectorDegrees.finsuppIdentity_2 (w := fun v : elimInr (depInProof 2 (m + 1)) => p ^ v.1.2)] at hupImpl
  rw [finsuppIdentity_42, finsuppIdentity_42] at hdownImpl
  refine ⟨?_, ?_⟩
  · rw [addIdentity_237, addIdentity_237, XNeZeroWeightTheory.wt, XNeZeroWeightTheory.wt]
    omega
  · have hu (v : elimInr (depInProof 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := finsuppBound_9 (arithmeticActionMemMvPolynomial B' _ hu) a b hb
    rwa [WittVectorDegrees.finsuppIdentity_2, WittVectorDegrees.finsuppIdentity_2, Nat.cast_le] at h

end Arithmetic.ChartVanishingPolynomial

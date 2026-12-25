import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.DepSupported

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory

private abbrev subalgebraInProof_131 (K : Type) [Field K] {r n : ℕ} (S : Set (elimInr (depInProof r n))) :
    Subalgebra K (idealMvPowerSeries (idealMvPowerSeries K (depInProof r n)) (depInProof r n)) :=
  (MvPolynomial.mapAlgHom (σ := elimInr (depInProof r n)) (supported K S).val).range

private theorem subalgebraMembership_14 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S : Set (elimInr (depInProof r n))}
    (hS : ElimInrCondition S) {u : elimInr (depInProof r n)} (hu : u ∈ S) :
    isRelPrimeBind p (depInProof r n) K (X u) ∈ subalgebraInProof_131 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ subalgebraInProof_131 K S := fun t ht =>
    ⟨C ⟨X t, mvPolynomialMemSupported_2 ht⟩, by simp⟩
  have hX : ∀ t, (X t : idealMvPowerSeries (idealMvPowerSeries K (depInProof r n)) (depInProof r n)) ∈ subalgebraInProof_131 K S := fun t => ⟨X t, by simp⟩
  have hc : depInProof_6 p K u ∈ subalgebraInProof_131 K S :=
    depMemA u (subalgebraInProof_131 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : isRelPrimeBind p (depInProof r n) K (X u) = depInProof_6 p K u + C (X u) + X u := by rw [depInProof_6]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem supportedSubalgebra : PrimeSupportedCondition := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (subalgebraInProof_131 K S).comap (isRelPrimeBind p (depInProof r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact subalgebraMembership_14 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = isRelPrimeBind p (depInProof r n) K F := hG
  change ((isRelPrimeBind p (depInProof r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end Arithmetic.WittCoordinateVanishing

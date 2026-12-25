module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.CellGeometry
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.DepOnFinset

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.InvEqUEqTheory
open FiniteMassSubmoduleSystem SubmoduleSystem MvPolynomial

section depInProof_18
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι)

theorem tEqSupport_2 (t : M.toSubmoduleSystem.subalgebraEnd) : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem tEqZero_5 {t : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [tEqSupport_2 G t]
  simp only [h, Finset.sum_const_zero]

theorem mulDistinct_12 {a b : M.toSubmoduleSystem.subalgebraEnd} {h' h : ι} (hNeInProof : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at hNeInProof
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem mulIdentity_182 {t : M.toSubmoduleSystem.subalgebraEnd} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.degreeOfEqMinpoly S = G.degreeOfEqMinpoly S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.degreeOfEqMinpoly S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.degreeOfEqMinpoly S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end depInProof_18

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ}
  (w : SubReadSurjReadData M j c)

abbrev aevalEqRange (l r : M.toSubmoduleSystem.subalgebraEnd) : M.toSubmoduleSystem.subalgebraEnd →ₗ[intermediateFieldAlgebraicClosure p] M.toSubmoduleSystem.subalgebraEnd :=
  LinearMap.mulRight (intermediateFieldAlgebraicClosure p) r ∘ₗ LinearMap.mulLeft (intermediateFieldAlgebraicClosure p) l

theorem mulIdentity_65 (l r a : M.toSubmoduleSystem.subalgebraEnd) : aevalEqRange l r a = l * a * r := rfl

theorem invEqInrLe {ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)} {h h' : B → ℕ} (hNeInProof : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at hNeInProof
  refine hNeInProof (nMembership_3 (N := ⊥) (aevalEqRange (w.G.π h') (w.G.π h)) (x := w.optionEquivLeftCoeff) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def scalarColumnImage (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd :=
  ∑ a ∈ w.optionEquivLeftCoeff.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : intermediateFieldAlgebraicClosure p)) (w.optionEquivLeftCoeff a * w.co b)

theorem scalarColumnImageEqAdd (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    polynomialMvPolynomial_3 ξ (polynomialMvPolynomial_3 ε (scalarColumnImage w I)) = valuationStrictBound (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [scalarColumnImage, map_sum, shiftEqDep, idealSpan, WittCoordinatePolynomials.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure p) (elimInrDep j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem powIdentity_104 {I J I' : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)} {h h' : B → ℕ} (hNeInProof : w.G.π h' * scalarColumnImage w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p I β = h β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p I' β + WittCoordinatePolynomials.mapDomainEqDegree p J β := by
  simp only [scalarColumnImage, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at hNeInProof
  obtain ⟨a, -, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  obtain ⟨b, -, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  have e := congrFun (addIdentity_200 fun h0 => hNeInProof (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.optionEquivLeftCoeff a * w.co b) * w.G.π h ≠ 0 := fun h0 => hNeInProof (by
    rw [shiftEqMonomial, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := mulDistinct_12 w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [addIdentity_15, Pi.add_apply] at e
  omega

theorem scalarColumnImageEqZero {I I' : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)} {β : B} (hI : WittCoordinatePolynomials.mapDomainEqDegree p I β + c * p ^ j β < WittCoordinatePolynomials.mapDomainEqDegree p I' β)
    (J : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) : scalarColumnImage w I J I' = 0 := by
  refine coeffEqZero_2 (p := p) (Finsupp.lapply (R := intermediateFieldAlgebraicClosure p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * polynomialMvPolynomial_3 ε (scalarColumnImage w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine tEqZero_5 w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine coeffEqZero_2 (p := p) (aevalEqRange (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.castGtDistinct ξ ε h h' β hc
    rw [scalarColumnImageEqAdd, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [mulIdentity_65, Units.val_mul, mul_assoc] using e
  ·
    refine nMembership_3 (N := ⊥) (aevalEqRange (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra hNeInProof
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * scalarColumnImage w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := mulDistinct_12 w.G hne'
    have e := powIdentity_104 w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((invEqInrLe w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.InvEqUEqTheory

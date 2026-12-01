import Lib.Shimura.IntegralSectionJets
import New.Derivatives.Sharpness.LevelPrimeJetImage

/-!
# The integral theta-section restriction matrix

Evaluate the cleared Fourier sections of the level line on the scheme-valued
point of the degree-`d` infinitesimal neighbourhood. In the special fibre the
evaluation map reads the same integral basis on the base-changed point.
Regularity of each section gives the reduction identity required by
`levelPrime_smallJet_exact_general`.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry IntegralSectionJets JetModuleCriterion

variable {R σ ι : Type} [CommRing R] {A : Over (Spec (CommRingCat.of R))}
  (L : LineBundle A.left ι) (i : ι) {d : ℕ}
  (y : Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ A)

/-- Read an integral section of the level line in its chosen trivialization. -/
def sectionOnJet : L.H0 R →ₗ[R] JetRing σ R d where
  toFun s := s.val i _ y.left
  map_add' _ _ := rfl
  map_smul' r s := by
    rw [RingHom.id_apply, Algebra.smul_def r (s.val i _ y.left)]
    change (Spec.preimage (y.left ≫ A.hom)).hom r * s.val i _ y.left =
      algebraMap R (JetRing σ R d) r * s.val i _ y.left
    rw [y.w]
    simp [specMap]

variable {P C B Ξₚ Ξ : Type} [CommGroup P] [Fintype P] [CommGroup C] [Fintype C]
  [Fintype B] [DecidableEq B]
  (e : ((P × C) × B) → L.H0 R)
  (u : Rˣ) (χₚ : Ξₚ → P →* Rˣ) (χ : Ξ → C →* Rˣ)

/-- The integral lift of the cleared Fourier column in the given weight
sections. Its generic section is identified by the deck action. -/
def clearedWeightSection (t : (Ξₚ × Ξ) × B) : L.H0 R :=
  ∑ w, clearedIndicator u (χₚ t.1.1) (χ t.1.2) t.2 w • e w

/-- The matrix on the integral line bundle. Each entry is a retained
coefficient of the section itself on the infinitesimal neighbourhood. -/
def physicalJetMatrix : Matrix (JetIdx σ d) ((Ξₚ × Ξ) × B) R := fun β t ↦
  IntegralSectionJets.coeff β.1 β.2 (sectionOnJet L i y (clearedWeightSection L e u χₚ χ t))

variable [IsLocalRing R]

/-- Evaluate the integral weight sections on the reduction of the same point,
using the same open chart of the level line. -/
def specialFiberJetEval : (((P × C) × B) → IsLocalRing.ResidueField R) →ₗ[IsLocalRing.ResidueField R]
    JetSpace σ d (IsLocalRing.ResidueField R) :=
  Matrix.mulVecLin (Matrix.of fun (β : JetIdx σ d) (w : (P × C) × B) ↦
    IntegralSectionJets.coeff β.1 β.2 ((e w).val i _
      (specMap (changeBase (IsLocalRing.residue R) d) ≫ y.left)))

/-- The `hev_ind` identity of the exact-image theorem for the calculated
matrix. Both the integral and residue matrices are evaluations on the level
line. No reduction or interpolation identity is supplied as an assumption. -/
theorem physicalJetMatrix_hev_ind (hy : LandsIn y.left (L.opens i)) (t : (Ξₚ × Ξ) × B) :
    (fun β ↦ IsLocalRing.residue R (physicalJetMatrix L i y e u χₚ χ β t)) =
      specialFiberJetEval L i y e (fun w ↦ IsLocalRing.residue R
        (clearedIndicator u (χₚ t.1.1) (χ t.1.2) t.2 w)) := by
  funext β
  let r := IsLocalRing.residue R
  have regular (w : (P × C) × B) :
      (e w).val i _ (specMap (changeBase r d) ≫ y.left) =
        changeBase r d (sectionOnJet L i y (e w)) :=
    (e w).prop.1.1 i (CommRingCat.ofHom (changeBase r d)) y.left hy
  simp only [physicalJetMatrix, clearedWeightSection, map_sum, map_smul, smul_eq_mul,
    map_mul, specialFiberJetEval, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, regular, coeff_changeBase, r, mul_comm]

end New.LevelPrimeJetImage

end

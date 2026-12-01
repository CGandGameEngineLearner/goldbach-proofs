import Lib.Weil.Construction.MarkedFockTangent
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # CM tangent signature of the specified half-ideal exponential -/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry NumberField Polynomial
open scoped Classical Matrix

/-- In the algebraic coordinates of the chosen complex fibre the characteristic
polynomial of the order action is the product over its marked embeddings.
It suffices to know the action on the rational labels of the exponential. -/
theorem Uniformisation.charpoly_of_rational_readings
    {E : Type} [Field E] [CMType E] [WeilData E] {S : Scheme}
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    {t : Spec (CommRingCat.of ℂ) ⟶ S} {B : Over (Spec (CommRingCat.of ℂ))}
    [AddObj B] [ModuleObj (𝓞 E) B] (u : Uniformisation B (InfinitePlace E × Unit → ℂ))
    (mark : ∀ (a : 𝓞 E) (γ : Unit → E),
      u.expMap (realImage (a.val • γ)) = a • u.expMap (realImage γ))
    {b : (Over.map t).obj B ⟶ A} (base : IsGroupBaseChange (R := 𝓞 E) t b)
    {U : A.left.Opens} {z : Fin (Fintype.card (InfinitePlace E)) → Γ(A.left, U)}
    {m : 𝓞 E → Matrix _ _ ℂ} (chart : IsLieChart A t U z m) (a : 𝓞 E) :
    (m a).charpoly = ∏ i : InfinitePlace E, (X - C (Φ i a.val)) := by
  have rank : Module.finrank ℂ (InfinitePlace E × Unit → ℂ) = Fintype.card (InfinitePlace E) := by
    simp
  obtain ⟨D, _, equivariant⟩ := u.exists_lieChartDerivative
    (u.fockCMAction_of_rational_readings mark) chart base rank
  let diag := Matrix.diagonal fun t : InfinitePlace E × Unit ↦ Φ t.1 a.val
  have conjugate : D.conj diag.mulVecLin = (m a).mulVecLin := by
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := D.surjective y
    change D (diag *ᵥ D.symm (D v)) = m a *ᵥ D v
    rw [D.symm_apply_apply]
    convert equivariant a v using 2
    ext i
    simp [diag,Matrix.mulVec_diagonal]
  rw [← Matrix.charpoly_mulVecLin, ← conjugate, LinearEquiv.charpoly_conj,
    Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal, Fintype.prod_prod_type]
  simp

end New

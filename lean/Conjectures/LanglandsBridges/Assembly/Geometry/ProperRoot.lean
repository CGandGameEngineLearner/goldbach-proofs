import Conjectures.LanglandsBridges.Assembly.Core.ProperFrame
import Conjectures.LanglandsBridges.V215Part2PointedProperExtension
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Conjectures.LanglandsBridges
noncomputable section
namespace LiuRoot
variable {S X : Scheme.{0}} {I : Type} {U : I → X.Opens} {D : Square U}

theorem proper_descent (f : X ⟶ S) [IsProper f] (b : S ⟶ X) (hb : b ≫ f = 𝟙 S) :
    PointedDescent f b := by
  intro Y p _ _ w hw h
  exact V215Part2PointedProperExtension S X Y f p b w hb hw h

/-- v1 Theorem 14.7, the rigidified square-root argument on a proper stage.
The given frame on each geometric fiber only trivializes the transition
cocycle. It need not be a square root, match the marking or descend. -/
theorem proper_root (f : X ⟶ S) [IsProper f] (b : S ⟶ X) (hb : b ≫ f = 𝟙 S)
    (z : Root D b) (a : S ⟶ Spec (.of ℂ))
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      IsReduced (pullback f s) ∧ ConnectedSpace ↥(pullback f s) ∧
        TrivialFrame D (pullback.fst f s)) :
    ∃! y : Root D (𝟙 X), Over y b z :=
  extend_root f b z (proper_descent f b hb) (roots_on_fibers f b z a h)

end LiuRoot
#print axioms LiuRoot.proper_root

import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.OpenProperSix
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Strata
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits

open Pretriangulated SixFunctors ActionMap
variable {C : Coeff} {E : Type 1} [Category.{0} E] {H : Six.Grades C E}

namespace Excision
variable {A B D : E}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem zeroOfTrivial (V : Rep C) [Subsingleton V] : IsZero V := by
  rw [IsZero.iff_id_eq_zero]
  exact Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Only the cut of the uncut space must be supplied. -/
def opened (e : Excision H A B D) (b : Six.Cut H B) : Six.Cut H A where
  degrees := b.degrees
  outside i hi := by
    let := trivial (b.outside i hi)
    let : Subsingleton ((H i).obj A) :=
      ⟨fun _ _ => (e.exactAt i).1 (Subsingleton.elim _ _)⟩
    exact zeroOfTrivial _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def closed (e : Excision H A B D) (b : Six.Cut H B) : Six.Cut H D where
  degrees := b.degrees
  outside i hi := by
    let := trivial (b.outside i hi)
    let : Subsingleton ((H i).obj D) := by
      constructor
      intro x y
      obtain ⟨a,rfl⟩ := (e.exactAt i).2.2 x
      obtain ⟨c,rfl⟩ := (e.exactAt i).2.2 y
      rw [Subsingleton.elim a c]
    exact zeroOfTrivial _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev forgetAction (H : Six.Grades C E) (i : ℤ) : E ⥤ ModuleCat (CoeffField C) :=
  H i ⋙ Action.forget _ _ ⋙ forget₂ _ _

variable [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ i : ℤ, (shiftFunctor E i).Additive] [Pretriangulated E]
  (H : Six.Grades C E) [∀ i, (forgetAction H i).IsHomological]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- For a nonsplit triangle we need only the vanishing of the two adjacent
connecting maps after cohomology, not a splitting in the derived category. -/
def ofTriangle (T : Triangle E) (ht : T ∈ distTriang E)
    (prev : ∀ i, (forgetAction H i).map T.invRotate.mor₁ = 0)
    (next : ∀ i, (forgetAction H i).map T.mor₃ = 0) :
    Excision H T.obj₁ T.obj₂ T.obj₃ where
  inc := T.mor₁
  res := T.mor₂
  exactAt i := by
    let F := forgetAction H i
    refine ⟨?_, (F.map_distinguished_exact T ht).moduleCat_range_eq_ker, ?_⟩
    · have e : LinearMap.range (F.map T.invRotate.mor₁).hom =
          LinearMap.ker (F.map T.mor₁).hom :=
        (F.map_distinguished_exact _ (inv_rot_of_distTriang T ht)).moduleCat_range_eq_ker
      rw [show F.map T.invRotate.mor₁ = 0 from prev i] at e
      exact LinearMap.ker_eq_bot.mp (e.symm.trans LinearMap.range_zero)
    · have e : LinearMap.range (F.map T.mor₂).hom = LinearMap.ker (F.map T.mor₃).hom :=
        (F.map_distinguished_exact _ (rot_of_distTriang T ht)).moduleCat_range_eq_ker
      rw [show F.map T.mor₃ = 0 from next i] at e
      exact LinearMap.range_eq_top.mp (e.trans LinearMap.ker_zero)

variable [IsTriangulated E] {U Z : Type 1} [Category.{0} U] [Category.{0} Z]
  (r : Recollement U E Z) (A : E)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The actual adjunction maps j! j* A → A → i∗ i* A. -/
def openClosed (δ : r.δ.app A = 0) :
    Excision H (r.jBang.obj (r.jStar.obj A)) A (r.iPush.obj (r.iStar.obj A)) :=
  ofTriangle H _ (r.left A)
    (fun i => by
      have e : (Triangle.mk (r.jl.counit.app A) (r.il.unit.app A) (r.δ.app A)).invRotate.mor₁ =
          0 := by simp [Triangle.invRotate, δ]; rfl
      rw [e, (forgetAction H i).map_zero])
    (fun i => by
      change (forgetAction H i).map (r.δ.app A) = 0
      rw [δ, (forgetAction H i).map_zero])

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem add_openClosed (δ : r.δ.app A = 0) (b : Six.Cut H A) (n : ℕ) :
    let e := openClosed H r A δ
    b.matrices.trace n =
      (e.opened b).matrices.trace n + (e.closed b).matrices.trace n :=
  (openClosed H r A δ).add _ _ _ n
end Excision

end LFInfra.StratifiedSixFunctors

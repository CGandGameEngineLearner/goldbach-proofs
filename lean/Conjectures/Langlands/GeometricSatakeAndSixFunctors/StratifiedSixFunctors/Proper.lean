import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Operations


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits

open SixFunctors MonoidalCategory ZeroObject

namespace Proper

variable {D E W : Type 1} [Category.{0} D] [Category.{0} E] [Category.{0} W]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def identity (D : Type 1) [Category.{0} D] : Operations D D :=
  ⟨𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, Adjunction.id, Adjunction.id⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def idProjection (d : ClosedFibre D) : Six.Projection d d (identity D) := Iso.refl _

section Supported
variable (f : Operations D E) (g : Operations E W) (proper : g.shriek ≅ g.push)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Pulling a map factoring through a proper immersion back to that immersion.
Both legs of the top-left pullback are retained in the cell. -/
def square : Cell (f.comp g) g (identity D) f :=
  properCell (f.comp g) g (identity D) f (Iso.refl _) proper (Iso.refl _)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem exchange (full : ∀ A, IsIso (g.starAdj.counit.app A)) :
    Exchange (f.comp g) g (identity D) f
      (bc (f.comp g) g (identity D) f (square f g proper)) := by
  intro A
  let w := square f g proper
  have h := mateEquiv_counit_symm (identity D).starAdj g.starAdj w A
  change g.pull.map (w.app A) ≫ g.starAdj.counit.app (f.shriek.obj A) =
    (bc (f.comp g) g (identity D) f w).app A ≫ f.shriek.map (𝟙 A) at h
  erw [f.shriek.map_id, Category.comp_id] at h
  change IsIso ((bc (f.comp g) g (identity D) f w).app A)
  rw [← h]
  have hw : IsIso (w.app A) := by
    change IsIso ((f.comp g).shriek.map (𝟙 A) ≫ 𝟙 _ ≫ proper.hom.app (f.shriek.obj A))
    erw [(f.comp g).shriek.map_id, Category.id_comp, Category.id_comp]
    exact inferInstanceAs (IsIso (proper.hom.app (f.shriek.obj A)))
  have : IsIso (g.starAdj.counit.app (f.shriek.obj A)) := full _
  exact IsIso.comp_isIso' (g.pull.mapIso (asIso (w.app A))).isIso_hom this

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Kernel base change along a proper support map, for any inner transform. -/
def change (d : ClosedFibre D) (full : ∀ A, IsIso (g.starAdj.counit.app A))
    (K : D) (A : W) :
    g.pull.obj ((Six.kernel d (f.comp g) (f.comp g) K).obj A) ≅
      (Six.kernel d f f K).obj (g.pull.obj A) :=
  Six.kernelChange d (f.comp g) g (identity D) f d (square f g proper)
    (exchange f g proper full) (Iso.refl _) (fun _ _ => Iso.refl _) K A
end Supported

/-! A clopen inclusion in a family. The other summands are arbitrary, including
the empty family. All four functors are specified, with both triangle laws. -/
section Family
variable (D : Type 1) [Category.{0} D] [HasZeroObject D] [HasZeroMorphisms D] (I : Type)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def restrict : (Option I → D) ⥤ D where
  obj A := A none
  map f := f none

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def slot : Option I → D ⥤ D
  | none => 𝟭 D
  | some _ => (Functor.const D).obj (0 : D)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def extend : D ⥤ (Option I → D) where
  obj A i := (slot D I i).obj A
  map f i := (slot D I i).map f
  map_id _ := funext fun _ => CategoryTheory.Functor.map_id _ _
  map_comp _ _ := funext fun _ => Functor.map_comp _ _ _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def inclusion : restrict D I ⋙ extend D I ⟶ 𝟭 _ where
  app A i := match i with
    | none => 𝟙 (A none)
    | some _ => 0
  naturality A B f := by
    funext i
    cases i
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (isZero_zero D).eq_of_src _ _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def quotient : 𝟭 _ ⟶ restrict D I ⋙ extend D I where
  app A i := match i with
    | none => 𝟙 (A none)
    | some _ => 0
  naturality A B f := by
    funext i
    cases i
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (isZero_zero D).eq_of_tgt _ _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def left : extend D I ⊣ restrict D I where
  unit := 𝟙 (𝟭 D)
  counit := inclusion D I
  left_triangle_components A := by
    funext i
    cases i
    · exact Category.comp_id _
    · exact (isZero_zero D).eq_of_src _ _
  right_triangle_components _ := Category.comp_id _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def right : restrict D I ⊣ extend D I where
  unit := quotient D I
  counit := 𝟙 (𝟭 D)
  left_triangle_components _ := Category.comp_id _
  right_triangle_components A := by
    funext i
    cases i
    · exact Category.comp_id _
    · exact (isZero_zero D).eq_of_src _ _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def immersion : Operations D (Option I → D) :=
  ⟨restrict D I, extend D I, extend D I, restrict D I, right D I, left D I⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem full (A : D) : IsIso ((immersion D I).starAdj.counit.app A) :=
  inferInstanceAs (IsIso (𝟙 A))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem support (A : D) (i : I) : IsZero (((immersion D I).shriek.obj A) (some i)) :=
  isZero_zero D

variable [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def stalk (A : D) (B : Option I → D) (i : Option I) :
    ((source (immersion D I)).obj A |>.obj B) i ≅
      ((target (immersion D I)).obj A |>.obj B) i := by
  cases i with
  | none => exact Iso.refl _
  | some i => exact (isZero_zero D).iso ((tensorRight (B (some i))).map_isZero (isZero_zero D))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def projection : ProjectionFormula (immersion D I) := by
  refine NatIso.ofComponents (fun A => NatIso.ofComponents
    (fun B => Pi.isoMk (stalk D I A B)) ?_) ?_
  · intro A B f
    funext i
    cases i
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (isZero_zero D).eq_of_src _ _
  · intro A B f
    apply NatTrans.ext
    funext L i
    cases i
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (isZero_zero D).eq_of_src _ _
end Family

end Proper

end LFInfra.StratifiedSixFunctors

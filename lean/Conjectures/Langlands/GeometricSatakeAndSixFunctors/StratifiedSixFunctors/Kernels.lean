import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.LAdicSixFunctors
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Proper
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Strata


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits

open SixFunctors Triangulated AlgebraicGeometry
open scoped MonoidalCategory

namespace Kernels
variable {D E W : Type 1} [Category.{0} D] [Category.{0} E] [Category.{0} W]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {t : TStructure D}
  {J : Type} {ic : J → Six.Perverse t} {C : Coeff}
  {Y : Scheme.{0}} {R : ℤ → ℕ → D ⥤ LAdic.AbSh Y}
  (M : Six.ICModel t ic C Y R) (d : ClosedFibre D) (f : Operations D E)
  (g : Operations E W) (p : g.shriek ≅ g.push)
  (h : ∀ A, IsIso (g.starAdj.counit.app A)) (i : J) (A : W)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev input :=
  g.pull.obj ((Six.kernel d (f.comp g) (f.comp g) (M.sheaf i).A.obj).obj A)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- One correspondence, seen through the two intermediate extensions. -/
def compare : input M d f g i A ≅ (Six.kernel d f f (ic i).obj).obj (g.pull.obj A) :=
  g.pull.mapIso (M.kernelIso d (f.comp g) (f.comp g) i A) ≪≫
    Proper.change f g p d h (ic i).obj A

variable (e : ClosedFibre E) (q : Six.Projection d e f)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev output (ic : J → Six.Perverse t) :=
  (e.tensor.obj (f.shriek.obj (ic i).obj)).obj (g.pull.obj A)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def project : input M d f g i A ≅ output f g i A e ic :=
  compare M d f g p h i A ≪≫ Six.projection d e f q _ _

include p h q in
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem transport {H : Six.Grades C E} {Z : FrobeniusSpace}
    {T : TopologicalSpace Z.Y} {s : ℕ → Z.Y → ℂ} {n : ℕ}
    (u : Six.Cut H (input M d f g i A)) (w : Stratification H Z T s u n)
    (b : Six.Cut H (output f g i A e ic)) :
    Z.Lefschetz b.matrices s ∧ ∀ r, u.matrices.trace r = b.matrices.trace r := by
  let δ := project M d f g p h i A e q
  exact ⟨w.transfer δ b, fun r => (u.invariant δ r).trans (independent _ b r)⟩

/-! The larger family has one further clopen component containing the kernel.
No Exchange or Projection parameter is needed for this square. -/
section Family
variable (I : Type) (B : Option I → D)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev inc := Proper.immersion D I
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev supported :=
  input M d (Proper.identity D) (inc (D := D) I) i B

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def atUnit (unit : letI := d.mon; B none ≅ 𝟙_ D) :
    supported M d i I B ≅ (ic i).obj :=
  letI := d.mon
  project M d (Proper.identity D) (inc I) (Iso.refl _) (Proper.full D I)
    i B d (Proper.idProjection d) ≪≫
    (d.tensor.obj (ic i).obj).mapIso unit ≪≫ ρ_ _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The same kernel also has a projection in the ambient family. -/
def ambient :
    letI := d.mon
    (Six.kernel d (inc I) (inc I) (M.sheaf i).A.obj).obj B ≅
      ((inc I).shriek.obj (M.sheaf i).A.obj ⊗ B) :=
  letI := d.mon
  letI := d.symm
  letI := d.closed
  projectionApp (inc I) (Proper.projection D I) _ _

end Family
end Kernels

end LFInfra.StratifiedSixFunctors

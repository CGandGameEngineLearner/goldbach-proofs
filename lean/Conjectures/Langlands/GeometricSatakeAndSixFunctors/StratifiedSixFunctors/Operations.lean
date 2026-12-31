import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.BaseChange


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits SixFunctors
namespace Six
variable {D E D' E' : Type 1} [Category.{0} D] [Category.{0} E]
  [Category.{0} D'] [Category.{0} E']

variable (d : ClosedFibre D) (e : ClosedFibre E) (f : Operations D E)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def tensorHom (A B Z : D) :
    ((d.tensor.obj A).obj B ⟶ Z) ≃ (B ⟶ (d.hom.obj (Opposite.op A)).obj Z) :=
  (d.adj A).homEquiv B Z

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Integral transform for a correspondence with source leg a and target leg f. -/
def kernel (a : Operations D E') (K : D) : E' ⥤ E :=
  a.pull ⋙ d.tensor.obj K ⋙ f.shriek

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev Projection :=
  letI := d.mon
  letI := e.mon
  ProjectionFormula f

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def projection (p : Projection d e f) (K : D) (A : E) :
    (kernel d f f K).obj A ≅ (e.tensor.obj (f.shriek.obj K)).obj A :=
  letI := d.mon
  letI := e.mon
  projectionApp f p K A

variable (g : Operations E' E) (g' : Operations D' D) (f' : Operations D' E')

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Use the mate of the specified cell. Invertibility is a geometric obligation. -/
def baseChange (c : Cell f g g' f') (h : Exchange f g g' f' (bc f g g' f' c)) :
    f.shriek ⋙ g.pull ≅ g'.pull ⋙ f'.shriek := by
  letI : ∀ A, IsIso ((bc f g g' f' c).app A) := h
  letI := NatIso.isIso_of_isIso_app (bc f g g' f' c)
  exact asIso (bc f g g' f' c)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Pull a compactly supported kernel through a cartesian square. -/
def kernelChange (d' : ClosedFibre D') (c : Cell f g g' f')
    (h : Exchange f g g' f' (bc f g g' f' c))
    (pullSq : f.pull ⋙ g'.pull ≅ g.pull ⋙ f'.pull)
    (tensor : ∀ K L, g'.pull.obj ((d.tensor.obj K).obj L) ≅
      (d'.tensor.obj (g'.pull.obj K)).obj (g'.pull.obj L)) (K : D) (A : E) :
    g.pull.obj ((kernel d f f K).obj A) ≅
      (kernel d' f' f' (g'.pull.obj K)).obj (g.pull.obj A) :=
  (baseChange f g g' f' c h).app ((d.tensor.obj K).obj (f.pull.obj A)) ≪≫
    f'.shriek.mapIso (tensor K _ ≪≫ (d'.tensor.obj _).mapIso (pullSq.app A))

end Six

end LFInfra.StratifiedSixFunctors

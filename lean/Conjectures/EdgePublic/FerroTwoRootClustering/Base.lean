import Conjectures.EdgePublic.FerroPressureDifferentiability

noncomputable section
namespace FTOD.Root

def bond (l : ℕ) (β t : ℝ) (x : X l) := Axis.mean l β t (Patch.trans 0 x)
def polar (l : ℕ) (β t : ℝ) := Axis.mean l β t (spinZ (0 : X l))

end FTOD.Root

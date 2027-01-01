import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Base

noncomputable section
namespace FTOD.CD
open Filter Finset Matrix Equiv
open scoped Topology Classical
variable {l : ℕ}

def sym (ρ : Perm (X l)) : SpinOp (X l) :=
  (1/2 : ℝ) • (FSM.T ρ + (FSM.T ρ)ᵀ)

end FTOD.CD

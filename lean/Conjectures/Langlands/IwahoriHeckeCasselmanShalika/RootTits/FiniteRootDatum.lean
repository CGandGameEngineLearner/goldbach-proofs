
import Mathlib.LinearAlgebra.RootSystem.WeylGroup


/-! Integral root data with both lattices of finite type. No spanning condition. -/

noncomputable section
namespace LFInfra.RootTits

/-- Finite integral root data, allowing both central tori and the empty root set.
The perfect pairing supplies torsion freeness. -/
structure FiniteRootDatum (ι X Y : Type*) [AddCommGroup X] [AddCommGroup Y] where
  datum : RootDatum ι X Y
  indices : Fintype ι
  characters : Module.Finite ℤ X
  cocharacters : Module.Finite ℤ Y

namespace FiniteRootDatum
variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Interchange the two integral lattices, keeping the same reflection indices. -/
def dual (R : FiniteRootDatum ι X Y) : FiniteRootDatum ι Y X :=
  ⟨R.datum.flip, R.indices, R.cocharacters, R.characters⟩

@[simp] theorem dual_dual (R : FiniteRootDatum ι X Y) : R.dual.dual = R := rfl

end FiniteRootDatum
end LFInfra.RootTits

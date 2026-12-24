import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Gen

namespace X13

open Polynomial NumberField

theorem three_units {K : Type*} [Field K] [NumberField K] {θ i : 𝓞 K}
    (hi : i^2 = -1) (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) :
    IsUnit i ∧ IsUnit (1-i*θ) ∧ IsUnit (θ+1+i) := by
  refine ⟨isUnit_iff_exists_inv.mpr ⟨-i,?_⟩,
    isUnit_iff_exists_inv.mpr ⟨-θ^2-(1+i)*θ+1-i,?_⟩,
    isUnit_iff_exists_inv.mpr ⟨-θ^2-i*θ+1-i,?_⟩⟩
  · linear_combination -hi
  · linear_combination i*ht - (θ^2+θ)*hi
  · linear_combination -ht - (θ+1)*hi

end X13

import Mathlib

namespace GD

noncomputable def cl {k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] (x : I → Ω)
    (s : Set I) : IntermediateField k Ω :=
  (algebraicClosure (IntermediateField.adjoin k (x '' s)) Ω).restrictScalars k

end GD

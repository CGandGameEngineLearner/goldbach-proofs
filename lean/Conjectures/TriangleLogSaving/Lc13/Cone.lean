import Conjectures.TriangleLogSaving.Lc13.Defs

namespace LeafD
open Filter Finset
noncomputable def ap (a l u x : ℕ) :=
  (Ioc (l*x) (u*x)).filter fun p => p.Prime ∧ p ≡ a [MOD 3]
end LeafD

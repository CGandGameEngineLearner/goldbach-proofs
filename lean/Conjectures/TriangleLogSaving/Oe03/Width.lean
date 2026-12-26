import Conjectures.TriangleLogSaving.Oe02.PriceData

namespace O3
def slice (data offsets j : ℕ) : ℕ :=
  let loc := (offsets >>> (19*j)) % 524288
  (data >>> (24*(loc % 2048))) % (1 <<< (24*(loc / 2048)))
end O3

import Conjectures.TriangleLogSaving.Dy14.Transfer
import Conjectures.TriangleLogSaving.Dy14.PrimeInput
import Conjectures.TriangleLogSaving.Dy14.TypeTwo

namespace TriangleDensity

theorem bilinear_input : BilinearInput := by
  intro s e hs hs' he he' t ht
  exact type_two hs hs' he he' ht

theorem comparison : Comparison := comparison_of_inputs ap_input bilinear_input

end TriangleDensity

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.CuspForms.Classical.Exponents
import GaussianModel.FiniteCovers.CuspForms.Classical.UpperHalfPlane

namespace FiniteCoverTheory.Rational
open Statement RankTwoForms.Statement UpperHalfPlane

theorem dictionary : AutomorphicFormDictionary where
  maass _ n _ r f _ h := have := NeZero.of_pos n
    OnGroup.hasAdelicForm (Φ := (turn 0 (f ∘ ofComplex) · .I)) (by simpa using maass_onGroup (s := .I * r) (by simpa [mul_pow] using h))
  holomorphic _ n _ w f _ h := have := NeZero.of_pos n
    OnGroup.hasAdelicForm (Φ := (turn (w + 1) (f ∘ ofComplex) · .I)) (by simpa using holomorphic_onGroup h)

end FiniteCoverTheory.Rational

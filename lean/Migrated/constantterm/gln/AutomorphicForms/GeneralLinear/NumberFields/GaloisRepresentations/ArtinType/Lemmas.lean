-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace GeneralLinearForms.Link.Artin
open GeneralLinearForms.LanglandsGroupStatements

variable {d : ℕ}

theorem eq_one_of_trace (U : unitaryGroup (Fin d) ℂ) (h : U.val.trace = d) : U = 1 := by
  have e : U.valᴴ * U.val = 1 := U.2.1
  have : ((U.val - 1)ᴴ * (U.val - 1)).trace = 0 := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, e, mul_one, one_mul, trace_sub, trace_sub, trace_sub,
      trace_conjTranspose, h, trace_one]
    simp
  exact Subtype.ext (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 this))

end GeneralLinearForms.Link.Artin

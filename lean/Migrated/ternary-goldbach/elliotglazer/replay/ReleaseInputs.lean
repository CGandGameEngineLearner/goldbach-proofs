import Statements
import New.Main

-- Adapter for the pinned replay: the two "release inputs" come from our own GRH development
-- (grh_show_term), which proves the same statements as Alpöge's compiled release.

/-- The Riemann Hypothesis, as stated in Mathlib. -/
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh

/-- GRH for primitive Dirichlet characters: every zero of `L(s, χ)` with `0 < re s < 1`
has real part `1/2`. -/
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ New.zeros_on_line New.grh N χ

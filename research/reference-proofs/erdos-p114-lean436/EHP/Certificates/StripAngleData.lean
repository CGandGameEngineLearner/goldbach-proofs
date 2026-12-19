module

public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section
namespace EHP.Certificates

/-- Distance, in mesh units, of a closed cell to the nearest multiple
of N. Cells crossing a multiple automatically have margin zero. -/
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)

/-- Rational lower bound on the absolute sine at distance at least d/N,
measured in multiples of pi, from the integers. -/
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)

end EHP.Certificates

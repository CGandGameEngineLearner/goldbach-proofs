import Mathlib

namespace X35

def num (a b : ℚ) : ℚ :=
  -a^3*b - 4*a^3 + a^2*b^2 - 8*a^2*b - 51*a^2 + 4*a*b^2 - 15*a*b - 136*a + b^5 + 19*b^4 + 133*b^3 + 384*b^2 + 347*b

def den (a b : ℚ) : ℚ :=
  4*a^2*b + 4*a^2 - a*b^4 - 14*a*b^3 - 63*a*b^2 - 54*a*b + 23*a - b^4 - 14*b^3 - 63*b^2 - 74*b + 3


def traceSeven (z : ℚ) : ℚ := -z^6-5*z^5+5*z^3-5*z+1

def obstruction (b : ℚ) : ℚ :=
  (b^2+5*b+1)^3 * (b^4+14*b^3+63*b^2+70*b-7)^2 *
    (b^5+26*b^4+267*b^3+1338*b^2+3233*b+3072)

end X35

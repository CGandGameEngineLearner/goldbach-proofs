import Mathlib


namespace M25

variable {R : Type*} [CommRing R]

def On (c x y : R) : Prop := y^2+(1-c)*x*y-c*y = x^3-c*x^2

def rev (c x y : R) : R := c-(1-c)*x-y

def discr (c x : R) : R := 4*x^3+(c^2-6*c+1)*x^2+2*(c^2-c)*x+c^2

def cross (c x u : R) : R := x^2*u^2-(c^2-c)*x*u-c^2*(x+u)+c^3

def chord (c x y u v : R) : R :=
  (y-v)^2 + (1-c)*(y-v)*(x-u)+(c-x-u)*(x-u)^2

/- Elementary symmetric functions of the three abscissas of a chord. -/
structure Meet (c x u w m d : R) : Prop where
  sum : x+u+w = m^2+(1-c)*m+c
  pair : x*u+x*w+u*w = c*m-(2*m+1-c)*d
  prod : x*u*w = d*(d-c)

structure Diagram (c x y u v r s m n l : R) : Prop where
  on1 : On c x y
  on2 : On c u v
  on4 : On c r s
  add1 : Meet c x x u m (y-m*x)
  add2 : Meet c u u r n (v-n*u)
  add4 : Meet c x r 0 l c
  neg2 : rev c u v = m*u+(y-m*x)
  neg4 : rev c r s = n*r+(v-n*u)
  line1 : y = l*x+c
  line4 : s = l*r+c
  dup1 : u*discr c x = cross c x x
  dup2 : r*discr c u = cross c u u

variable {c x y u v r s m n l : R}

theorem vertical (h : On c x y) : y*rev c x y = -x^2*(x-c) := by
  unfold On at h
  unfold rev
  linear_combination -h

theorem vertical_shift (h : On c x y) :
    (y-c*x)*(rev c x y-c*x) = -x*(x-c)^2 := by
  unfold On at h
  unfold rev
  linear_combination -h

theorem doubling (h : On c x y)
    (hs : x+x+u = m^2+(1-c)*m+c)
    (ht : m*(2*y+(1-c)*x-c) = 3*x^2-2*c*x-(1-c)*y) :
    Meet c x x u m (y-m*x) ∧ u*discr c x = cross c x x := by
  unfold On at h
  refine ⟨⟨hs,?_,?_⟩,?_⟩
  · linear_combination 2*x*hs + ht
  · linear_combination x^2*hs + x*ht - h
  · let Y := 2*y+(1-c)*x-c
    let A := 3*x^2-2*c*x-(1-c)*y
    have hd : Y^2 = discr c x := by
      unfold Y discr
      linear_combination 4*h
    have ha : A^2+(1-c)*A*Y+(c-2*x)*discr c x = cross c x x := by
      unfold A Y discr cross
      linear_combination -(c-1)^2 * h
    change m*Y = A at ht
    linear_combination discr c x * hs - (m^2+(1-c)*m)*hd +
      (m*Y+A+(1-c)*Y)*ht + ha

theorem chord_zero (h : On c x (m*x+c)) (hx : x ≠ 0) [IsDomain R]
    (hs : x+u+0 = m^2+(1-c)*m+c) : Meet c x u 0 m c := by
  unfold On at h
  refine ⟨hs,?_,by ring⟩
  apply mul_left_cancel₀ hx
  linear_combination x^2*hs + h

set_option maxHeartbeats 800000 in
theorem chord_cross (h : On c x y) (k : On c u v) :
    chord c x y u v * chord c x y u (rev c u v) = cross c x u * (x-u)^2 := by
  unfold On at h k
  unfold chord cross rev
  linear_combination
    (-c^2*u^2+c^2*u*x-c^2*u+c^2*x+4*c*u^2+2*c*u*v-6*c*u*x+c*u+2*c*v+
      c*x^2-c*x*y-c*x-c*y-2*u^3+2*u^2*x-u^2-2*u*v+2*u*x^2+u*x-2*v^2-x^3+x*y+y^2)*h +
    (c^2*u*x+c^2*u-c^2*x^2-c^2*x+c*u^2-c*u*v-6*c*u*x-c*u-c*v+6*c*x^2+c*x-
      u^3+2*u^2*x+u*v+2*u*x^2+u*x+v^2-4*x^3-x^2)*k

end M25

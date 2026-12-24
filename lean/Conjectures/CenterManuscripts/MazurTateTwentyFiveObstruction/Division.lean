import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.Multiples

namespace M25

variable {R : Type*} [CommRing R]

/- The monic numerator of the abscissa of the fifth multiple. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def phi (c x : R) : R :=
    (1)*x^25 +
    (-50*c^2 + 50*c)*x^23 +
    (-35*c^4 + 245*c^3 - 765*c^2 + 35*c)*x^22 +
    (-10*c^6 + 130*c^5 - 970*c^4 + 5570*c^3 - 600*c^2 + 10*c)*x^21 +
    (-c^8 + 19*c^7 - 297*c^6 + 5695*c^5 - 26060*c^4 + 4878*c^3 - 187*c^2 + c)*x^20 +
    (-20*c^8 + 2555*c^7 - 27665*c^6 + 88135*c^5 - 25100*c^4 + 1660*c^3 - 20*c^2)*x^19 +
    (800*c^9 - 13790*c^8 + 89755*c^7 - 227250*c^6 + 91445*c^5 - 9310*c^4 + 190*c^3)*x^18 +
    (170*c^11 - 3910*c^10 + 39390*c^9 - 200120*c^8 + 457055*c^7 - 249090*c^6 + 36880*c^5 - 1140*c^4)*x^17 +
    (20*c^13 - 580*c^12 + 8370*c^11 - 68880*c^10 + 318630*c^9 - 722935*c^8 + 521930*c^7 - 109085*c^6 + 4825*c^5)*x^16 +
    (c^15 - 35*c^14 + 757*c^13 - 9908*c^12 + 79094*c^11 - 369816*c^10 + 900480*c^9 - 854036*c^8 + 248389*c^7 - 15217*c^6 - c^5)*x^15 +
    (15*c^15 - 450*c^14 + 6855*c^13 - 60765*c^12 + 314605*c^11 - 881735*c^10 + 1099875*c^9 - 443015*c^8 + 36840*c^7 + 15*c^6)*x^14 +
    (105*c^15 - 2640*c^14 + 30640*c^13 - 195360*c^12 + 677300*c^11 - 1119320*c^10 + 624760*c^9 - 69575*c^8 - 105*c^7)*x^13 +
    (455*c^15 - 9700*c^14 + 88460*c^13 - 408925*c^12 + 902735*c^11 - 699400*c^10 + 103220*c^9 + 455*c^8)*x^12 +
    (-30*c^16 + 2055*c^15 - 30555*c^14 + 196935*c^13 - 579690*c^12 + 621105*c^11 - 120185*c^10 - 1365*c^9)*x^11 +
    (-c^18 + 29*c^17 - 592*c^16 + 9569*c^15 - 78600*c^14 + 299123*c^13 - 435082*c^12 + 108681*c^11 + 3003*c^10)*x^10 +
    (-10*c^18 + 240*c^17 - 3170*c^16 + 27295*c^15 - 125450*c^14 + 237280*c^13 - 74305*c^12 - 5005*c^11)*x^9 +
    (-45*c^18 + 865*c^17 - 8125*c^16 + 42540*c^15 - 97945*c^14 + 35925*c^13 + 6435*c^12)*x^8 +
    (-120*c^18 + 1760*c^17 - 10880*c^16 + 28535*c^15 - 9715*c^14 - 6435*c^13)*x^7 +
    (-170*c^18 + 1610*c^17 - 4555*c^16 - 1070*c^15 + 5005*c^14)*x^6 +
    (c^20 - 20*c^19 + 60*c^18 - 370*c^17 + 2535*c^16 - 3003*c^15)*x^5 +
    (5*c^20 - 75*c^19 + 425*c^18 - 1315*c^17 + 1365*c^16)*x^4 +
    (10*c^20 - 105*c^19 + 385*c^18 - 455*c^17)*x^3 +
    (10*c^20 - 65*c^19 + 105*c^18)*x^2 +
    (5*c^20 - 15*c^19)*x^1 +
    (c^20)

private def mix (c a b d e : R) : R :=
  a^2*d^2-(c^2-c)*a*b*d*e-c^2*(a*e+d*b)*b*e+c^3*b^2*e^2

private theorem mix_cross (c x u d e : R) :
    mix c (x*d) d (u*e) e = cross c x u * d^2 * e^2 := by
  unfold mix cross
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem quintuple (c x : R) :
    let d := discr c x
    let u := cross c x x
    mix c u d (mix c x 1 u d) (x*(x*d-u)^2) = x^3 * phi c x := by
  dsimp only [mix, cross, discr, phi]
  ring

theorem phi_zero (t : Trace) : phi t.c t.x = 0 := by
  have h := quintuple t.c t.x
  dsimp only at h
  rw [← t.good.dup1] at h
  have he : mix t.c t.x 1 (t.u*discr t.c t.x) (discr t.c t.x) =
      t.w*(t.x*(t.x*discr t.c t.x-t.u*discr t.c t.x)^2) := by
    have hg := mix_cross t.c t.x t.u 1 (discr t.c t.x)
    rw [mul_one] at hg
    rw [hg, ← t.triple]
    ring
  rw [he, mix_cross, t.last, zero_mul, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 3 t.hx)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem phi_at_zero (c : R) : phi c 0 = c^20 := by
  unfold phi
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem phi_at_c (c : R) : phi c c = c^30 := by
  unfold phi
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem map_phi {S : Type*} [CommRing S] (f : R →+* S) (c x : R) :
    f (phi c x) = phi (f c) (f x) := by
  simp only [phi, map_add, map_mul, map_sub, map_neg, map_one, map_ofNat, map_pow]

end M25

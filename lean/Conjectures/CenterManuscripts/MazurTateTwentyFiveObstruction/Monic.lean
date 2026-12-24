import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.Division

namespace M25

open Polynomial

variable {R : Type*} [CommRing R]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
noncomputable def numerator (c : R) : R[X] :=
    X^25 +
    C (-50*c^2 + 50*c)*X^23 +
    C (-35*c^4 + 245*c^3 - 765*c^2 + 35*c)*X^22 +
    C (-10*c^6 + 130*c^5 - 970*c^4 + 5570*c^3 - 600*c^2 + 10*c)*X^21 +
    C (-c^8 + 19*c^7 - 297*c^6 + 5695*c^5 - 26060*c^4 + 4878*c^3 - 187*c^2 + c)*X^20 +
    C (-20*c^8 + 2555*c^7 - 27665*c^6 + 88135*c^5 - 25100*c^4 + 1660*c^3 - 20*c^2)*X^19 +
    C (800*c^9 - 13790*c^8 + 89755*c^7 - 227250*c^6 + 91445*c^5 - 9310*c^4 + 190*c^3)*X^18 +
    C (170*c^11 - 3910*c^10 + 39390*c^9 - 200120*c^8 + 457055*c^7 - 249090*c^6 + 36880*c^5 - 1140*c^4)*X^17 +
    C (20*c^13 - 580*c^12 + 8370*c^11 - 68880*c^10 + 318630*c^9 - 722935*c^8 + 521930*c^7 - 109085*c^6 + 4825*c^5)*X^16 +
    C (c^15 - 35*c^14 + 757*c^13 - 9908*c^12 + 79094*c^11 - 369816*c^10 + 900480*c^9 - 854036*c^8 + 248389*c^7 - 15217*c^6 - c^5)*X^15 +
    C (15*c^15 - 450*c^14 + 6855*c^13 - 60765*c^12 + 314605*c^11 - 881735*c^10 + 1099875*c^9 - 443015*c^8 + 36840*c^7 + 15*c^6)*X^14 +
    C (105*c^15 - 2640*c^14 + 30640*c^13 - 195360*c^12 + 677300*c^11 - 1119320*c^10 + 624760*c^9 - 69575*c^8 - 105*c^7)*X^13 +
    C (455*c^15 - 9700*c^14 + 88460*c^13 - 408925*c^12 + 902735*c^11 - 699400*c^10 + 103220*c^9 + 455*c^8)*X^12 +
    C (-30*c^16 + 2055*c^15 - 30555*c^14 + 196935*c^13 - 579690*c^12 + 621105*c^11 - 120185*c^10 - 1365*c^9)*X^11 +
    C (-c^18 + 29*c^17 - 592*c^16 + 9569*c^15 - 78600*c^14 + 299123*c^13 - 435082*c^12 + 108681*c^11 + 3003*c^10)*X^10 +
    C (-10*c^18 + 240*c^17 - 3170*c^16 + 27295*c^15 - 125450*c^14 + 237280*c^13 - 74305*c^12 - 5005*c^11)*X^9 +
    C (-45*c^18 + 865*c^17 - 8125*c^16 + 42540*c^15 - 97945*c^14 + 35925*c^13 + 6435*c^12)*X^8 +
    C (-120*c^18 + 1760*c^17 - 10880*c^16 + 28535*c^15 - 9715*c^14 - 6435*c^13)*X^7 +
    C (-170*c^18 + 1610*c^17 - 4555*c^16 - 1070*c^15 + 5005*c^14)*X^6 +
    C (c^20 - 20*c^19 + 60*c^18 - 370*c^17 + 2535*c^16 - 3003*c^15)*X^5 +
    C (5*c^20 - 75*c^19 + 425*c^18 - 1315*c^17 + 1365*c^16)*X^4 +
    C (10*c^20 - 105*c^19 + 385*c^18 - 455*c^17)*X^3 +
    C (10*c^20 - 65*c^19 + 105*c^18)*X^2 +
    C (5*c^20 - 15*c^19)*X^1 +
    C (c^20)*X^0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem numerator_monic (c : R) : (numerator c).Monic := by
  unfold numerator
  monicity!

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem numerator_eval {S : Type*} [CommRing S] [Algebra R S] (c : R) (x : S) :
    aeval x (numerator c) = phi (algebraMap R S c) x := by
  simp only [numerator,phi,map_add,map_mul,aeval_X,map_pow,aeval_C,map_neg,map_sub,
    map_ofNat,pow_one,pow_zero,mul_one,one_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem lift_phi [IsDomain R] [IsIntegrallyClosed R] {S : Type*} [Field S] [Algebra R S]
    [IsFractionRing R S] (c : R) (x : S) (h : phi (algebraMap R S c) x = 0) :
    ∃ a : R, algebraMap R S a = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  exact ⟨numerator c, numerator_monic c, (numerator_eval c x).trans h⟩

end M25

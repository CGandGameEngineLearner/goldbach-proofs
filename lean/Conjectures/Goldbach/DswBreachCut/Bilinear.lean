import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas
import Conjectures.Goldbach.DswBreachCut.Reflection.Basic
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.DswBreachCut.Cusp.Selberg
import Conjectures.Goldbach.DswBreachCut.Reflection.Engine
import Conjectures.Goldbach.DswBreachCut.Reflection.Final03
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.AdjoinRoot
import Conjectures.Goldbach.DswBreachCut.Reflection.Closure04

/- GaussianMap -/
section
/- Unimodular bilinear forms. After performing one additive
   orthogonality sum, the remaining solutions correspond by a
   linear change of variables, including at ramified factors. -/

namespace DswBreach.DualRows

structure Form (R : Type*) [CommRing R] where
  S : R
  u : R
  v : R
  t : R
  det : u*v-S*t = 1

namespace Form

variable {R : Type*} [CommRing R] (L : Form R)

def flip : Form R := ⟨L.S,L.v,L.u,L.t,by rw [mul_comm L.v,L.det]⟩

@[simp] theorem flip_flip : L.flip.flip = L := rfl

def value (a b x y : R) := L.S*x*y + L.u*a*y + L.v*b*x + L.t*a*b

theorem transpose (a b x y : R) : L.flip.value b a y x = L.value a b x y := by
  simp only [value,flip]
  ring

def eqn (k a m x : R) := k*(L.S*x+L.u*a)+m

def changeVar (k a x : R) := k*(L.v*x+L.t*a)

theorem split_eq (k a b l m x y : R) :
    k*L.value a b x y + l*x + m*y =
      y*L.eqn k a m x + (l*x+b*L.changeVar k a x) := by
  unfold value eqn changeVar
  ring

variable {P k j a m x s : R}

theorem change_period (k a : R) (h : P ∣ x-s) :
    P ∣ L.changeVar k a x - L.changeVar k a s := by
  rw [changeVar,changeVar,← mul_sub,add_sub_add_right_eq_sub,← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _

theorem forward (hk : P ∣ k*j-1) (hx : P ∣ L.eqn k a m x)
    (hs : P ∣ s - L.changeVar k a x) : P ∣ L.flip.eqn j m a s := by
  obtain ⟨i,hi⟩ := hk
  obtain ⟨r,hr⟩ := hx
  obtain ⟨w,hw⟩ := hs
  refine ⟨j*L.S*w+j*L.v*r-i*a,?_⟩
  simp only [eqn,changeVar,flip] at *
  linear_combination j*L.S*hw+j*L.v*hr-a*hi-j*k*a*L.det

theorem backward (hk : P ∣ k*j-1) (hx : P ∣ L.eqn k a m x)
    (hs : P ∣ s - L.changeVar k a x) : P ∣ L.flip.changeVar j m s - x := by
  obtain ⟨i,hi⟩ := hk
  obtain ⟨r,hr⟩ := hx
  obtain ⟨w,hw⟩ := hs
  refine ⟨j*L.u*w+j*L.t*r+i*x,?_⟩
  simp only [eqn,changeVar,flip] at *
  linear_combination j*L.u*hw+j*L.t*hr+x*hi+j*k*x*L.det

theorem same_phase (hk : P ∣ k*j-1) (hx : P ∣ L.eqn k a m x)
    (hs : P ∣ s - L.changeVar k a x) (l b : R) :
    P ∣ (l*x+b*L.changeVar k a x) - (b*s+l*L.flip.changeVar j m s) := by
  have h := L.backward hk hx hs
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := hs
  refine ⟨-l*d-b*e,?_⟩
  linear_combination -l*hd-b*he

end Form
end DswBreach.DualRows
end

/- DualRows -/
section
/- Complementary divisors following the simultaneous completion of two
   numerator variables. The two moduli may share arbitrary factors.
   All congruences here keep the multiplicities of those factors. -/

namespace DswBreach.DualRows

section
variable {R : Type*} [CommRing R]

structure Row (S G E A J l t x y : R) : Prop where
  inverse : S ∣ E * A - 1
  first : S ∣ x - l * E
  second : S ∣ y - t * A
  localProduct : S * G * J ∣ x * y - l * t

variable {S G E A J K l t x y m u w v : R}

theorem mix (h : Row S G E A J l t x y) (h' : Row S G E A K m u w v) :
    S ∣ x * v - l * u := by
  obtain ⟨p, hp⟩ := h.first
  obtain ⟨q, hq⟩ := h'.second
  obtain ⟨r, hr⟩ := h.inverse
  refine ⟨p * v + l * E * q + l * u * r, ?_⟩
  linear_combination v * hp + l * E * hq + l * u * hr

def cross (J K x w : R) := x * K - w * J

theorem product_congruence (h : Row S G E A J l t x y) (h' : Row S G E A K m u w v) :
    S * J * K ∣ cross J K x w * cross J K y v - cross J K l m * cross J K t u := by
  obtain ⟨p, hp⟩ := h.localProduct
  obtain ⟨q, hq⟩ := h'.localProduct
  obtain ⟨a, ha⟩ := mix h h'
  obtain ⟨b, hb⟩ := mix h' h
  refine ⟨G * (p * K + q * J) - a - b, ?_⟩
  unfold cross
  linear_combination K ^ 2 * hp + J ^ 2 * hq - J * K * ha - J * K * hb

theorem cross_residue (h : Row S G E A J l t x y) (h' : Row S G E A K m u w v) :
    S ∣ cross J K x w - cross J K l m * E := by
  obtain ⟨p,hp⟩ := h.first
  obtain ⟨q,hq⟩ := h'.first
  refine ⟨p * K - q * J, ?_⟩
  unfold cross
  linear_combination K * hp - J * hq

theorem recover_class {E' A' x' w' y' v' : R}
    (h : Row S G E A J l t x y) (h' : Row S G E A K m u w v)
    (k : Row S G E' A' J l t x' y') (k' : Row S G E' A' K m u w' v')
    (he : cross J K x w = cross J K x' w') :
    S ∣ cross J K l m * (E - E') := by
  have hd := dvd_sub (cross_residue k k') (cross_residue h h')
  rw [← he] at hd
  convert hd using 1
  ring

end

open Polynomial

variable {F : Type*} [Field F]
variable {S G E A J K l t x y m u w v : F[X]}

theorem product_exact (h : Row S G E A J l t x y) (h' : Row S G E A K m u w v)
    (hs : S ≠ 0) (hj : J ≠ 0) (hk : K ≠ 0)
    (hxy : (cross J K x w).natDegree + (cross J K y v).natDegree <
      S.natDegree + J.natDegree + K.natDegree)
    (hlt : (cross J K l m).natDegree + (cross J K t u).natDegree <
      S.natDegree + J.natDegree + K.natDegree) :
    cross J K x w * cross J K y v = cross J K l m * cross J K t u := by
  by_contra he
  have hdeg := natDegree_le_of_dvd (product_congruence h h') (sub_ne_zero.mpr he)
  rw [natDegree_mul (mul_ne_zero hs hj) hk, natDegree_mul hs hj] at hdeg
  have hm := hdeg.trans (natDegree_sub_le _ _)
  exact (not_lt.mpr hm) (max_lt (natDegree_mul_le.trans_lt hxy) (natDegree_mul_le.trans_lt hlt))

end DswBreach.DualRows
end

/- NormalizeForm -/
section
/- Normalize the content appearing in the expanded lift count. -/
namespace DswBreach.DualRows
variable {R : Type*} [CommRing R]

namespace Form

theorem product (L : Form R) (a b x y : R) :
    (L.u*a+L.S*x)*(L.v*b+L.S*y)-a*b = L.S*L.value a b x y := by
  unfold value
  linear_combination a*b*L.det

/-- Here B and C are the complementary content factors after the
    common part U of the second one with the base has been removed. -/
structure Change (L : Form R) (U B C : R) where
  N : Form R
  α : R
  β : R
  base : L.S = U*N.S
  first : B*N.u = C*L.u + N.S*α
  second : C*N.v = B*L.v + N.S*β

variable {L : Form R} {U B C : R}

theorem change_exists {s : R} (hS : L.S = U*s) (hb : IsCoprime B s)
    (hc : IsCoprime C s) : Nonempty (Change L U B C) := by
  obtain ⟨b,b',hb'⟩ := hb
  obtain ⟨c,c',hc'⟩ := hc
  let e := b*C*L.u
  let f := c*B*L.v
  let α := -b'*C*L.u
  let β := -c'*B*L.v
  have h1 : B*e = C*L.u+s*α := by
    unfold e α
    linear_combination C*L.u*hb'
  have h2 : C*f = B*L.v+s*β := by
    unfold f β
    linear_combination B*L.v*hc'
  have hd : s ∣ e*f-1 := by
    apply (IsCoprime.mul_left (show IsCoprime B s from ⟨b,b',hb'⟩)
      (show IsCoprime C s from ⟨c,c',hc'⟩)).symm.dvd_of_dvd_mul_left
    refine ⟨B*C*U*L.t + α*(C*f) + β*(C*L.u),?_⟩
    linear_combination C*f*h1+C*L.u*h2+B*C*L.det+B*C*L.t*hS
  obtain ⟨t,ht⟩ := hd
  exact ⟨⟨⟨s,e,f,t,by linear_combination ht⟩,α,β,hS,h1,h2⟩⟩

namespace Change

variable (h : Change L U B C)

theorem first_mul (D a x : R) :
    L.u*(D*U*C*a)+L.S*(D*(h.α*a+B*x)) = D*U*B*(h.N.u*a+h.N.S*x) := by
  rw [h.base]
  linear_combination -D*U*a*h.first

theorem second_mul (D b y : R) :
    L.v*(D*U*B*b)+L.S*(D*(h.β*b+C*y)) = D*U*C*(h.N.v*b+h.N.S*y) := by
  rw [h.base]
  linear_combination -D*U*b*h.second

theorem congruences (D a b x y : R) :
    B*D ∣ L.u*(D*U*C*a)+L.S*(D*(h.α*a+B*x)) ∧
    D*(U*C) ∣ L.v*(D*U*B*b)+L.S*(D*(h.β*b+C*y)) := by
  rw [h.first_mul,h.second_mul]
  exact ⟨⟨U*(h.N.u*a+h.N.S*x),by ring⟩,⟨h.N.v*b+h.N.S*y,by ring⟩⟩

theorem dual {G g J M l t x y : R} (D : R)
    (hj : g*M = D^2*B*U*C*J)
    (hr : Row h.N.S G h.N.u h.N.v J l t x y) :
    Row L.S (g*G) L.u L.v M (D*U*C*l) (D*U*B*t) (D*U*B*x) (D*U*C*y) := by
  obtain ⟨a,ha⟩ := hr.first
  obtain ⟨b,hb⟩ := hr.second
  obtain ⟨p,hp⟩ := hr.localProduct
  refine ⟨⟨L.t,by linear_combination L.det⟩,⟨D*(B*a+l*h.α),?_⟩,
    ⟨D*(C*b+t*h.β),?_⟩,⟨p,?_⟩⟩
  · rw [h.base]
    linear_combination D*U*B*ha+D*U*l*h.first
  · rw [h.base]
    linear_combination D*U*C*hb+D*U*t*h.second
  · rw [h.base]
    linear_combination D^2*U^2*B*C*hp-U*h.N.S*G*p*hj

variable [IsDomain R]

theorem scale (hs : L.S ≠ 0) (D a b x y : R) :
    L.value (D*U*C*a) (D*U*B*b) (D*(h.α*a+B*x)) (D*(h.β*b+C*y)) =
      D^2*B*U*C*h.N.value a b x y := by
  apply mul_left_cancel₀ hs
  rw [← L.product,h.first_mul,h.second_mul,h.base]
  linear_combination D^2*U^2*B*C*h.N.product a b x y

omit [IsDomain R] in
theorem coordinates {M N A E X Y : R} (he : M*E = N*A+h.N.S*Y)
    (hu : IsCoprime M U) (hc : IsCoprime M h.N.S)
    (hx : M ∣ U*(N*A+h.N.S*X)) : M ∣ X-Y := by
  apply hc.dvd_of_dvd_mul_left
  have h1 := hu.dvd_of_dvd_mul_left hx
  have h2 : M ∣ N*A+h.N.S*Y := ⟨E,he.symm⟩
  simpa only [add_sub_add_left_eq_sub,← mul_sub] using dvd_sub h1 h2

theorem first_iff {D : R} (hd : D ≠ 0) (hu : IsCoprime B U)
    (hb : IsCoprime B h.N.S) (a x : R) :
    (B*D ∣ L.u*(D*U*C*a)+L.S*x ∧ D ∣ x) ↔ ∃ w, x = D*(h.α*a+B*w) := by
  constructor
  · rintro ⟨hx,z,rfl⟩
    have hh : B ∣ U*(C*(L.u*a)+h.N.S*z) := by
      apply (mul_dvd_mul_iff_right hd).mp
      rw [h.base] at hx
      convert hx using 1
      ring
    have he : B*(h.N.u*a) = C*(L.u*a)+h.N.S*(h.α*a) := by
      linear_combination a*h.first
    obtain ⟨w,hw⟩ := h.coordinates he hu hb hh
    exact ⟨w,by linear_combination D*hw⟩
  · rintro ⟨w,rfl⟩
    exact ⟨(h.congruences D a 0 w 0).1,dvd_mul_right _ _⟩

theorem second_iff {D : R} (hd : D ≠ 0) (hu : U ≠ 0)
    (hc : IsCoprime C h.N.S) (b y : R) :
    (D*(U*C) ∣ L.v*(D*U*B*b)+L.S*y ∧ D ∣ y) ↔ ∃ w, y = D*(h.β*b+C*w) := by
  constructor
  · rintro ⟨hy,z,rfl⟩
    have hh : C ∣ B*(L.v*b)+h.N.S*z := by
      apply (mul_dvd_mul_iff_left (mul_ne_zero hd hu)).mp
      rw [h.base] at hy
      rw [mul_assoc D U C]
      convert hy using 1
      ring
    have he : C ∣ B*(L.v*b)+h.N.S*(h.β*b) :=
      ⟨h.N.v*b,by linear_combination -b*h.second⟩
    have hh' : C ∣ z-h.β*b := hc.dvd_of_dvd_mul_left
      (by simpa only [mul_sub,add_sub_add_left_eq_sub] using dvd_sub hh he)
    obtain ⟨w,hw⟩ := hh'
    exact ⟨w,by linear_combination D*hw⟩
  · rintro ⟨w,rfl⟩
    exact ⟨(h.congruences D 0 b 0 w).2,dvd_mul_right _ _⟩

end Change
end Form
end DswBreach.DualRows
end

/- LinearLifts -/
section
/- Two simultaneous linear congruences at a given residue of the unit.
   The separating divisor B need not be coprime to the content D. -/

namespace DswBreach.DualRows

variable {R : Type*} [CommRing R]

def Primitive (P a b : R) := ∃ u v w : R, u * a + v * b + w * P = 1

theorem primitive_solve {P a b x y : R} (h : Primitive P a b) (he : P ∣ b*x - a*y) :
    ∃ z : R, P ∣ x - a*z ∧ P ∣ y - b*z := by
  obtain ⟨u,v,w,hw⟩ := h
  obtain ⟨l,hl⟩ := he
  refine ⟨u*x+v*y,⟨w*x+v*l,?_⟩,⟨w*y-u*l,?_⟩⟩
  · linear_combination -x*hw + v*hl
  · linear_combination -y*hw - u*hl

theorem primitive_inj {P a b z : R} (h : Primitive P a b)
    (ha : P ∣ a*z) (hb : P ∣ b*z) : P ∣ z := by
  obtain ⟨u,v,w,hw⟩ := h
  obtain ⟨l,hl⟩ := ha
  obtain ⟨k,hk⟩ := hb
  refine ⟨u*l+v*k+w*z,?_⟩
  linear_combination -z*hw + u*hl + v*hk

def Lift (P B E S a b x y z : R) :=
  B ∣ E + S*z ∧ P ∣ x-a*z ∧ P ∣ y-b*z

def Compatible (P B D E S a b x y : R) :=
  B*D ∣ a*E+S*x ∧ B*D ∣ b*E+S*y ∧ D ∣ x ∧ D ∣ y ∧ P*D ∣ b*x - a*y

variable {P B D M E S a b x y z : R}

theorem compatible_of_lift (hp : P = B*D*M) (h : Lift P B E S (D*a) (D*b) x y z) :
    Compatible P B D E S (D*a) (D*b) x y := by
  subst P
  obtain ⟨⟨e,he⟩,⟨u,hu⟩,⟨v,hv⟩⟩ := h
  refine ⟨⟨a*e+S*M*u,?_⟩,⟨b*e+S*M*v,?_⟩,⟨a*z+B*M*u,?_⟩,
    ⟨b*z+B*M*v,?_⟩,⟨b*u-a*v,?_⟩⟩
  · linear_combination D*a*he+S*hu
  · linear_combination D*b*he+S*hv
  · linear_combination hu
  · linear_combination hv
  · linear_combination D*b*hu-D*a*hv

variable [IsDomain R]

theorem adjusted_dvd (hd : D ≠ 0) (hc : IsCoprime B S) (hz : B ∣ E + S*z)
    (h1 : B*D ∣ D*a*E+S*x) (h2 : D ∣ x) : B*D ∣ x - D*a*z := by
  obtain ⟨u,rfl⟩ := h2
  rw [show D*u-D*a*z = D*(u-a*z) by ring,mul_comm B D]
  refine mul_dvd_mul_left _ (hc.dvd_of_dvd_mul_left ?_)
  have hh : B*D ∣ S*(u-a*z)*D := by
    obtain ⟨v,hv⟩ := h1
    obtain ⟨w,hw⟩ := hz
    refine ⟨v-a*w,?_⟩
    linear_combination hv-D*a*hw
  exact (mul_dvd_mul_iff_right hd).mp hh

theorem lift_exists (hp : P = B*D*M) (hb : B ≠ 0) (hd : D ≠ 0) (hc : IsCoprime B S)
    (ht : Primitive M a b) (h : Compatible P B D E S (D*a) (D*b) x y) :
    ∃ z, Lift P B E S (D*a) (D*b) x y z := by
  subst P
  obtain ⟨u,v,hv⟩ := hc
  let t := -v*E
  have hz : B ∣ E+S*t := by
    refine ⟨u*E,?_⟩
    unfold t
    linear_combination -E*hv
  obtain ⟨hx,hy,hdx,hdy,he⟩ := h
  obtain ⟨x',h1⟩ := adjusted_dvd hd (show IsCoprime B S from ⟨u,v,hv⟩) hz hx hdx
  obtain ⟨y',h2⟩ := adjusted_dvd hd (show IsCoprime B S from ⟨u,v,hv⟩) hz hy hdy
  have hh : M ∣ b*x'-a*y' := by
    obtain ⟨w,hw⟩ := he
    refine ⟨w,mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hb hd) hd) ?_⟩
    linear_combination hw-D*b*h1+D*a*h2
  obtain ⟨l,⟨s,hs⟩,⟨r,hr⟩⟩ := primitive_solve ht hh
  obtain ⟨i,hi⟩ := hz
  refine ⟨t+B*l,⟨i+S*l,?_⟩,⟨s,?_⟩,⟨r,?_⟩⟩
  · linear_combination hi
  · linear_combination h1+B*D*hs
  · linear_combination h2+B*D*hr

theorem lift_class {w : R} (hp : P = B*D*M) (hb : B ≠ 0) (hd : D ≠ 0)
    (hc : IsCoprime B S) (ht : Primitive M a b) (h : Lift P B E S (D*a) (D*b) x y z) :
    Lift P B E S (D*a) (D*b) x y w ↔ B*M ∣ w-z := by
  subst P
  obtain ⟨he,hx,hy⟩ := h
  constructor
  · rintro ⟨he',hx',hy'⟩
    have hz : B ∣ w-z := by
      apply hc.dvd_of_dvd_mul_left
      rw [mul_sub]
      simpa only [add_sub_add_left_eq_sub] using dvd_sub he' he
    obtain ⟨t,ht'⟩ := hz
    rw [ht']
    refine mul_dvd_mul_left _ (primitive_inj ht ?_ ?_)
    · apply (mul_dvd_mul_iff_left (mul_ne_zero hb hd)).mp
      rw [show B*D*(a*t) = (x-D*a*z)-(x-D*a*w) by linear_combination -D*a*ht']
      exact dvd_sub hx hx'
    · apply (mul_dvd_mul_iff_left (mul_ne_zero hb hd)).mp
      rw [show B*D*(b*t) = (y-D*b*z)-(y-D*b*w) by linear_combination -D*b*ht']
      exact dvd_sub hy hy'
  · rintro ⟨t,ht'⟩
    obtain ⟨e,he⟩ := he
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨⟨e+S*M*t,?_⟩,⟨i-a*t,?_⟩,⟨j-b*t,?_⟩⟩
    · linear_combination he+S*ht'
    · linear_combination hi-D*a*ht'
    · linear_combination hj-D*b*ht'

end DswBreach.DualRows
end

/- RowForm -/
section
/- Convert the conditions on the two simultaneous congruences into
   one ordinary determinant test for the new form. -/
namespace DswBreach.DualRows.Form
variable {R : Type*} [CommRing R] {L : Form R}
variable {U B C D P : R}

def secondRhs (L : Form R) (b y : R) := -(L.t*b+L.u*y)

theorem rhs_pair (b y : R) :
    (L.v*b+L.S*y)*L.u+L.S*L.secondRhs b y = b := by
  unfold secondRhs
  linear_combination b*L.det

theorem second_dvd {b y : R} (hb : D ∣ b) (hy : D ∣ L.v*b+L.S*y) :
    D ∣ L.secondRhs b y ↔ D ∣ y := by
  constructor
  · intro h
    rw [show y = -(L.v*L.secondRhs b y + L.t*(L.v*b+L.S*y)) by
      unfold secondRhs
      linear_combination -y*L.det]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right hy _))
  · exact fun h => dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right h _))

theorem second_factor {b y : R} (hs : U ∣ L.S) (hy : D ∣ y) (hb : B*D ∣ b)
    (hc : D*(U*C) ∣ L.v*b+L.S*y) (hu : IsCoprime B U) [IsDomain R] (hd : D ≠ 0) :
    D*U*B ∣ b := by
  have hh : IsCoprime L.v L.S := ⟨L.u,-L.t,by linear_combination L.det⟩
  have h1 : D*U ∣ L.v*b+L.S*y :=
    (show D*U ∣ D*(U*C) by rw [← mul_assoc];exact dvd_mul_right _ _).trans hc
  have h2 : D*U ∣ L.S*y := by rw [mul_comm L.S];exact mul_dvd_mul hy hs
  have h3 : D*U ∣ L.v*b := by simpa using dvd_sub h1 h2
  obtain ⟨t,rfl⟩ := hb
  have h4 : U ∣ L.v*B*t := by
    apply (mul_dvd_mul_iff_left hd).mp
    convert h3 using 1
    ring
  have h5 := ((hh.of_isCoprime_of_dvd_right hs).mul_left hu).symm.dvd_of_dvd_mul_left h4
  obtain ⟨w,hw⟩ := h5
  exact ⟨w,by rw [hw];ring⟩

variable [IsDomain R]

theorem Change.row_iff (h : Change L U B C) (hs : L.S ≠ 0)
    (hu : U ≠ 0) (hd : D ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hbu : IsCoprime B U) (hbs : IsCoprime B h.N.S) (hcs : IsCoprime C h.N.S)
    (P a b x y : R) :
    let M := D*B*U*C*P
    let a' := D*U*C*a
    let b' := D*U*B*b
    let Y := L.v*b'+L.S*y
    (Compatible M B D L.u L.S a' Y x (L.secondRhs b' y) ∧ D*(U*C) ∣ Y) ↔
      ∃ r t, x = D*(h.α*a+B*r) ∧ y = D*(h.β*b+C*t) ∧ P ∣ h.N.value a b r t := by
  intro M a' b' Y
  have h0 : B*D ∣ b' := ⟨U*b,by unfold b';ring⟩
  have h1 : D ∣ b' := (dvd_mul_left _ _).trans h0
  have h2 : Y*x - a'*L.secondRhs b' y = L.value a' b' x y := by
    unfold Y secondRhs value
    ring
  have ht (r t : R) :
      M*D ∣ L.value a' b' (D*(h.α*a+B*r)) (D*(h.β*b+C*t)) ↔ P ∣ h.N.value a b r t := by
    unfold a' b'
    rw [h.scale hs,show M*D = D^2*B*U*C*P by unfold M;ring]
    exact mul_dvd_mul_iff_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) hb) hu) hc)
  rw [Compatible,mul_comm a' L.u,h2,show Y*L.u+L.S*L.secondRhs b' y = b' from rhs_pair _ _]
  constructor
  · rintro ⟨⟨hx,_,hdx,hy,he⟩,hy'⟩
    have dy : D ∣ Y := (dvd_mul_right _ _).trans hy'
    obtain ⟨r,hr⟩ := (h.first_iff hd hbu hbs a x).mp ⟨hx,hdx⟩
    obtain ⟨t,ht'⟩ := (h.second_iff hd hu hcs b y).mp ⟨hy',(second_dvd h1 dy).mp hy⟩
    exact ⟨r,t,hr,ht',(ht r t).mp (by rwa [← hr,← ht'])⟩
  · rintro ⟨r,t,hr,ht',he⟩
    obtain ⟨hx,hdx⟩ := (h.first_iff hd hbu hbs a x).mpr ⟨r,hr⟩
    obtain ⟨hy,hdy⟩ := (h.second_iff hd hu hcs b y).mpr ⟨t,ht'⟩
    have dy : D ∣ Y := (dvd_mul_right _ _).trans hy
    exact ⟨⟨hx,h0,hdx,(second_dvd h1 dy).mpr hdy,by rw [hr,ht'];exact (ht r t).mpr he⟩,hy⟩

end DswBreach.DualRows.Form
end

/- BoxCRT -/
section
/- Uniform residues in a polynomial interval. Averaging by a translation
   through the product of all other moduli splits off one local factor. -/
open Polynomial Finset BreachPort.OddTwin
open scoped Classical
noncomputable section
namespace DswBreach.DualRows

variable {F : Type*} [Field F]

def Periodic (P : F[X]) (f : F[X] → ℝ) :=
  ∀ x y, P ∣ x - y → f x = f y

def reduce {P : F[X]} (h : P.Monic) (x : F[X]) : V F P.natDegree :=
  ⟨Polynomial.modByMonic x P, mem_degreeLT.mpr <| by
    rw [← degree_eq_natDegree h.ne_zero]
    exact degree_modByMonic_lt x h⟩

theorem reduce_spec {P : F[X]} (h : P.Monic) (x : F[X]) : P ∣ (reduce h x).val - x :=
  dvd_modByMonic_sub x P

theorem small_eq {P : F[X]} {a b : V F P.natDegree} (h : P ∣ a.val - b.val) :
    a = b := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  exact (natDegree_le_of_dvd h hn).not_gt
    ((natDegree_lt_iff_degree_lt hn).mpr <|
      mem_degreeLT.mp ((V F P.natDegree).sub_mem a.property b.property))

theorem periodic_mul {P : F[X]} {f g : F[X] → ℝ} (h : Periodic P f) (k : Periodic P g) :
    Periodic P (fun y => f y * g y) := by
  intro x y hd
  exact congrArg₂ (· * ·) (h x y hd) (k x y hd)

theorem mul_vec {P : F[X]} (hp : P.Monic) {n j : ℕ} (hn : P.natDegree + j ≤ n)
    (t : V F j) : P * t.val ∈ V F n := by
  by_cases ht : t.val = 0
  · rw [ht,mul_zero]
    exact (V F n).zero_mem
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero hp.ne_zero ht),
    natDegree_mul hp.ne_zero ht]
  have hh := (natDegree_lt_iff_degree_lt ht).mpr (mem_degreeLT.mp t.property)
  omega

variable [Fintype F]

theorem local_sum {P Q : F[X]} (h : P.Monic) (hc : IsCoprime P Q)
    {f : F[X] → ℝ} (hf : Periodic P f) (y : F[X]) :
    (∑ t : V F P.natDegree, f (y + Q * t.val)) = ∑ t : V F P.natDegree, f t.val := by
  let g (t : V F P.natDegree) := reduce h (y + Q * t.val)
  have hg : Function.Injective g := by
    intro a b he
    have ht := dvd_sub (reduce_spec h (y + Q * b.val)) (reduce_spec h (y + Q * a.val))
    change P ∣ ((g b).val - _) - ((g a).val - _) at ht
    rw [he] at ht
    apply small_eq
    apply hc.dvd_of_dvd_mul_left
    convert ht using 1
    ring
  calc
    _ = ∑ t : V F P.natDegree, f (g t).val :=
      sum_congr rfl fun t _ => (hf _ _ (reduce_spec h _)).symm
    _ = _ := Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)) (fun t => f t.val)

def mean (n : ℕ) (f : F[X] → ℝ) :=
  (∑ y : V F n, f y.val) / (Fintype.card F : ℝ) ^ n

theorem mean_mul {P Q : F[X]} {n : ℕ} (hp : P.Monic) (hq : Q.Monic)
    (hc : IsCoprime P Q) (hn : Q.natDegree + P.natDegree ≤ n)
    {f g : F[X] → ℝ} (hf : Periodic P f) (hg : Periodic Q g) :
    mean n (fun x => f x * g x) = mean P.natDegree f * mean n g := by
  let T (t : V F P.natDegree) : V F n := ⟨Q * t.val, mul_vec hq hn t⟩
  have shift (t : V F P.natDegree) :
      (∑ y : V F n, f y.val * g y.val) =
        ∑ y : V F n, f (y.val + Q * t.val) * g y.val := by
    rw [← Equiv.sum_comp (Equiv.addRight (T t)) (fun y : V F n => f y.val * g y.val)]
    apply sum_congr rfl
    intro y _
    change f (y.val + Q * t.val) * g (y.val + Q * t.val) = _
    rw [hg (y.val + Q * t.val) y.val (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)]
  have hsum := sum_congr (s₁ := univ) rfl (fun t _ => shift t)
  rw [sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow,sum_comm] at hsum
  simp_rw [← sum_mul,local_sum hp hc hf,← mul_sum] at hsum
  have hpos : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold mean
  field_simp
  nlinarith only [hsum]

omit [Fintype F] in
theorem periodic_prod {S : Finset F[X]} {f : F[X] → F[X] → ℝ}
    (h : ∀ P ∈ S, Periodic P (f P)) :
    Periodic (∏ P ∈ S, P) (fun x => ∏ P ∈ S, f P x) := by
  intro x y hx
  exact prod_congr rfl fun P hp => h P hp x y ((dvd_prod_of_mem (fun P => P) hp).trans hx)

theorem mean_prod {S : Finset F[X]} {n : ℕ} {f : F[X] → F[X] → ℝ}
    (h : ∀ P ∈ S, Periodic P (f P)) (hm : ∀ P ∈ S, P.Monic)
    (hc : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q)
    (hn : ∑ P ∈ S, P.natDegree ≤ n) :
    mean n (fun x => ∏ P ∈ S, f P x) = ∏ P ∈ S, mean P.natDegree (f P) := by
  induction S using Finset.induction_on with
  | empty =>
    have hp : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [mean,card_V,hp]
  | @insert P S hP ih =>
    have sub := subset_insert P S
    have h0 := mem_insert_self P S
    have hm' : ∀ Q ∈ S, Q.Monic := fun Q hQ => hm Q (sub hQ)
    have h' : ∀ Q ∈ S, Periodic Q (f Q) := fun Q hQ => h Q (sub hQ)
    have hQ : (∏ Q ∈ S, Q).Monic := monic_prod_of_monic _ _ hm'
    have hcp : IsCoprime P (∏ Q ∈ S, Q) := IsCoprime.prod_right fun Q hq =>
      hc P h0 Q (sub hq) (fun he => hP (he ▸ hq))
    rw [sum_insert hP] at hn
    have hdeg : (∏ Q ∈ S, Q).natDegree + P.natDegree ≤ n := by
      rw [natDegree_prod_of_monic S _ hm',add_comm]
      exact hn
    simp_rw [prod_insert hP]
    rw [mean_mul (hm P h0) hQ hcp hdeg (h P h0) (periodic_prod h'),
      ih h' hm' (fun Q hq R hr => hc Q (sub hq) R (sub hr)) (by omega)]

end DswBreach.DualRows
end
end

/- Gaussian -/
section
/- Reciprocity for a unit multiple of a unimodular bilinear form.
   No inverse of the leading coefficient is used. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows.Form
variable {F : Type*} [Field F] [Fintype F] {P k j : F[X]}
variable (L : Form F[X]) (ψ : AddChar F ℂ)

def gauss (P k a b l m : F[X]) : ℂ :=
  ∑ x : V F P.natDegree, ∑ y : V F P.natDegree,
    residueChar F ψ P (k * L.value a b x.val y.val + l*x.val + m*y.val)

def single (P k a b l m : F[X]) : ℂ :=
  ∑ x ∈ (univ : Finset (V F P.natDegree)).filter (fun x => P ∣ L.eqn k a m x.val),
    residueChar F ψ P (l*x.val + b*L.changeVar k a x.val)

theorem gauss_eq_single (hp : P.Monic) (hψ : ψ ≠ 1) (k a b l m : F[X]) :
    L.gauss ψ P k a b l m = (Fintype.card F:ℂ)^P.natDegree * L.single ψ P k a b l m := by
  rw [gauss,single,sum_filter,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [split_eq,residueChar_add,← sum_mul]
  rw [sum_V_residueChar_eq_ite ψ hψ (show P ∈ M F P.natDegree from ⟨hp,rfl⟩)]
  rw [ite_mul,zero_mul,mul_ite,mul_zero]

theorem gauss_transpose (P k a b l m : F[X]) :
    L.gauss ψ P k a b l m = L.flip.gauss ψ P k b a m l := by
  rw [gauss,gauss,sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [transpose,add_right_comm]

theorem single_reciprocal (hp : P.Monic) (hk : P ∣ k*j-1) (a b l m : F[X]) :
    L.single ψ P k a b l m = L.flip.single ψ P j m l b a := by
  have hj : P ∣ j*k-1 := by rw [mul_comm];exact hk
  let f (x : V F P.natDegree) := reduce hp (L.changeVar k a x.val)
  have hf (x : V F P.natDegree) : P ∣ (f x).val - L.changeVar k a x.val :=
    reduce_spec hp _
  unfold single
  refine sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,L.forward hk (mem_filter.mp hx).2 (hf x)⟩
  · intro x hx y hy h
    have h1 := L.backward hk (mem_filter.mp hx).2 (hf x)
    have h2 := L.backward hk (mem_filter.mp hy).2 (hf y)
    rw [h] at h1
    exact small_eq (by simpa only [sub_sub_sub_cancel_left] using dvd_sub h2 h1)
  · intro s hs
    let x := reduce hp (L.flip.changeVar j m s.val)
    have hx : P ∣ x.val - L.flip.changeVar j m s.val := reduce_spec hp _
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,L.flip.forward hj (mem_filter.mp hs).2 hx⟩,
      small_eq ?_⟩
    have h := L.flip.backward hj (mem_filter.mp hs).2 hx
    rw [flip_flip] at h
    simpa only [sub_add_sub_cancel] using dvd_add (hf x) h
  · intro x hx
    exact residueChar_eq_of_dvd_sub ψ hp (L.same_phase hk (mem_filter.mp hx).2 (hf x) l b)

theorem gauss_reciprocal (hp : P.Monic) (hψ : ψ ≠ 1) (hk : P ∣ k*j-1)
    (a b l m : F[X]) :
    L.gauss ψ P k a b l m = L.gauss ψ P j l m a b := by
  rw [gauss_transpose L ψ P j,gauss_eq_single L ψ hp hψ,
    gauss_eq_single L.flip ψ hp hψ,single_reciprocal L ψ hp hk]

end DswBreach.DualRows.Form
end
end

/- PrimitiveGauss -/
section
/- Exchange the character parameters and the two linear frequencies
   after summing over invertible multiples of a bilinear form. -/

open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows

variable {F : Type*} [Field F] {P : F[X]}

def inverseOf (hp : P.Monic) (x : V F P.natDegree) :=
  reduce hp (modInv x.val P)

theorem inv_spec (hp : P.Monic) {x : V F P.natDegree} (h : IsCoprime x.val P) :
    P ∣ x.val * (inverseOf hp x).val - 1 := by
  have h1 := dvd_mul_of_dvd_left (reduce_spec hp (modInv x.val P)) x.val
  rw [mul_comm]
  simpa only [inverseOf,sub_mul,sub_add_sub_cancel] using dvd_add h1 (modInv_mul_sub_one_dvd h)

theorem inv_coprime (hp : P.Monic) {x : V F P.natDegree} (h : IsCoprime x.val P) :
    IsCoprime (inverseOf hp x).val P := by
  obtain ⟨u,hu⟩ := inv_spec hp h
  exact ⟨x.val,-u,by linear_combination hu⟩

theorem inv_inv (hp : P.Monic) {x : V F P.natDegree} (h : IsCoprime x.val P) :
    inverseOf hp (inverseOf hp x) = x := by
  have hc := inv_coprime hp h
  have hi := inv_spec hp hc
  have hh := inv_spec hp h
  rw [mul_comm x.val] at hh
  apply small_eq
  apply hc.symm.dvd_of_dvd_mul_left
  rw [mul_sub]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hi hh

variable [Fintype F]
namespace Form
variable (L : Form F[X]) (ψ : AddChar F ℂ)

def primitiveGauss (P a b l m : F[X]) : ℂ :=
  ∑ k ∈ (univ : Finset (V F P.natDegree)).filter (fun k => IsCoprime k.val P),
    L.gauss ψ P k.val a b l m

theorem primitive_reciprocal (hp : P.Monic) (hψ : ψ ≠ 1) (a b l m : F[X]) :
    L.primitiveGauss ψ P a b l m = L.primitiveGauss ψ P l m a b := by
  unfold primitiveGauss
  refine sum_bij (fun x _ => inverseOf hp x) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,inv_coprime hp (mem_filter.mp hx).2⟩
  · intro x hx y hy h
    exact (inv_inv hp (mem_filter.mp hx).2).symm.trans
      ((congrArg (inverseOf hp) h).trans (inv_inv hp (mem_filter.mp hy).2))
  · intro x hx
    have h := (mem_filter.mp hx).2
    exact ⟨inverseOf hp x, mem_filter.mpr ⟨mem_univ _,inv_coprime hp h⟩,inv_inv hp h⟩
  · exact fun x hx => L.gauss_reciprocal ψ hp hψ (inv_spec hp (mem_filter.mp hx).2) a b l m

def deltaSum (P a b l m : F[X]) : ℂ :=
  ∑ x : V F P.natDegree, ∑ y : V F P.natDegree,
    if P ∣ L.value a b x.val y.val then residueChar F ψ P (l*x.val+m*y.val) else 0

theorem orthogonal (hp : P.Monic) (hψ : ψ ≠ 1) (a b l m : F[X]) :
    (∑ k : V F P.natDegree, L.gauss ψ P k.val a b l m) =
      (Fintype.card F:ℂ)^P.natDegree * L.deltaSum ψ P a b l m := by
  simp only [gauss,deltaSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [add_assoc (_ * L.value _ _ _ _),residueChar_add,← sum_mul]
  rw [sum_V_residueChar_eq_ite ψ hψ (show P ∈ M F P.natDegree from ⟨hp,rfl⟩)]
  simp [ite_mul,mul_ite]

end Form
end DswBreach.DualRows
end
end

/- ScaleGauss -/
section
/- A common factor of the multiplier and the modulus can be
   canceled precisely when both linear frequencies are divisible. -/

open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine BreachPort.FruitG1.Selberg
open scoped Classical
noncomputable section
namespace DswBreach.DualRows

variable {F : Type*} [Field F] [Fintype F] {D P : F[X]}

theorem periodic_sum (hd : D.Monic) (hp : P.Monic) (f : F[X] → ℂ)
    (h : ∀ x y, P ∣ x-y → f x = f y) :
    (∑ x : V F (D*P).natDegree, f x.val) =
      (Fintype.card F:ℂ)^D.natDegree * ∑ y : V F P.natDegree, f y.val := by
  let g := fun x : V F (D*P).natDegree => reduce hp x.val
  have hg (x : V F (D*P).natDegree) (y : V F P.natDegree) :
      g x = y ↔ P ∣ x.val-y.val := by
    have h1 : P ∣ (g x).val-x.val := reduce_spec hp x.val
    exact ⟨fun he => by rw [he] at h1;exact dvd_sub_comm.mp h1,
      fun he => small_eq (by simpa using dvd_add h1 he)⟩
  rw [← sum_fiberwise_of_maps_to (g := g) (t := univ) (fun _ _ => mem_univ _),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [hg,sum_filter]
  rw [sum_lifts hd hp _ f (fun {x y} h' => h x y ((dvd_mul_left _ _).trans h'))]
  have hh (z : V F D.natDegree) : f (y.val + P*z.val) = f y.val :=
    h _ _ (by rw [add_sub_cancel_left];exact dvd_mul_right _ _)
  simp_rw [hh]
  rw [sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow]

namespace Form
variable (L : Form F[X]) (ψ : AddChar F ℂ)

theorem gauss_vanish (hd : D.Monic) (hp : P.Monic) (hψ : ψ ≠ 1)
    {m : F[X]} (hm : ¬ D ∣ m) (k a b l : F[X]) :
    L.gauss ψ (D*P) (D*k) a b l m = 0 := by
  rw [gauss_eq_single L ψ (hd.mul hp) hψ,single]
  have hh (x : F[X]) : ¬ D*P ∣ L.eqn (D*k) a m x := by
    intro h
    apply hm
    have he := (dvd_mul_right _ _).trans h
    unfold eqn at he
    simpa using dvd_sub he (dvd_mul_of_dvd_left (dvd_mul_right D k) (L.S*x+L.u*a))
  simp [hh]

theorem single_scale (hd : D.Monic) (hp : P.Monic) (k a b l m : F[X]) :
    L.single ψ (D*P) (D*k) a b (D*l) (D*m) =
      (Fintype.card F:ℂ)^D.natDegree * L.single ψ P k a b l m := by
  have he (x : F[X]) : D*P ∣ L.eqn (D*k) a (D*m) x ↔ P ∣ L.eqn k a m x := by
    rw [show L.eqn (D*k) a (D*m) x = D * L.eqn k a m x by unfold eqn;ring,
      mul_dvd_mul_iff_left hd.ne_zero]
  have hs (x : F[X]) :
      residueChar F ψ (D*P) (D*l*x+b*L.changeVar (D*k) a x) =
        residueChar F ψ P (l*x+b*L.changeVar k a x) := by
    rw [show D*l*x+b*L.changeVar (D*k) a x = D*(l*x+b*L.changeVar k a x)
      by unfold changeVar;ring,char_scale ψ hd hp]
  unfold single
  simp_rw [sum_filter,he,hs]
  refine periodic_sum hd hp (fun x => if P ∣ L.eqn k a m x then
    residueChar F ψ P (l*x+b*L.changeVar k a x) else 0) ?_
  intro x y h
  have h1 : P ∣ L.eqn k a m x - L.eqn k a m y := by
    rw [eqn,eqn,add_sub_add_right_eq_sub,← mul_sub,add_sub_add_right_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  have h2 : P ∣ L.eqn k a m x ↔ P ∣ L.eqn k a m y :=
    ⟨fun h => by simpa using dvd_sub h h1,fun h => by simpa using dvd_add h1 h⟩
  rw [h2]
  split
  · apply residueChar_eq_of_dvd_sub ψ hp
    rw [add_sub_add_comm,← mul_sub,← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right (L.change_period k a h) _)
  · rfl

theorem gauss_scale (hd : D.Monic) (hp : P.Monic) (hψ : ψ ≠ 1) (k a b l m : F[X]) :
    L.gauss ψ (D*P) (D*k) a b l m =
      if D ∣ l ∧ D ∣ m then
        ((Fintype.card F:ℂ)^D.natDegree)^2 * L.gauss ψ P k a b (l/D) (m/D)
      else 0 := by
  split
  · rename_i h
    have h1 := EuclideanDomain.mul_div_cancel' hd.ne_zero h.1
    have h2 := EuclideanDomain.mul_div_cancel' hd.ne_zero h.2
    rw [gauss_eq_single L ψ (hd.mul hp) hψ,gauss_eq_single L ψ hp hψ,
      hd.natDegree_mul hp,pow_add]
    have hs := L.single_scale ψ hd hp k a b (l/D) (m/D)
    rw [h1,h2] at hs
    rw [hs]
    ring
  · rename_i h
    rcases not_and_or.mp h with hl | hm
    · rw [gauss_transpose,L.flip.gauss_vanish ψ hd hp hψ hl]
    · exact L.gauss_vanish ψ hd hp hψ hm k a b l

end Form
end DswBreach.DualRows
end
end

/- Content -/
section
/- Isolate the content of two entries at a monic modulus by inversion
   on common divisors. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] {N D a b : F[X]}

def divisors3 (N a b : F[X]) := (monicDivisors N).filter (fun D => D ∣ a ∧ D ∣ b)

theorem mem_divisors3 (hn : N ≠ 0) :
    D ∈ divisors3 N a b ↔ D.Monic ∧ D ∣ N ∧ D ∣ a ∧ D ∣ b := by
  rw [divisors3,mem_filter,mem_monicDivisors_iff hn,and_assoc]

def common (N a b : F[X]) :=
  normalize (EuclideanDomain.gcd (EuclideanDomain.gcd a b) N)

theorem dvd_common :
    D ∣ common N a b ↔ D ∣ N ∧ D ∣ a ∧ D ∣ b := by
  rw [common,(normalize_associated _).dvd_iff_dvd_right]
  constructor
  · intro h
    have he := h.trans (EuclideanDomain.gcd_dvd_left _ _)
    exact ⟨h.trans (EuclideanDomain.gcd_dvd_right _ _),he.trans
      (EuclideanDomain.gcd_dvd_left _ _),he.trans (EuclideanDomain.gcd_dvd_right _ _)⟩
  · exact fun h => EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd h.2.1 h.2.2) h.1

theorem common_mem (hn : N.Monic) (a b : F[X]) : common N a b ∈ divisors3 N a b := by
  rw [mem_divisors3 hn.ne_zero,← dvd_common]
  exact ⟨monic_normalize fun h => hn.ne_zero (zero_dvd_iff.mp (h ▸
    EuclideanDomain.gcd_dvd_right (EuclideanDomain.gcd a b) N)),dvd_refl _⟩

theorem primitive_iff :
    Primitive N a b ↔ IsCoprime (EuclideanDomain.gcd a b) N := by
  constructor
  · rintro ⟨u,v,w,he⟩
    obtain ⟨x,hx⟩ := EuclideanDomain.gcd_dvd_left a b
    obtain ⟨y,hy⟩ := EuclideanDomain.gcd_dvd_right a b
    refine ⟨u*x+v*y,w,?_⟩
    linear_combination he-u*hx-v*hy
  · rintro ⟨u,v,he⟩
    rw [EuclideanDomain.gcd_eq_gcd_ab] at he
    exact ⟨u*EuclideanDomain.gcdA a b,u*EuclideanDomain.gcdB a b,v,by
      linear_combination he⟩

theorem primitive_quot (hn : N.Monic) (hd : D ∈ divisors3 N a b) :
    Primitive (N/D) (a/D) (b/D) ↔ D = common N a b := by
  obtain ⟨hm,dn,da,db⟩ := (mem_divisors3 hn.ne_zero).mp hd
  have dd := dvd_common.mpr ⟨dn,da,db⟩
  have hc := ((mem_divisors3 hn.ne_zero).mp (common_mem hn a b)).1
  have hp := EuclideanDomain.mul_div_cancel' hm.ne_zero dn
  have ha := EuclideanDomain.mul_div_cancel' hm.ne_zero da
  have hb := EuclideanDomain.mul_div_cancel' hm.ne_zero db
  constructor
  · rintro ⟨u,v,w,he⟩
    obtain ⟨h1,h2,h3⟩ := dvd_common.mp (dvd_refl (common N a b))
    have hd' : common N a b ∣ D := by
      rw [show D = u*a+v*b+w*N by
        linear_combination -D*he+u*ha+v*hb+w*hp]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h3 _))
        (dvd_mul_of_dvd_right h1 _)
    exact eq_of_monic_of_dvd_of_natDegree_le hc hm hd' (natDegree_le_of_dvd dd hc.ne_zero)
  · intro he
    rw [primitive_iff]
    apply IsRelPrime.isCoprime
    intro e h1 h2
    have h3 : D*e ∣ common N a b := by
      rw [dvd_common]
      exact ⟨hp ▸ mul_dvd_mul_left D h2,
        ha ▸ mul_dvd_mul_left D (h1.trans (EuclideanDomain.gcd_dvd_left _ _)),
        hb ▸ mul_dvd_mul_left D (h1.trans (EuclideanDomain.gcd_dvd_right _ _))⟩
    rw [← he] at h3
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hm.ne_zero).mp (by simpa using h3))

theorem primitive_sum (hn : N.Monic) (a b : F[X]) :
    (∑ C ∈ divisors3 N a b, (moebius F C : ℝ)) = if Primitive N a b then 1 else 0 := by
  rw [primitive_iff,coprime_indicator_eq_sum_monicDivisors hn,← sum_filter]
  have hh (D : F[X]) : D ∣ EuclideanDomain.gcd a b ↔ D ∣ a ∧ D ∣ b :=
    ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
      h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
      fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩
  simp_rw [hh]
  rfl

theorem content_sum (hn : N.Monic) (a b : F[X]) (f : F[X] → ℝ) :
    (∑ D ∈ divisors3 N a b, ∑ C ∈ divisors3 (N/D) (a/D) (b/D),
      (moebius F C : ℝ) * f D) = f (common N a b) := by
  simp_rw [← sum_mul]
  rw [sum_eq_single_of_mem (common N a b) (common_mem hn a b)]
  · have hd := common_mem hn a b
    rw [primitive_sum (div_monic_of_mem_monicDivisors hn (mem_filter.mp hd).1).1,
      ite_eq_left ((primitive_quot hn hd).mpr rfl),one_mul]
  · intro D hd he
    rw [primitive_sum (div_monic_of_mem_monicDivisors hn (mem_filter.mp hd).1).1,
      ite_eq_right (mt (primitive_quot hn hd).mp he),zero_mul]

end DswBreach.DualRows
end
end

/- DeltaDual -/
section
/- Exact interchange of the two frequencies with the two parameters
   in a modular determinant sum. Both paired contents are retained. -/

open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine BreachPort.FruitG1.Selberg
open scoped Classical
noncomputable section
namespace DswBreach.DualRows

variable {F : Type*} [Field F] [Fintype F] {D P : F[X]}

theorem sum_multiples_box (hd : D.Monic) (hp : P.Monic) (f : F[X] → ℂ) :
    (∑ x ∈ (univ : Finset (V F (D*P).natDegree)).filter (fun x => D ∣ x.val), f x.val) =
      ∑ y : V F P.natDegree, f (D*y.val) := by
  symm
  refine sum_bij (fun y _ => (⟨D*y.val,mul_mem hd hp y⟩ : V F (D*P).natDegree)) ?_ ?_ ?_ ?_
  · exact fun y _ => mem_filter.mpr ⟨mem_univ _,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Subtype.ext (mul_left_cancel₀ hd.ne_zero (congrArg Subtype.val h))
  · intro x hx
    obtain ⟨y,hy⟩ := (mem_filter.mp hx).2
    have hm : y ∈ V F P.natDegree := by
      by_cases h : y = 0
      · simp [h]
      have hh := mem_degreeLT.mp x.property
      rw [hy,← natDegree_lt_iff_degree_lt (mul_ne_zero hd.ne_zero h),natDegree_mul hd.ne_zero h,
        hd.natDegree_mul hp] at hh
      exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h).mp (Nat.lt_of_add_lt_add_left hh))
    exact ⟨⟨y,hm⟩,mem_univ _,Subtype.ext hy.symm⟩
  · exact fun _ _ => rfl

theorem sum_units (hp : P.Monic) (f : F[X] → ℂ) :
    (∑ x ∈ (univ : Finset (V F P.natDegree)).filter (fun x => IsCoprime x.val P), f x.val) =
      ∑ D ∈ monicDivisors P, (moebius F D : ℂ) *
        ∑ y : V F (P/D).natDegree, f (D*y.val) := by
  rw [sum_filter]
  have hh (x : F[X]) : (if IsCoprime x P then f x else 0) =
      ∑ D ∈ monicDivisors P, (moebius F D : ℂ) * (if D ∣ x then f x else 0) := by
    have he := congrArg (· * f x) (coprime_indicator_eq_sum_monicDivisors (R := ℂ) hp x)
    simpa only [sum_mul,ite_mul,mul_ite,one_mul,zero_mul,mul_zero] using he
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun D hD => ?_
  rw [← mul_sum,← sum_filter]
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hp hD
  have hd := ((mem_monicDivisors_iff hp.ne_zero).mp hD).1
  generalize P / D = Q at hm he ⊢
  subst P
  rw [sum_multiples_box hd hm]

namespace Form
variable (L : Form F[X]) (ψ : AddChar F ℂ)

def deltaMu (P a b l m : F[X]) : ℂ :=
  ∑ B ∈ divisors3 P l m, (moebius F B:ℂ) * (Fintype.card F:ℂ)^B.natDegree *
    L.deltaSum ψ (P/B) a b (l/B) (m/B)

theorem primitive_eq_deltaMu (hp : P.Monic) (hψ : ψ ≠ 1) (a b l m : F[X]) :
    L.primitiveGauss ψ P a b l m =
      (Fintype.card F:ℂ)^P.natDegree * L.deltaMu ψ P a b l m := by
  rw [primitiveGauss,sum_units hp (fun k => L.gauss ψ P k a b l m),deltaMu,divisors3,
    sum_filter,mul_sum]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hp hD
  have hd := ((mem_monicDivisors_iff hp.ne_zero).mp hD).1
  generalize P / D = Q at hm he ⊢
  subst P
  simp_rw [L.gauss_scale ψ hd hm hψ]
  split
  · rw [← mul_sum,L.orthogonal ψ hm hψ,hd.natDegree_mul hm,pow_add]
    ring
  · simp

theorem delta_reciprocal (hp : P.Monic) (hψ : ψ ≠ 1) (a b l m : F[X]) :
    L.deltaSum ψ P a b l m =
      ∑ D ∈ divisors3 P l m, (Fintype.card F:ℂ)^D.natDegree *
        L.deltaMu ψ (P/D) (l/D) (m/D) a b := by
  have hq : (Fintype.card F:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_left_cancel₀ (pow_ne_zero P.natDegree hq)
  rw [← L.orthogonal ψ hp hψ,sum_by_content hp (fun k => L.gauss ψ P k a b l m),
    divisors3,sum_filter,mul_sum]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hp hD
  have hd := ((mem_monicDivisors_iff hp.ne_zero).mp hD).1
  generalize P / D = Q at hm he ⊢
  subst P
  simp_rw [L.gauss_scale ψ hd hm hψ]
  split
  · rw [← mul_sum,← primitiveGauss,L.primitive_reciprocal ψ hm hψ,
      L.primitive_eq_deltaMu ψ hm hψ,hd.natDegree_mul hm,pow_add]
    ring
  · simp

end Form
end DswBreach.DualRows
end
end

/- BoxCompletion -/
section
/- Finite Fourier inversion for a translated polynomial interval. -/

open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine BreachPort.OddTwin.Char3Prop26Final
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F] {P : F[X]} {d h : ℕ}

theorem translated (hp : P.Monic) (hd : d ≤ P.natDegree) (A : F[X])
    (f : F[X] → ℂ) (hf : ∀ x y, P ∣ x-y → f x = f y) :
    (∑ u : V F d, f (A+u.val)) =
      ∑ x ∈ (univ : Finset (V F P.natDegree)).filter
        (fun x => Polynomial.modByMonic (x.val-A) P ∈ V F d), f x.val := by
  let i (u : V F d) := reduce hp (A+u.val)
  have hu (u : V F d) : P ∣ (i u).val - (A+u.val) := reduce_spec hp _
  have sub (u : V F d) : u.val ∈ V F P.natDegree :=
    mem_degreeLT.mpr ((mem_degreeLT.mp u.property).trans_le (by exact_mod_cast hd))
  refine sum_bij (fun u _ => i u) ?_ ?_ ?_ ?_
  · intro u _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have he : reduce hp ((i u).val-A) = ⟨u.val,sub u⟩ := by
      apply small_eq
      convert dvd_add (reduce_spec hp ((i u).val-A)) (hu u) using 1
      dsimp
      abel
    change (reduce hp ((i u).val-A)).val ∈ V F d
    rw [he]
    exact u.property
  · intro u _ v _ he
    have h1 := hu v
    rw [← he] at h1
    have h2 := dvd_sub h1 (hu u)
    rw [sub_sub_sub_cancel_left,add_sub_add_left_eq_sub] at h2
    have h3 : (⟨u.val,sub u⟩ : V F P.natDegree) = ⟨v.val,sub v⟩ := small_eq h2
    exact Subtype.ext (congrArg (fun x : V F P.natDegree => x.val) h3)
  · intro x hx
    let u : V F d := ⟨_,(mem_filter.mp hx).2⟩
    have ht : P ∣ u.val-(x.val-A) := reduce_spec hp _
    refine ⟨u,mem_univ _,small_eq ?_⟩
    convert dvd_add (hu u) ht using 1
    abel
  · exact fun u _ => (hf _ _ (hu u)).symm

theorem complete_box (hp : P.Monic) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hn : d + h = P.natDegree) (A : F[X]) (f : F[X] → ℂ)
    (hf : ∀ x y, P ∣ x-y → f x = f y) :
    (Fintype.card F:ℂ)^h * (∑ u : V F d, f (A+u.val)) =
      ∑ l : V F h, ∑ x : V F P.natDegree,
        residueChar F ψ P ((x.val-A)*l.val) * f x.val := by
  rw [translated hp (by omega) A f hf,sum_filter,mul_sum,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul,sum_V_residueChar_mul_eq_ite (show h ≤ P.natDegree by omega) hψ hp rfl,
    show P.natDegree-h=d by omega,ite_mul,mul_ite,zero_mul,mul_zero]

end DswBreach.DualRows
end
end

/- CountLifts -/
section
/- Count simultaneous lifts without assuming that the modulus
   is squarefree. The reduced congruences specify just one class. -/

open Polynomial Finset BreachPort.OddTwin
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F]
variable {P B D M : F[X]}

/- Reindexing adapted from xiao-qiu-qiu,
   OddtwinSignedSieveProducts.Selberg, revision 4f319140d5. -/
theorem card_class (hd : D.Monic) (hm : M.Monic) (z : F[X]) :
    ((univ : Finset (V F (D*M).natDegree)).filter (fun w => M ∣ w.val-z)).card =
      Fintype.card F ^ D.natDegree := by
  let lift := fun u : V F D.natDegree => reduce (hd.mul hm) (z+M*u.val)
  have hmod (u : V F D.natDegree) : D*M ∣ (lift u).val - (z+M*u.val) :=
    reduce_spec _ _
  rw [← card_V,← card_univ]
  symm
  refine card_bij (fun u _ => lift u) ?_ ?_ ?_
  · intro u _
    have hu := (dvd_mul_left M D).trans (hmod u)
    exact mem_filter.mpr ⟨mem_univ _, by
      simpa only [sub_add_eq_sub_sub, sub_add_cancel] using dvd_add hu (dvd_mul_right M u.val)⟩
  · intro u _ v _ huv
    have hv := hmod v
    rw [← huv] at hv
    have h := dvd_sub hv (hmod u)
    rw [sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, ← mul_sub, mul_comm D M] at h
    exact small_eq ((mul_dvd_mul_iff_left hm.ne_zero).mp h)
  · intro x hx
    obtain ⟨t, ht⟩ := (mem_filter.mp hx).2
    refine ⟨reduce hd t, mem_univ _, small_eq ?_⟩
    have hdiv : D*M ∣ z+M*(reduce hd t).val-x.val := by
      rw [show z+M*(reduce hd t).val-x.val = M*((reduce hd t).val-t) by linear_combination -ht,
        mul_comm D M]
      exact mul_dvd_mul_left M (reduce_spec hd t)
    simpa only [sub_add_sub_cancel] using dvd_add (hmod (reduce hd t)) hdiv

theorem count_lift {E S a b x y : F[X]} (hp : P = B*D*M) (hb : B.Monic)
    (hd : D.Monic) (hm : M.Monic) (hc : IsCoprime B S) (ht : Primitive M a b) :
    ((univ : Finset (V F P.natDegree)).filter
      (fun w => Lift P B E S (D*a) (D*b) x y w.val)).card =
      if Compatible P B D E S (D*a) (D*b) x y then Fintype.card F ^ D.natDegree else 0 := by
  by_cases h : Compatible P B D E S (D*a) (D*b) x y
  · obtain ⟨z,hz⟩ := lift_exists hp hb.ne_zero hd.ne_zero hc ht h
    rw [ite_eq_left h]
    simp_rw [lift_class hp hb.ne_zero hd.ne_zero hc ht hz]
    rw [show P = D*(B*M) by rw [hp]; ring]
    exact card_class hd (hb.mul hm) z
  · rw [ite_eq_right h,card_eq_zero,filter_eq_empty_iff]
    exact fun _ _ hu => h (compatible_of_lift hp hu)

end DswBreach.DualRows
end
end

/- UnitRows -/
section
/- A row of the modular inverse map written as a sum over divisors.
   All common factors of a column with the modulus are allowed. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows

variable {F : Type*} [Field F] {P S E B : F[X]}

def excluded (P S : F[X]) := (monicDivisors P).filter fun B => IsCoprime B S

theorem unit_sum (hp : P.Monic) (hc : IsCoprime E S) (z : F[X]) :
    (if IsCoprime (E+S*z) P then (1:ℝ) else 0) =
      ∑ B ∈ excluded P S, if B ∣ E+S*z then (moebius F B : ℝ) else 0 := by
  rw [coprime_indicator_eq_sum_monicDivisors hp,← sum_filter,← sum_filter]
  have hh : IsCoprime (E+S*z) S := by
    obtain ⟨u,v,h⟩ := hc
    exact ⟨u,v-u*z,by linear_combination h⟩
  congr 1
  ext B
  simp only [excluded,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,hh.of_isCoprime_of_dvd_left h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

variable [Fintype F]

def unitsCount (P E S a b x y : F[X]) : ℝ :=
  ((univ : Finset (V F P.natDegree)).filter fun z =>
    IsCoprime (E+S*z.val) P ∧ P ∣ x-a*z.val ∧ P ∣ y-b*z.val).card

def liftCount (P B E S a b x y : F[X]) : ℝ :=
  ((univ : Finset (V F P.natDegree)).filter fun z => Lift P B E S a b x y z.val).card

theorem unit_inversion (hp : P.Monic) (hc : IsCoprime E S) (a b x y : F[X]) :
    unitsCount P E S a b x y =
      ∑ B ∈ excluded P S, (moebius F B : ℝ) * liftCount P B E S a b x y := by
  unfold unitsCount liftCount
  simp_rw [← sum_boole,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : P ∣ x - a*z.val ∧ P ∣ y-b*z.val
  · simpa only [Lift,h,and_true,mul_ite,mul_one,mul_zero] using unit_sum hp hc z.val
  · simp only [Lift,h,and_false,↓reduceIte,mul_zero,sum_const_zero]

def rowTerm (P B D E S a b x y : F[X]) : ℝ :=
  if Compatible P B D E S a b x y then (Fintype.card F:ℝ) ^ D.natDegree else 0

theorem count_at_content (hp : P.Monic) (hb : B ∈ excluded P S) (E a b x y : F[X]) :
    liftCount P B E S a b x y = rowTerm P B (common (P/B) a b) E S a b x y := by
  obtain ⟨hb,hc⟩ := mem_filter.mp hb
  have bm := ((mem_monicDivisors_iff hp.ne_zero).mp hb).1
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hp hb
  let D := common (P/B) a b
  have hd := common_mem hm a b
  obtain ⟨hn,hp',_⟩ := div_monic_of_mem_monicDivisors hm (mem_filter.mp hd).1
  obtain ⟨dm,_,da,db⟩ := (mem_divisors3 hm.ne_zero).mp hd
  have ht := (primitive_quot hm hd).mpr rfl
  have heq : P = B*D*((P/B)/D) := by rw [mul_assoc,hp',he]
  have hs := count_lift (E := E) (x := x) (y := y) heq bm dm hn hc ht
  rw [EuclideanDomain.mul_div_cancel' dm.ne_zero da,EuclideanDomain.mul_div_cancel' dm.ne_zero db] at hs
  rw [liftCount,hs,Nat.cast_ite,Nat.cast_pow,Nat.cast_zero,rowTerm]

theorem units_formula (hp : P.Monic) (hc : IsCoprime E S) (a b x y : F[X]) :
    unitsCount P E S a b x y =
      ∑ B ∈ excluded P S, (moebius F B : ℝ) *
        ∑ D ∈ divisors3 (P/B) a b, ∑ C ∈ divisors3 (P/B/D) (a/D) (b/D),
          (moebius F C : ℝ) * rowTerm P B D E S a b x y := by
  rw [unit_inversion hp hc]
  refine sum_congr rfl fun B hb => ?_
  rw [count_at_content hp hb]
  exact congrArg (_ * ·) (content_sum
    (div_monic_of_mem_monicDivisors hp (mem_filter.mp hb).1).1 a b
    (fun D => rowTerm P B D E S a b x y)).symm

end DswBreach.DualRows
end
end

/- LinearCount -/
section
/- Count solutions of an arbitrary linear congruence by divisor
   inversion. The two coefficients can both vanish. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F] {P a x : F[X]}

def linCount (P a x : F[X]) : ℝ :=
  ((univ : Finset (V F P.natDegree)).filter (fun z => P ∣ x - a*z.val)).card

theorem lin_common (hp : P.Monic) (a x : F[X]) :
    linCount P a x =
      if common P a 0 ∣ x then (Fintype.card F:ℝ)^(common P a 0).natDegree else 0 := by
  have hh : (1:F[X]) ∈ excluded P 1 := by
    rw [excluded,mem_filter,mem_monicDivisors_iff hp.ne_zero]
    exact ⟨⟨monic_one,one_dvd _⟩,isCoprime_one_left⟩
  have h := count_at_content hp hh 0 a 0 x 0
  simpa [linCount,liftCount,Lift,rowTerm,Compatible] using h

theorem lin_bound (hp : P.Monic) (a x : F[X]) :
    linCount P a x ≤ (Fintype.card F:ℝ)^(common P a x).natDegree := by
  rw [lin_common hp]
  split
  · rename_i h
    have h0 := dvd_common.mp (dvd_refl (common P a 0))
    have hd : common P a 0 ∣ common P a x := dvd_common.mpr ⟨h0.1,h0.2.1,h⟩
    have hm := ((mem_divisors3 hp.ne_zero).mp (common_mem hp a x)).1
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
      (natDegree_le_of_dvd hd hm.ne_zero)
  · positivity

theorem lin_divisors (hp : P.Monic) (a x : F[X]) :
    linCount P a x = ∑ D ∈ monicDivisors P, ∑ C ∈ monicDivisors (P/D),
      if D*C ∣ a ∧ D ∣ x then (moebius F C : ℝ) * (Fintype.card F:ℝ)^D.natDegree
      else 0 := by
  rw [lin_common hp]
  let f (D : F[X]) := if D ∣ x then (Fintype.card F:ℝ)^D.natDegree else 0
  refine (content_sum hp a 0 f).symm.trans ?_
  rw [divisors3,sum_filter]
  refine sum_congr rfl fun D hd => ?_
  have hm := ((mem_monicDivisors_iff hp.ne_zero).mp hd).1
  by_cases ha : D ∣ a
  · have he (C : F[X]) : D*C ∣ a ↔ C ∣ a/D := by
      have hh : D*C ∣ D*(a/D) ↔ C ∣ a/D := mul_dvd_mul_iff_left hm.ne_zero
      rwa [EuclideanDomain.mul_div_cancel' hm.ne_zero ha] at hh
    simp_rw [divisors3,sum_filter]
    simp [ha,he,f,ite_and]
  · rw [ite_eq_right (fun h => ha h.1)]
    symm
    refine sum_eq_zero fun C _ => ite_eq_right ?_
    exact fun h => ha ((dvd_mul_right _ _).trans h.1)

end DswBreach.DualRows
end
end

/- RootMoment -/
section
/- Local root-count moments for the quadratic appearing after both
   translations. In a complete residue field the mean of the root
   count minus one is exactly minus the reciprocal field size. -/
open Finset
open scoped Classical
noncomputable section

namespace DswBreach.DualRows

variable {F : Type*} [Field F] [Fintype F]

def rootsAt (c y : F) : Finset F :=
  univ.filter fun x => x ^ 2 - y * x + c = 0

def bias (c y : F) : ℝ := ((rootsAt c y).card : ℝ) - 1

theorem mem_rootsAt {c x y : F} :
    x ∈ rootsAt c y ↔ x ^ 2 - y * x + c = 0 := by
  simp [rootsAt]

theorem at_most_two (c y : F) : (rootsAt c y).card ≤ 2 := by
  rcases (rootsAt c y).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · simp [h]
  apply le_trans _ (card_le_two (a := x) (b := y - x))
  apply card_le_card
  intro z hz
  have h : (z - x) * (z - (y - x)) = 0 := by
    linear_combination (mem_rootsAt.mp hz) - (mem_rootsAt.mp hx)
  simpa only [mem_insert,mem_singleton,mul_eq_zero,sub_eq_zero] using h

theorem square_bias_le (c y : F) : bias c y * bias c y ≤ 1 := by
  have hm : ((rootsAt c y).card : ℝ) ≤ 2 := by exact_mod_cast at_most_two c y
  have hl : 0 ≤ ((rootsAt c y).card : ℝ) := Nat.cast_nonneg _
  unfold bias
  nlinarith

theorem total_roots {c : F} (hc : c ≠ 0) :
    ∑ y : F, (rootsAt c y).card = Fintype.card F - 1 := by
  let f (x : F) := (x ^ 2 + c) / x
  have h (y : F) : rootsAt c y = (univ.erase (0 : F)).filter (fun x => f x = y) := by
    ext x
    rw [mem_rootsAt, mem_filter, mem_erase, and_iff_left (mem_univ x)]
    by_cases hx : x = 0
    · subst x
      simp [hc]
    rw [and_iff_right hx,show f x = (x ^ 2 + c) / x from rfl,div_eq_iff hx]
    constructor <;> intro h
    · linear_combination h
    · linear_combination h
  simp_rw [h]
  rw [← card_eq_sum_card_fiberwise (s := univ.erase (0 : F)) (t := univ) (f := f) (fun _ _ => mem_univ _),
      card_erase_of_mem (mem_univ _),card_univ]

theorem total_bias {c : F} (hc : c ≠ 0) : ∑ y : F, bias c y = -1 := by
  unfold bias
  rw [sum_sub_distrib,← Nat.cast_sum,total_roots hc,sum_const,card_univ,nsmul_eq_mul,
    mul_one,Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos),Nat.cast_one]
  ring

theorem total_square (c : F) :
    0 ≤ ∑ y : F, bias c y * bias c y ∧
    ∑ y : F, bias c y * bias c y ≤ (Fintype.card F : ℝ) := by
  refine ⟨sum_nonneg fun y _ => mul_self_nonneg _,?_⟩
  apply (sum_le_sum (s := univ) (fun y _ => square_bias_le c y)).trans
  simp

end DswBreach.DualRows
end
end

/- LocalBias -/
section
open Polynomial Finset BreachPort.OddTwin
open scoped Classical
noncomputable section
namespace DswBreach.DualRows

variable {F : Type*} [Field F] {P : F[X]}

def fieldEquiv (hm : P.Monic) : V F P.natDegree ≃ AdjoinRoot P := by
  refine Equiv.ofBijective (fun x => AdjoinRoot.mk P x.val) ⟨?_,?_⟩
  · intro x y h
    apply small_eq
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, sub_eq_zero]
    exact h
  · intro y
    obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨reduce hm f, ?_⟩
    exact sub_eq_zero.mp (by rw [← map_sub]; exact AdjoinRoot.mk_eq_zero.mpr (reduce_spec hm f))

variable [Fintype F]

def localBias (c P y : F[X]) : ℝ :=
  if h : P.Monic ∧ Irreducible P then
    letI : Fact (Irreducible P) := ⟨h.2⟩
    letI : Fintype (AdjoinRoot P) := Fintype.ofEquiv _ (fieldEquiv h.1)
    bias (AdjoinRoot.mk P c) (AdjoinRoot.mk P y)
  else 0

theorem local_periodic (c P : F[X]) : Periodic P (localBias c P) := by
  intro x y h
  have he := AdjoinRoot.mk_eq_zero.mpr h
  rw [map_sub,sub_eq_zero] at he
  unfold localBias
  split
  · rw [he]
  · rfl

theorem local_mean {c : F[X]} (h : P.Monic ∧ Irreducible P) (hc : ¬ P ∣ c) :
    mean P.natDegree (localBias c P) = -1 / (Fintype.card F : ℝ) ^ P.natDegree := by
  let _ : Fact (Irreducible P) := ⟨h.2⟩
  let _ : Fintype (AdjoinRoot P) := Fintype.ofEquiv _ (fieldEquiv h.1)
  have hn : AdjoinRoot.mk P c ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hc
  have he := Equiv.sum_comp (fieldEquiv h.1) (bias (AdjoinRoot.mk P c))
  rw [total_bias hn] at he
  unfold mean
  congr 1
  simp only [localBias,dite_eq_left h]
  exact he

theorem square_bound (c P y : F[X]) : localBias c P y * localBias c P y ≤ 1 := by
  unfold localBias
  split
  · rename_i h
    let _ : Fact (Irreducible P) := ⟨h.2⟩
    let _ : Fintype (AdjoinRoot P) := Fintype.ofEquiv _ (fieldEquiv h.1)
    exact square_bias_le _ _
  · simp

theorem square_mean (c P : F[X]) :
    |mean P.natDegree (fun y => localBias c P y * localBias c P y)| ≤ 1 := by
  have hq : 0 < (Fintype.card F : ℝ) ^ P.natDegree := by positivity
  have hn : 0 ≤ ∑ y : V F P.natDegree, localBias c P y.val * localBias c P y.val :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  unfold mean
  rw [abs_of_nonneg (div_nonneg hn hq.le),div_le_iff₀ hq,one_mul]
  apply (sum_le_sum (s := univ) (fun y _ => square_bound c P y.val)).trans
  simp [card_V]

end DswBreach.DualRows
end
end

/- Covariance -/
section
open Polynomial Finset BreachPort.OddTwin
open scoped Classical
noncomputable section
namespace DswBreach.DualRows

variable {F : Type*} [Field F] [Fintype F]

def weight (c : F[X]) (S : Finset F[X]) (y : F[X]) :=
  ∏ P ∈ S, localBias c P y

def doubled (c : F[X]) (W : Finset F[X]) (P y : F[X]) :=
  if P ∈ W then localBias c P y * localBias c P y else localBias c P y

theorem weight_mul (c : F[X]) (S T : Finset F[X]) (y : F[X]) :
    weight c S y * weight c T y = ∏ P ∈ S ∪ T, doubled c (S ∩ T) P y := by
  unfold weight
  rw [← prod_union_inter]
  have hs : (S ∪ T).filter (fun P => P ∈ S ∩ T) = S ∩ T := by
    ext P
    simp only [mem_filter,mem_union,mem_inter]
    tauto
  conv_lhs =>
    rhs
    arg 1
    rw [← hs]
  rw [prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro P _
  unfold doubled
  split <;> simp_all

theorem periodic_doubled (c : F[X]) (W : Finset F[X]) (P : F[X]) :
    Periodic P (doubled c W P) := by
  unfold doubled
  by_cases h : P ∈ W
  · simp only [ite_eq_left h]
    exact periodic_mul (local_periodic c P) (local_periodic c P)
  · simp only [ite_eq_right h]
    exact local_periodic c P

theorem local_cost {c P : F[X]} (W : Finset F[X])
    (hp : P.Monic ∧ Irreducible P) (hc : ¬ P ∣ c) :
    |mean P.natDegree (doubled c W P)| * (Fintype.card F : ℝ) ^ P.natDegree ≤
      if P ∈ W then (Fintype.card F : ℝ) ^ P.natDegree else 1 := by
  unfold doubled
  by_cases h : P ∈ W
  · simp only [ite_eq_left h]
    exact mul_le_of_le_one_left (by positivity) (square_mean c P)
  · simp only [ite_eq_right h]
    have hn : 0 < (Fintype.card F : ℝ) ^ P.natDegree := by positivity
    rw [local_mean hp hc, abs_div, abs_neg, abs_one, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']

omit [Fintype F] in
theorem distinct_coprime {P Q : F[X]} (hp : P.Monic ∧ Irreducible P)
    (hq : Q.Monic ∧ Irreducible Q) (hne : P ≠ Q) : IsCoprime P Q := by
  rw [hp.2.coprime_iff_not_dvd]
  intro hd
  exact hne (eq_of_monic_of_associated hp.1 hq.1 (hp.2.associated_of_dvd hq.2 hd))

def size (S : Finset F[X]) := ∑ P ∈ S, P.natDegree

lemma mul_compare {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hs := subset_insert i s
    have hf' : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (hs hj)
    have hm := mem_insert_self i s
    exact mul_le_mul (hfg i hm) (ih hf' fun j hj => hfg j (hs hj)) (prod_nonneg hf')
      ((hf i hm).trans (hfg i hm))

set_option maxHeartbeats 450000 in
theorem covariance {S T : Finset F[X]} {c : F[X]} {n : ℕ}
    (hp : ∀ P ∈ S ∪ T, P.Monic ∧ Irreducible P)
    (hc : ∀ P ∈ S ∪ T, ¬ P ∣ c)
    (hn : size S + size T ≤ n) :
    |mean n (fun y => weight c S y * weight c T y)| *
      (Fintype.card F : ℝ) ^ (size S + size T) ≤
      (Fintype.card F : ℝ) ^ (2 * size (S ∩ T)) := by
  let q := (Fintype.card F : ℝ)
  let f := doubled c (S ∩ T)
  have hu : size (S ∪ T) + size (S ∩ T) = size S + size T :=
    sum_union_inter
  have hd : size (S ∪ T) ≤ n := by omega
  have he : mean n (fun y => weight c S y * weight c T y) =
      ∏ P ∈ S ∪ T, mean P.natDegree (f P) := by
    simp_rw [weight_mul]
    exact mean_prod (fun P _ => periodic_doubled c _ P) (fun P h => (hp P h).1)
      (fun P h Q k => distinct_coprime (hp P h) (hp Q k)) hd
  have hs : (S ∪ T).filter (fun P => P ∈ S ∩ T) = S ∩ T := by
    ext P
    simp only [mem_filter,mem_union,mem_inter]
    tauto
  have hb : |∏ P ∈ S ∪ T, mean P.natDegree (f P)| * q ^ size (S ∪ T) ≤ q ^ size (S ∩ T) := by
    rw [Finset.abs_prod,size,← prod_pow_eq_pow_sum,← prod_mul_distrib]
    apply (mul_compare (fun _ _ => by positivity)
      (fun P h => local_cost (S ∩ T) (hp P h) (hc P h))).trans
    rw [← prod_filter,hs,prod_pow_eq_pow_sum]
    exact le_rfl
  rw [he,← hu,pow_add,← mul_assoc,two_mul,pow_add]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end DswBreach.DualRows
end
end

/- Harmonic -/
section
open Polynomial Finset BreachPort.OddTwin
open scoped Classical
noncomputable section

namespace DswBreach.DualRows
variable {F : Type*} [Field F]
variable {B S T : Finset F[X]} {g : ℕ}

def layers (B : Finset F[X]) (g : ℕ) :=
  B.powerset.filter fun S => size S ≤ g

theorem mem_layers : S ∈ layers B g ↔ S ⊆ B ∧ size S ≤ g := by
  simp [layers]

theorem mem_down (h : S ∈ layers B g) (hTS : T ⊆ S) : T ∈ layers B g := by
  obtain ⟨hb,hm⟩ := mem_layers.mp h
  refine mem_layers.mpr ⟨hTS.trans hb, ?_⟩
  exact (sum_le_sum_of_subset hTS).trans hm

theorem factors_eq (hp : ∀ P ∈ B, P.Monic ∧ Irreducible P)
    (hS : S ⊆ B) (hT : T ⊆ B) (he : ∏ P ∈ S, P = ∏ P ∈ T, P) : S = T := by
  have sub {D E : Finset F[X]} (hD : D ⊆ B) (hE : E ⊆ B) (h : ∏ P ∈ D, P = ∏ P ∈ E, P) :
      D ⊆ E := by
    intro P hP
    by_contra hn
    have hi := hp P (hD hP)
    have hc : IsCoprime P (∏ Q ∈ E, Q) := IsCoprime.prod_right fun Q hq =>
      distinct_coprime hi (hp Q (hE hq)) (fun he => hn (he ▸ hq))
    rw [← h] at hc
    exact hi.2.not_isUnit (hc.isUnit_of_dvd (dvd_prod_of_mem (fun Q => Q) hP))
  exact Subset.antisymm (sub hS hT he) (sub hT hS he.symm)

variable [Fintype F]

theorem layer_card (hp : ∀ P ∈ B, P.Monic ∧ Irreducible P) (g i : ℕ) :
    ((layers B g).filter (fun S => size S = i)).card ≤ Fintype.card F ^ i := by
  let W := (univ : Finset (M F i)).image Subtype.val
  have hc : W.card ≤ Fintype.card F ^ i := card_image_le.trans_eq (by rw [card_univ,card_M])
  refine le_trans (card_le_card_of_injOn (fun S : Finset F[X] => ∏ P ∈ S, P) ?_ ?_) hc
  · intro S hS
    obtain ⟨hS,hi⟩ := mem_filter.mp hS
    have hm : ∀ P ∈ S, P.Monic := fun P h => (hp P ((mem_layers.mp hS).1 h)).1
    have hd : (∏ P ∈ S, P).natDegree = i := (natDegree_prod_of_monic S _ hm).trans hi
    exact mem_image.mpr ⟨⟨_,monic_prod_of_monic S _ hm,hd⟩,mem_univ _,rfl⟩
  · intro S hS T hT
    exact factors_eq hp (mem_layers.mp (mem_filter.mp hS).1).1
      (mem_layers.mp (mem_filter.mp hT).1).1

def cost (S : Finset F[X]) := ((Fintype.card F : ℝ) ^ size S)⁻¹

theorem cost_pos (S : Finset F[X]) : 0 < cost S := by
  unfold cost
  positivity

theorem harmonic (hp : ∀ P ∈ B, P.Monic ∧ Irreducible P) (g : ℕ) :
    (∑ S ∈ layers B g, cost S) ≤ (g : ℝ) + 1 := by
  have hmap : ∀ S ∈ layers B g, size S ∈ range (g + 1) :=
    fun S h => mem_range.mpr (Nat.lt_succ_of_le (mem_layers.mp h).2)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply le_trans (b := ∑ _i ∈ range (g + 1), (1 : ℝ))
  · apply sum_le_sum
    intro i _
    let L := (layers B g).filter (fun S => size S = i)
    have he : ∑ S ∈ L, cost S = (L.card : ℝ) * ((Fintype.card F : ℝ) ^ i)⁻¹ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun S h => by rw [cost,(mem_filter.mp h).2]
    rw [he,← div_eq_mul_inv,div_le_one (by positivity)]
    exact_mod_cast layer_card hp g i
  · simp

theorem triple_bound (hp : ∀ P ∈ B, P.Monic ∧ Irreducible P) (g : ℕ) :
    (∑ S ∈ layers B g, ∑ T ∈ layers B g, cost (S ∩ T) * cost (S \ T) * cost (T \ S)) ≤
      ((g : ℝ) + 1)^3 := by
  let L := layers B g
  let f (p : Finset F[X] × Finset F[X]) :=
    ((p.1 ∩ p.2, p.1 \ p.2), p.2 \ p.1)
  let z (w : (Finset F[X] × Finset F[X]) × Finset F[X]) := cost w.1.1 * cost w.1.2 * cost w.2
  have hi : Function.Injective f := by
    let recover (w : (Finset F[X] × Finset F[X]) × Finset F[X]) :=
      (w.1.1 ∪ w.1.2, w.1.1 ∪ w.2)
    have hl : Function.LeftInverse recover f := by
      rintro ⟨S,T⟩
      apply Prod.ext <;> ext P <;> simp only [recover,f,mem_union,mem_inter,mem_sdiff] <;> tauto
    exact hl.injective
  have hs : (L ×ˢ L).image f ⊆ (L ×ˢ L) ×ˢ L := by
    intro w hw
    obtain ⟨⟨S,T⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_down ha inter_subset_left,mem_down ha sdiff_subset⟩,
      mem_down hb sdiff_subset⟩
  have hz (w) : 0 ≤ z w := mul_nonneg
    (mul_nonneg (cost_pos _).le (cost_pos _).le) (cost_pos _).le
  calc
    _ = ∑ w ∈ (L ×ˢ L).image f, z w := by rw [sum_image hi.injOn,sum_product]
    _ ≤ ∑ w ∈ (L ×ˢ L) ×ˢ L, z w := sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => hz w)
    _ = (∑ S ∈ L, cost S) ^ 3 := by
      simp only [sum_product,z,← mul_sum,← sum_mul]
      ring
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => (cost_pos _).le) (harmonic hp g) _

end DswBreach.DualRows
end
end

/- MeanSquare -/
section
/- Square-root bound for the complete-interval second moment of an
   expansion in the local root-count errors with bounded coefficients. -/

open Polynomial Finset BreachPort.OddTwin
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F] {B S T : Finset F[X]} {g n : ℕ} {c : F[X]}

theorem kernel_bound (hp : ∀ P ∈ B, P.Monic ∧ Irreducible P) (hc : ∀ P ∈ B, ¬ P ∣ c)
    (hn : 2 * g ≤ n) (hs : S ∈ layers B g) (ht : T ∈ layers B g) :
    |mean n (fun y => weight c S y * weight c T y)| ≤
      (Fintype.card F : ℝ)^g * (cost (S ∩ T) * cost (S \ T) * cost (T \ S)) := by
  obtain ⟨hsb,hsg⟩ := mem_layers.mp hs
  obtain ⟨htb,htg⟩ := mem_layers.mp ht
  have sub : S ∪ T ⊆ B := union_subset hsb htb
  have hm := covariance (S := S) (T := T) (c := c) (n := n)
    (fun P h => hp P (sub h)) (fun P h => hc P (sub h)) (by omega)
  have ha : size (S \ T) + size (S ∩ T) = size S := by
    unfold size
    rw [← sdiff_inter_self_left, sum_sdiff inter_subset_left]
  have hb : size (T \ S) + size (S ∩ T) = size T := by
    rw [inter_comm]
    unfold size
    rw [← sdiff_inter_self_left, sum_sdiff inter_subset_left]
  let q := (Fintype.card F : ℝ)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hqp : 0 < q := by linarith
  calc
    _ ≤ q ^ (2 * size (S ∩ T)) / q ^ (size S + size T) :=
      (le_div_iff₀ (by positivity)).mpr hm
    _ = q ^ size (S ∩ T) * (cost (S ∩ T) * cost (S \ T) * cost (T \ S)) := by
      unfold cost
      rw [← ha,← hb,two_mul]
      change _ = q ^ _ * ((q ^ _)⁻¹ * (q ^ _)⁻¹ * (q ^ _)⁻¹)
      simp only [pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega))
      (mul_nonneg (mul_nonneg (cost_pos _).le (cost_pos _).le) (cost_pos _).le)

theorem mean_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → F[X] → ℝ) :
    mean n (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, mean n (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

theorem mean_scale (n : ℕ) (b : ℝ) (f : F[X] → ℝ) :
    mean n (fun y => b * f y) = b * mean n f := by
  unfold mean
  rw [← mul_sum,mul_div_assoc]

theorem mean_expand (S : Finset (Finset F[X])) (n : ℕ) (c : F[X])
    (a : Finset F[X] → ℝ) :
    mean n (fun y => (∑ A ∈ S, a A * weight c A y) ^ 2) =
      ∑ A ∈ S, ∑ D ∈ S, a A * a D * mean n (fun y => weight c A y * weight c D y) := by
  have he (y : F[X]) :
      (∑ A ∈ S, a A * weight c A y) ^ 2 =
        ∑ A ∈ S, ∑ D ∈ S, a A * a D * (weight c A y * weight c D y) := by
    rw [sq,sum_mul_sum]
    exact sum_congr rfl fun A _ => sum_congr rfl fun D _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [mean_sum S n (fun A y => ∑ D ∈ S, a A * a D * (weight c A y * weight c D y))]
  refine sum_congr rfl fun A _ => ?_
  rw [mean_sum S n (fun D y => a A * a D * (weight c A y * weight c D y))]
  exact sum_congr rfl fun D _ => mean_scale n _ (fun y => weight c A y * weight c D y)

set_option maxHeartbeats 500000 in
theorem mean_square (hp : ∀ P ∈ B, P.Monic ∧ Irreducible P)
    (hc : ∀ P ∈ B, ¬ P ∣ c) (hn : 2 * g ≤ n)
    {a : Finset F[X] → ℝ} {C : ℝ} (ha : ∀ A ∈ layers B g, |a A| ≤ C) :
    mean n (fun y => (∑ A ∈ layers B g, a A * weight c A y) ^ 2) ≤
      C ^ 2 * (Fintype.card F : ℝ)^g * ((g : ℝ) + 1)^3 := by
  rw [mean_expand]
  apply le_trans _ (mul_le_mul_of_nonneg_left (triple_bound hp g) (by positivity :
    0 ≤ C ^ 2 * (Fintype.card F : ℝ)^g))
  simp_rw [mul_sum]
  refine sum_le_sum fun S hs => sum_le_sum fun T ht => ?_
  rw [mul_assoc (C ^ 2)]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,pow_two]
  exact mul_le_mul (mul_le_mul (ha S hs) (ha T ht) (abs_nonneg _) ((abs_nonneg _).trans (ha S hs)))
    (kernel_bound hp hc hn hs ht) (abs_nonneg _) (mul_self_nonneg _)

end DswBreach.DualRows
end
end

/- Density -/
section
/- The local density of an affine bilinear congruence. The complete
   average separates into coefficients supported on a fixed divisor
   of the determinant and a free complementary divisor. -/

open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F]
variable {P K D C : F[X]}

theorem periodic_mean {n : ℕ} (hp : P.Monic) (hn : P.natDegree ≤ n)
    {f : F[X] → ℝ} (hf : Periodic P f) : mean n f = mean P.natDegree f := by
  have h : Periodic (1:F[X]) (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  have hq : (Fintype.card F:ℝ) ≠ 0 := by positivity
  have hm : mean n (fun _ : F[X] => (1:ℝ)) = 1 := by
    simp [mean,card_V,hq]
  simpa only [hm,mul_one] using mean_mul hp monic_one isCoprime_one_right
    (by simpa using hn : (1:F[X]).natDegree + P.natDegree ≤ n) hf h

def testRow (K D S U V T x : F[X]) : ℝ :=
  if K ∣ U+S*x ∧ D ∣ T+V*x then 1 else 0

omit [Fintype F] in
theorem periodic_test (hd : D ∣ K) (S U V T : F[X]) :
    Periodic K (testRow K D S U V T) := by
  intro x y h
  have h1 : K ∣ U+S*x-(U+S*y) := by
    rw [add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right h _
  have h2 : D ∣ T+V*x-(T+V*y) := by
    rw [add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right (hd.trans h) _
  have iff_dvd {a b c : F[X]} (h : c ∣ a-b) : c ∣ a ↔ c ∣ b :=
    ⟨fun ha => by simpa using dvd_sub ha h,fun hb => by simpa using dvd_add h hb⟩
  rw [testRow,testRow,iff_dvd h1,iff_dvd h2]

omit [Fintype F] in
theorem test_det (hd : D ∣ K) (S U V T : F[X]) (h : ¬ D ∣ U*V-S*T) (x : F[X]) :
    testRow K D S U V T x = 0 := by
  apply ite_eq_right
  rintro ⟨h1,h2⟩
  apply h
  obtain ⟨a,ha⟩ := hd.trans h1
  obtain ⟨b,hb⟩ := h2
  refine ⟨a*V-S*b,?_⟩
  linear_combination V*ha-S*hb

def coeffRow (D C S U V T : F[X]) : ℝ :=
  (moebius F C:ℝ) * (Fintype.card F:ℝ)^D.natDegree *
    mean (D*C).natDegree (testRow (D*C) D S U V T)

def density (P S U V T : F[X]) : ℝ :=
  mean P.natDegree (fun x => linCount P (U+S*x) (-(T+V*x)))

theorem density_formula (hp : P.Monic) (S U V T : F[X]) :
    density P S U V T =
      ∑ D ∈ monicDivisors P, ∑ C ∈ monicDivisors (P/D), coeffRow D C S U V T := by
  have he (x : F[X]) : linCount P (U+S*x) (-(T+V*x)) =
      ∑ D ∈ monicDivisors P, ∑ C ∈ monicDivisors (P/D),
        (moebius F C:ℝ) * (Fintype.card F:ℝ)^D.natDegree * testRow (D*C) D S U V T x := by
    rw [lin_divisors hp]
    simp only [testRow,mul_ite,mul_one,mul_zero,dvd_neg]
  rw [density]
  simp_rw [he,mean_sum]
  refine sum_congr rfl fun D hd => sum_congr rfl fun C hc => ?_
  have hm := ((mem_monicDivisors_iff hp.ne_zero).mp hd).1
  obtain ⟨h1,h2,_⟩ := div_monic_of_mem_monicDivisors hp hd
  obtain ⟨h3,h4⟩ := (mem_monicDivisors_iff h1.ne_zero).mp hc
  have h5 : D*C ∣ P := h2 ▸ mul_dvd_mul_left _ h4
  rw [mean_scale,periodic_mean (hm.mul h3) (natDegree_le_of_dvd h5 hp.ne_zero)
    (periodic_test (dvd_mul_right _ _) _ _ _ _),coeffRow]

end DswBreach.DualRows
end
end

/- MobiusRows -/
section
/- Expand the multiplicative root count as a sum over squarefree
   divisors. The resulting coefficients are sums of the polynomial
   Möbius function with a coprimality restriction. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.AsymmetricRough
open BreachPort.OddTwin.Char3Prop26Closure
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] {P Q T : F[X]} {S : Finset F[X]}
variable [Fintype F] {g : ℕ}

def base (T : F[X]) (g : ℕ) := (smallPrimes (F := F) g).filter fun P => ¬ P ∣ T

theorem base_prime (h : P ∈ base T g) : P.Monic ∧ Irreducible P := by
  obtain ⟨hm,hi,_⟩ := mem_smallPrimes.mp (mem_filter.mp h).1
  exact ⟨hm,hi⟩

theorem in_base {Q : M F g} (h : IsCoprime Q.val T) : factorSet Q.val ⊆ base T g := by
  intro P hp
  obtain ⟨hi,hm,hd⟩ := (mem_factorSet Q.property.1.ne_zero).mp hp
  have hn := natDegree_le_of_dvd hd Q.property.1.ne_zero
  rw [Q.property.2] at hn
  exact mem_filter.mpr ⟨mem_smallPrimes.mpr ⟨hm,hi,hn⟩,fun ht =>
    hi.not_isUnit (h.isUnit_of_dvd' hd ht)⟩

omit [Fintype F] in
theorem prod_iff {Q : F[X]} (hq : Q ≠ 0) (hp : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (∏ P ∈ S, P) ∣ Q ↔ S ⊆ factorSet Q := by
  constructor
  · exact fun hd P h => (mem_factorSet hq).mpr
      ⟨(hp P h).2,(hp P h).1,(dvd_prod_of_mem (fun P => P) h).trans hd⟩
  · intro h
    exact Finset.prod_dvd_of_coprime (fun P a R b => distinct_coprime (hp P a) (hp R b))
      fun P hp => ((mem_factorSet hq).mp (h hp)).2.2

theorem filter_eq (Q : M F g) (h : IsCoprime Q.val T) :
    (layers (base T g) g).filter (fun S => (∏ P ∈ S, P) ∣ Q.val) =
      (factorSet Q.val).powerset := by
  ext S
  rw [mem_filter,mem_layers,mem_powerset]
  constructor
  · rintro ⟨⟨hs,_⟩,hd⟩
    exact (prod_iff Q.property.1.ne_zero (fun _ h => base_prime (hs h))).mp hd
  · intro hs
    have hb := hs.trans (in_base h)
    have hp : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun _ h => base_prime (hb h)
    have hd := (prod_iff Q.property.1.ne_zero hp).mpr hs
    have hn := natDegree_le_of_dvd hd Q.property.1.ne_zero
    rw [Q.property.2,natDegree_prod_of_monic S _ (fun _ h => (hp _ h).1)] at hn
    exact ⟨⟨hb,hn⟩,hd⟩

def coeffSum (T : F[X]) (g : ℕ) (S : Finset F[X]) : ℝ :=
  ∑ Q ∈ (univ : Finset (M F g)).filter (fun Q => IsCoprime Q.val T),
    if (∏ P ∈ S, P) ∣ Q.val then (moebius F Q.val : ℝ) else 0

def rootSum (T c : F[X]) (g : ℕ) (y : F[X]) : ℝ :=
  ∑ Q ∈ (univ : Finset (M F g)).filter (fun Q => IsCoprime Q.val T),
    (moebius F Q.val : ℝ) * ∏ P ∈ factorSet Q.val, (1 + localBias c P y)

theorem root_expand (T c : F[X]) (g : ℕ) (y : F[X]) :
    rootSum T c g y =
      ∑ S ∈ layers (base T g) g, coeffSum T g S * weight c S y := by
  unfold rootSum coeffSum weight
  simp_rw [sum_mul]
  rw [sum_comm (s := layers (base T g) g)]
  refine sum_congr rfl fun Q hQ => ?_
  rw [prod_one_add, mul_sum]
  simp_rw [ite_mul,zero_mul,← sum_filter,filter_eq Q (mem_filter.mp hQ).2]

/- Adapted from the monic reindexing by xiao-qiu-qiu,
   OddtwinSignedSieveProducts.Cusp, revision 4f319140d5. -/
theorem sum_multiples (hp : P.Monic) {j : ℕ} (hj : P.natDegree + j = g) (f : F[X] → ℝ) :
    (∑ Q ∈ (univ : Finset (M F g)).filter (fun Q => P ∣ Q.val), f Q.val) =
      ∑ A : M F j, f (P * A.val) := by
  let h : M F j → M F g := fun A => ⟨P * A.val,hp.mul A.property.1,
    by rw [hp.natDegree_mul A.property.1,A.property.2,hj]⟩
  symm
  refine sum_bij (fun A _ => h A) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun A _ => mem_filter.mpr ⟨mem_univ _,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Subtype.ext (mul_left_cancel₀ hp.ne_zero (congrArg Subtype.val he))
  · intro Q hQ
    obtain ⟨A,he⟩ := (mem_filter.mp hQ).2
    have hm := hp.of_mul_monic_left (show (P * A).Monic by rw [← he]; exact Q.property.1)
    have hd := Q.property.2
    rw [he,hp.natDegree_mul hm] at hd
    exact ⟨⟨A,hm,by omega⟩,mem_univ _,Subtype.ext he.symm⟩

omit [Fintype F] in
theorem restrict_mul (hc : IsCoprime P T) (A : F[X]) :
    (if IsCoprime (P * A) T then (moebius F (P * A) : ℝ) else 0) =
      (moebius F P : ℝ) * (if IsCoprime A (P * T) then (moebius F A : ℝ) else 0) := by
  by_cases h : IsCoprime A (P * T)
  · have ha := h.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
    have ht := h.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
    rw [ite_eq_left h,ite_eq_left (hc.mul_left ht),moebius,moebius,moebius,
      ha.symm.isRelPrime.moebius_mul,Int.cast_mul]
  rw [ite_eq_right h,mul_zero]
  split
  · rename_i ht
    have hn : ¬ Squarefree (P * A) := fun hs => h
      ((squarefree_mul_iff.mp hs).1.isCoprime.symm.mul_right
        (ht.of_isCoprime_of_dvd_left (dvd_mul_left _ _)))
    rw [moebius,UniqueFactorizationMonoid.moebius_of_not_squarefree hn,Int.cast_zero]
  · rfl

theorem coeff_eval (h : S ∈ layers (base T g) g) :
    let P := ∏ p ∈ S, p
    coeffSum T g S = (moebius F P : ℝ) *
      ∑ A ∈ (univ : Finset (M F (g - size S))).filter (fun A => IsCoprime A.val (P * T)),
        (moebius F A.val : ℝ) := by
  intro P
  obtain ⟨hb,hs⟩ := mem_layers.mp h
  have hp : ∀ p ∈ S, p.Monic := fun _ ha => (base_prime (hb ha)).1
  have hm : P.Monic := monic_prod_of_monic S _ hp
  have hd : P.natDegree = size S := natDegree_prod_of_monic S _ hp
  have hc : IsCoprime P T := IsCoprime.prod_left fun p ha =>
    (base_prime (hb ha)).2.coprime_iff_not_dvd.mpr (mem_filter.mp (hb ha)).2
  have he : P.natDegree + (g - size S) = g := by omega
  unfold coeffSum
  rw [sum_filter]
  have hh (A : F[X]) :
      (if IsCoprime A T then if P ∣ A then (moebius F A : ℝ) else 0 else 0) =
        if P ∣ A then if IsCoprime A T then (moebius F A : ℝ) else 0 else 0 := by
    split_ifs <;> rfl
  change (∑ A : M F g, if IsCoprime A.val T then if P ∣ A.val then
    (moebius F A.val : ℝ) else 0 else 0) = _
  simp_rw [hh]
  rw [← sum_filter (p := fun A : M F g => P ∣ A.val)]
  rw [sum_filter (p := fun A : M F (g - size S) => IsCoprime A.val (P * T))]
  rw [sum_multiples hm he (fun A => if IsCoprime A T then (moebius F A : ℝ) else 0)]
  simp_rw [restrict_mul hc,← mul_sum]

end DswBreach.DualRows
end
end

/- MobiusMean -/
section
/- Cancellation in the averaged root count with a fixed excluded modulus. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3Prop26Closure
open scoped Classical
noncomputable section
namespace DswBreach.DualRows

variable {F : Type*} [Field F]

theorem mu_bound (P : F[X]) : |(moebius F P : ℝ)| ≤ 1 := by
  rw [moebius,UniqueFactorizationMonoid.moebius]
  split <;> simp [abs_pow]

variable [Fintype F]

theorem coeff_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : F[X]}, T.Monic → ∀ (g : ℕ) (S : Finset F[X]), S ∈ layers (base T g) g →
      |coeffSum T g S| ≤ C * (Fintype.card F : ℝ) ^ (ε * ((g + T.natDegree : ℕ) : ℝ)) := by
  obtain ⟨C,hC,h⟩ := zero_frequency_moebius_sum_bound (F := F) hε
  refine ⟨C,hC,fun {T} ht g S hs => ?_⟩
  let P := ∏ p ∈ S, p
  obtain ⟨hb,hg⟩ := mem_layers.mp hs
  have hp : ∀ p ∈ S, p.Monic := fun _ ha => (base_prime (hb ha)).1
  have hm : P.Monic := monic_prod_of_monic S _ hp
  have hd : P.natDegree = size S := natDegree_prod_of_monic S _ hp
  have hh := h (hm.mul ht) (g - size S)
  rw [hm.natDegree_mul ht,hd,← Nat.add_assoc,Nat.sub_add_cancel hg] at hh
  rw [coeff_eval hs,abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (mu_bound P))
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simpa only [Complex.ofReal_sum,Complex.ofReal_intCast] using hh

theorem root_mean_square {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T c : F[X]}, T.Monic → c ∣ T → ∀ (g n : ℕ), 2 * g ≤ n →
      mean n (fun y => rootSum T c g y ^ 2) ≤
        (C * (Fintype.card F : ℝ) ^ (ε * ((g + T.natDegree : ℕ) : ℝ))) ^ 2 *
          (Fintype.card F : ℝ)^g * ((g : ℝ) + 1)^3 := by
  obtain ⟨C,hC,h⟩ := coeff_bound (F := F) hε
  refine ⟨C,hC,fun {T c} ht hc g n hn => ?_⟩
  simp_rw [root_expand]
  exact mean_square (fun _ hp => base_prime hp)
    (fun _ hp hd => (mem_filter.mp hp).2 (hd.trans hc)) hn (h ht g)

end DswBreach.DualRows
end
end

/- DensityBound -/
section
/- Bounds for a single coefficient of the divisor expansion. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F]
variable {P D C S U V T : F[X]}

theorem coeff_zero (h : ¬ D ∣ U*V-S*T) : coeffRow D C S U V T = 0 := by
  simp [coeffRow,mean,test_det (dvd_mul_right D C) S U V T h]

theorem testBound (hp : P.Monic) (D S U V T : F[X]) :
    |mean P.natDegree (testRow P D S U V T)| ≤
      (Fintype.card F:ℝ) ^ (common P S U).natDegree / (Fintype.card F:ℝ)^P.natDegree := by
  have ht (x : F[X]) : 0 ≤ testRow P D S U V T x := by
    unfold testRow
    split <;> norm_num
  have h := lin_bound hp S (-U)
  have hc : common P S (-U) = common P S U := by
    have hm := ((mem_divisors3 hp.ne_zero).mp (common_mem hp S U)).1
    have hm' := ((mem_divisors3 hp.ne_zero).mp (common_mem hp S (-U))).1
    have hd (E : F[X]) : E ∣ common P S (-U) ↔ E ∣ common P S U := by
      rw [dvd_common,dvd_common,dvd_neg]
    exact eq_of_monic_of_dvd_of_natDegree_le hm hm' ((hd _).mpr (dvd_refl _))
      (natDegree_le_of_dvd ((hd _).mp (dvd_refl _)) hm.ne_zero)
  rw [hc] at h
  rw [mean,abs_of_nonneg (div_nonneg (sum_nonneg (fun _ _ => ht _)) (by positivity))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ h
  rw [linCount,← sum_boole]
  refine sum_le_sum fun x _ => ?_
  rw [testRow,show -U - S*x.val = -(U+S*x.val) by abel,dvd_neg]
  by_cases hh : P ∣ U+S*x.val
  · simp only [hh,true_and,↓reduceIte]
    split <;> norm_num
  · simp [hh]

theorem coeff_bound_single (hd : D.Monic) (hc : C.Monic)
    {R : F[X]} (hr : R ≠ 0) (hs : ∀ A : F[X], A ∣ S → A ∣ U → A ∣ R) (V T : F[X]) :
    |coeffRow D C S U V T| ≤
      (Fintype.card F:ℝ)^R.natDegree / (Fintype.card F:ℝ)^C.natDegree := by
  have hq : (0:ℝ) < Fintype.card F := by positivity
  have h := testBound (hd.mul hc) D S U V T
  obtain ⟨_,ha,hb⟩ := dvd_common.mp (dvd_refl (common (D*C) S U))
  have hn := natDegree_le_of_dvd (hs _ ha hb) hr
  rw [coeffRow,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hq.le _)]
  have h1 : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (mu_bound C) (by positivity)) h
    (abs_nonneg _) (by positivity))
  rw [one_mul,hd.natDegree_mul hc,pow_add]
  have hc' := pow_le_pow_right₀ h1 hn
  field_simp
  exact hc'

end DswBreach.DualRows
end
end

/- MonicLaw -/
section
/- For the uniform measure on monics of a fixed degree, the probability
   that a fixed polynomial divides a product stabilizes exactly. -/

open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] {P G H : F[X]}

theorem divide_product (hp : P.Monic) (G : F[X]) :
    ∃ H : F[X], H.Monic ∧ ∀ x : F[X], P ∣ G*x ↔ H ∣ x := by
  let D := common P G 0
  have hd := common_mem hp G 0
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hp (mem_filter.mp hd).1
  obtain ⟨dm,_,ha,_⟩ := (mem_divisors3 hp.ne_zero).mp hd
  have ht := (primitive_quot hp hd).mpr rfl
  have hg := EuclideanDomain.mul_div_cancel' dm.ne_zero ha
  refine ⟨P/D,hm,fun x => ?_⟩
  have hc : D*(P/D) ∣ D*((G/D)*x) ↔ (P/D) ∣ (G/D)*x :=
    mul_dvd_mul_iff_left dm.ne_zero
  rw [← mul_assoc,hg,he] at hc
  rw [hc]
  exact ⟨fun h => primitive_inj ht h (by simp),fun h => dvd_mul_of_dvd_right h _⟩

variable [Fintype F]

def prob (P G : F[X]) (j : ℕ) : ℝ :=
  (∑ J : M F j, if P ∣ G*J.val then (1:ℝ) else 0) / (Fintype.card F:ℝ)^j

theorem prob_at (hh : H.Monic) (he : ∀ x : F[X], P ∣ G*x ↔ H ∣ x) (j : ℕ) :
    prob P G j = if H.natDegree ≤ j then 1/(Fintype.card F:ℝ)^H.natDegree else 0 := by
  rw [prob]
  simp_rw [he]
  rw [← sum_filter]
  by_cases h : H.natDegree ≤ j
  · have hn : H.natDegree + (j-H.natDegree) = j := by omega
    rw [ite_eq_left h,sum_multiples hh hn (fun _ => 1)]
    rw [sum_const,card_univ,card_M,nsmul_eq_mul,mul_one,Nat.cast_pow]
    have hq : (0:ℝ) < Fintype.card F := by positivity
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← pow_add,Nat.sub_add_cancel h,one_mul]
  · have h0 : (univ : Finset (M F j)).filter (fun J => H ∣ J.val) = ∅ := by
      refine filter_eq_empty_iff.mpr fun J _ hd => h ?_
      exact J.property.2 ▸ natDegree_le_of_dvd hd J.property.1.ne_zero
    rw [h0,sum_empty,zero_div,ite_eq_right h]

theorem prob_change (hp : P.Monic) (G : F[X]) {i j : ℕ} (h : i ≤ j) :
    |prob P G i - prob P G j| ≤ 1 / (Fintype.card F:ℝ)^i := by
  obtain ⟨H,hh,he⟩ := divide_product hp G
  rw [prob_at hh he,prob_at hh he]
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  by_cases h1 : H.natDegree ≤ i
  · rw [ite_eq_left h1,ite_eq_left (h1.trans h),sub_self,abs_zero]
    positivity
  rw [ite_eq_right h1,zero_sub,abs_neg]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hq (le_of_not_ge h1))
  · rw [abs_zero]
    positivity

def slice (F : Type*) [Field F] [Fintype F] (j : ℕ) : Finset F[X] :=
  (univ : Finset (M F j)).image Subtype.val

theorem mem_slice {j : ℕ} :
    P ∈ slice F j ↔ P.Monic ∧ P.natDegree = j := by
  constructor
  · intro h
    obtain ⟨J,_,rfl⟩ := mem_image.mp h
    exact J.property
  · exact fun h => mem_image.mpr ⟨⟨P,h⟩,mem_univ _,rfl⟩

def through (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  (range (n+1)).biUnion (slice F)

theorem mem_through {n : ℕ} :
    P ∈ through F n ↔ P.Monic ∧ P.natDegree ≤ n := by
  simp [through,mem_biUnion,mem_slice,and_comm]

theorem through_mass (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (∑ P ∈ through F n, 1 / (Fintype.card F:ℝ)^P.natDegree) = (n:ℝ)+1 := by
  have h : (↑(range (n+1)) : Set ℕ).PairwiseDisjoint (slice F) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj =>
      hij ((mem_slice.mp hi).2.symm.trans (mem_slice.mp hj).2)
  have hq : (0:ℝ) < Fintype.card F := by positivity
  rw [through,sum_biUnion h]
  have hc (j : ℕ) : (slice F j).card = Fintype.card F ^ j := by
    rw [slice,card_image_of_injective _ Subtype.val_injective,card_univ,card_M]
  have hh (j : ℕ) : (∑ P ∈ slice F j, 1 / (Fintype.card F:ℝ)^P.natDegree) = 1 := by
    rw [sum_congr rfl (g := fun _ => 1 / (Fintype.card F:ℝ)^j)
      (fun P hp => by rw [(mem_slice.mp hp).2]),sum_const,hc,nsmul_eq_mul,Nat.cast_pow]
    field_simp
  simp_rw [hh]
  simp

end DswBreach.DualRows
end
end

/- DensityMean -/
section
/- Changing the degree of the complementary divisor changes the
   normalized main term by an exponentially decreasing quantity. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F]
variable {P G S U V T : F[X]} {i j n : ℕ}

theorem density_finite (hp : P.Monic) (hd : U*V-S*T ≠ 0) (hn : P.natDegree ≤ n) :
    density P S U V T =
      ∑ D ∈ monicDivisors (U*V-S*T), ∑ C ∈ through F n,
        if D*C ∣ P then coeffRow D C S U V T else 0 := by
  rw [density_formula hp]
  let B := monicDivisors (U*V-S*T)
  have he : ((monicDivisors P).filter fun D => D ∣ U*V-S*T) =
      B.filter (fun D => D ∣ P) := by
    ext D
    rw [mem_filter,mem_filter,mem_monicDivisors_iff hp.ne_zero,mem_monicDivisors_iff hd]
    tauto
  rw [← sum_subset (filter_subset (fun D => D ∣ U*V-S*T) (monicDivisors P))
    (fun D h h' => sum_eq_zero fun _ _ => coeff_zero (fun u => h' (mem_filter.mpr ⟨h,u⟩))),
    he,sum_filter]
  refine sum_congr rfl fun D hd' => ?_
  rw [← sum_filter]
  by_cases h : D ∣ P
  · have hm := ((mem_monicDivisors_iff hd).mp hd').1
    obtain ⟨hq,heq,_⟩ := div_monic_of_mem_monicDivisors hp
      ((mem_monicDivisors_iff hp.ne_zero).mpr ⟨hm,h⟩)
    have hright : P/D ∣ P := ⟨D,by rw [mul_comm,heq]⟩
    rw [ite_eq_left h]
    refine sum_congr ?_ fun _ _ => rfl
    ext C
    have hi : D*C ∣ P ↔ C ∣ P/D := by
      have hh : D*C ∣ D*(P/D) ↔ C ∣ P/D := mul_dvd_mul_iff_left hm.ne_zero
      rwa [heq] at hh
    rw [mem_monicDivisors_iff hq.ne_zero,mem_filter,mem_through,hi]
    exact ⟨fun u => ⟨⟨u.1,(natDegree_le_of_dvd (u.2.trans hright) hp.ne_zero).trans hn⟩,u.2⟩,
      fun u => ⟨u.1.1,u.2⟩⟩
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun C hC => False.elim (h ((dvd_mul_right _ _).trans
      (mem_filter.mp hC).2))).symm

def densityMean (G S U V T : F[X]) (j : ℕ) : ℝ :=
  (∑ J : M F j, density (G*J.val) S U V T) / (Fintype.card F:ℝ)^j

theorem densityMean_formula (hg : G.Monic) (hd : U*V-S*T ≠ 0) (hn : G.natDegree + j ≤ n) :
    densityMean G S U V T j =
      ∑ D ∈ monicDivisors (U*V-S*T), ∑ C ∈ through F n,
        prob (D*C) G j * coeffRow D C S U V T := by
  have he (J : M F j) := density_finite (hg.mul J.property.1) hd
    (by rwa [hg.natDegree_mul J.property.1,J.property.2] : (G*J.val).natDegree ≤ n)
  rw [densityMean]
  simp_rw [he]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun C _ => ?_
  simp only [prob,div_mul_eq_mul_div,sum_mul,ite_mul,one_mul,zero_mul]

theorem densityMean_change (hg : G.Monic) (hd : U*V-S*T ≠ 0) (hij : i ≤ j)
    {R : F[X]} (hr : R ≠ 0) (hs : ∀ A : F[X], A ∣ S → A ∣ U → A ∣ R) :
    |densityMean G S U V T i - densityMean G S U V T j| ≤
      ((monicDivisors (U*V-S*T)).card:ℝ) *
        ((1 / (Fintype.card F:ℝ)^i * (Fintype.card F:ℝ)^R.natDegree) *
          (((G.natDegree+j:ℕ):ℝ)+1)) := by
  let n := G.natDegree + j
  have hn : G.natDegree+i ≤ n := Nat.add_le_add_left hij _
  rw [densityMean_formula hg hd hn,densityMean_formula hg hd (le_refl n),← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun D hD => ?_
  have dm := ((mem_monicDivisors_iff hd).mp hD).1
  rw [← sum_sub_distrib,← through_mass F n,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun C hC => ?_
  have cm := (mem_through.mp hC).1
  rw [← sub_mul,abs_mul]
  apply le_trans (mul_le_mul (prob_change (dm.mul cm) G hij)
    (coeff_bound_single dm cm hr hs V T) (abs_nonneg _) (by positivity))
  exact le_of_eq (by ring)

end DswBreach.DualRows
end
end

/- FormBox -/
section
/- Joint completion of the two short variables and identification
   of the zero frequency with the normalized determinant density. -/

open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows.Form
variable {F : Type*} [Field F] {P : F[X]} (L : Form F[X])

def hit (P a b x y : F[X]) : ℂ := if P ∣ L.value a b x y then 1 else 0

theorem hit_period {x x' y y' : F[X]} (hx : P ∣ x-x') (hy : P ∣ y-y') (a b : F[X]) :
    L.hit P a b x y = L.hit P a b x' y' := by
  have hd : P ∣ L.value a b x y - L.value a b x' y' := by
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := hy
    refine ⟨r*(L.S*y+L.v*b)+s*(L.S*x'+L.u*a),?_⟩
    unfold value
    linear_combination (L.S*y+L.v*b)*hr+(L.S*x'+L.u*a)*hs
  have he : P ∣ L.value a b x y ↔ P ∣ L.value a b x' y' :=
    ⟨fun h => by simpa using dvd_sub h hd,fun h => by simpa using dvd_add hd h⟩
  rw [hit,hit,he]

variable [Fintype F] {ψ : AddChar F ℂ} {d e h k : ℕ}

def intervalSum (P a b A B : F[X]) (d e : ℕ) : ℂ :=
  ∑ x : V F d, ∑ y : V F e, L.hit P a b (A+x.val) (B+y.val)

def phase (ψ : AddChar F ℂ) (P A B l m : F[X]) : ℂ :=
  residueChar F ψ P (-(A*l+B*m))

theorem complete (hp : P.Monic) (hψ : ψ ≠ 1) (h1 : d+h = P.natDegree)
    (h2 : e+k = P.natDegree) (a b A B : F[X]) :
    (Fintype.card F:ℂ)^k * ((Fintype.card F:ℂ)^h * L.intervalSum P a b A B d e) =
      ∑ l : V F h, ∑ m : V F k, phase ψ P A B l.val m.val * L.deltaSum ψ P a b l.val m.val := by
  have he (x x' : F[X]) (hx : P ∣ x-x') :
      (∑ y : V F e, L.hit P a b x (B+y.val)) = ∑ y : V F e, L.hit P a b x' (B+y.val) :=
    sum_congr rfl fun y _ => L.hit_period hx (by simp) a b
  rw [intervalSum,complete_box hp hψ h1 A
    (fun x => ∑ y : V F e, L.hit P a b x (B+y.val)) he,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  have hz (x : V F P.natDegree) := complete_box hp hψ h2 B (L.hit P a b x.val)
    (fun _ _ hy => L.hit_period (by simp) hy a b)
  simp_rw [mul_left_comm ((Fintype.card F:ℂ)^k) (residueChar F ψ P _),hz,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [deltaSum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hit,phase]
  split
  · rw [mul_one,← residueChar_add,← residueChar_add]
    congr 1
    ring
  · simp

theorem delta_zero (ψ : AddChar F ℂ) (P a b : F[X]) :
    L.deltaSum ψ P a b 0 0 =
      (Fintype.card F:ℂ)^P.natDegree * density P L.S (L.u*a) (L.v*b) (L.t*a*b) := by
  have hq : (Fintype.card F:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [deltaSum,density,mean,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    mul_div_cancel₀ _ (pow_ne_zero _ hq),Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [linCount,Complex.ofReal_natCast,← sum_boole]
  refine sum_congr rfl fun y _ => ?_
  rw [show -(L.t*a*b+L.v*b*x.val)-(L.u*a+L.S*x.val)*y.val = -L.value a b x.val y.val
    by unfold value;ring,dvd_neg,zero_mul,zero_mul,add_zero,residueChar_zero]

end DswBreach.DualRows.Form
end
end

/- AffinePhase -/
section
/- For a simultaneous affine congruence, any nonvanishing Fourier
   coefficient has support inside one coset of the frequency kernel. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F] {P K D S U V' T l : F[X]} {ψ : AddChar F ℂ}

def affSum (ψ : AddChar F ℂ) (P K D S U V' T l : F[X]) : ℂ :=
  ∑ x : V F P.natDegree, (testRow K D S U V' T x.val:ℂ)*residueChar F ψ P (l*x.val)

theorem aff_shift (d : V F P.natDegree) (hd : K ∣ S*d.val) (hd' : D ∣ V'*d.val) :
    affSum ψ P K D S U V' T l =
      affSum ψ P K D S U V' T l * residueChar F ψ P (l*d.val) := by
  have he (x : V F P.natDegree) : testRow K D S U V' T (x+d).val = testRow K D S U V' T x.val := by
    change testRow K D S U V' T (x.val+d.val) = _
    rw [testRow,testRow,mul_add,mul_add,← add_assoc,← add_assoc,
      dvd_add_left hd,dvd_add_left hd']
  unfold affSum
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight d)]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change (testRow K D S U V' T (x+d).val : ℂ) * residueChar F ψ P (l*(x.val+d.val)) = _
  rw [he,mul_add,residueChar_add,mul_assoc]

theorem aff_annihilator (hp : P.Monic) (hk : K ∣ P) (hd : D ∣ P) (hψ : ψ ≠ 1)
    (hn : affSum ψ P K D S U V' T l ≠ 0)
    {x y : F[X]} (hx : K ∣ U+S*x ∧ D ∣ T+V'*x) (hy : K ∣ U+S*y ∧ D ∣ T+V'*y) :
    P ∣ l*x-l*y := by
  have h1 := dvd_sub hx.1 hy.1
  have h2 := dvd_sub hx.2 hy.2
  rw [add_sub_add_left_eq_sub,← mul_sub] at h1 h2
  have ha (u : V F P.natDegree) : residueChar F ψ P (u.val*(l*x-l*y)) = 1 := by
    let d := reduce hp (u.val*(x-y))
    have h₀ : P ∣ d.val-u.val*(x-y) := reduce_spec hp _
    have he {A B : F[X]} (h : A ∣ P) (h' : A ∣ B*(x-y)) : A ∣ B*d.val := by
      convert dvd_add (dvd_mul_of_dvd_right (h.trans h₀) B) (dvd_mul_of_dvd_right h' u.val) using 1
      ring
    have h3 : residueChar F ψ P (l*d.val) = 1 :=
      mul_left_cancel₀ hn ((aff_shift d (he hk h1) (he hd h2)).symm.trans (mul_one _).symm)
    rw [← h3]
    apply residueChar_eq_of_dvd_sub ψ hp
    convert dvd_mul_of_dvd_right h₀ (-l) using 1
    ring
  have h := sum_V_residueChar_eq_ite ψ hψ (show P ∈ M F P.natDegree from ⟨hp,rfl⟩) (l*x-l*y)
  by_contra hb
  have hq : (Fintype.card F:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [ha,hb,card_V,hq] at h

theorem aff_norm (hp : P.Monic) (hk : K ∣ P) (hd : D ∣ P) (hψ : ψ ≠ 1)
    (S U V' T l : F[X]) :
    ‖affSum ψ P K D S U V' T l‖ ≤ (Fintype.card F:ℝ)^(common P l 0).natDegree := by
  by_cases hn : affSum ψ P K D S U V' T l = 0
  · rw [hn,norm_zero]
    positivity
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hh : K ∣ U+S*y.val ∧ D ∣ T+V'*y.val := by
    by_contra h
    simp [testRow,h] at hy
  have h := lin_common hp l (l*y.val)
  rw [ite_eq_left (dvd_mul_of_dvd_left (dvd_common.mp (dvd_refl _)).2.1 _)] at h
  rw [← h,linCount,← sum_boole,affSum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun z _ => ?_
  by_cases hz : K ∣ U+S*z.val ∧ D ∣ T+V'*z.val
  · have h' := aff_annihilator hp hk hd hψ hn hh hz
    simp [testRow,hz,h',residueChar]
  · simp [testRow,hz]
    split <;> norm_num

end DswBreach.DualRows
end
end

/- OneZero -/
section
/- A Ramanujan-type estimate for the axes after completion. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine
open scoped Classical
noncomputable section
namespace DswBreach.DualRows.Form
variable {F : Type*} [Field F] [Fintype F] {P : F[X]} (L : Form F[X])
    {ψ : AddChar F ℂ}

theorem axis_formula (hp : P.Monic) (ψ : AddChar F ℂ) (a b l : F[X]) :
    L.deltaSum ψ P a b l 0 =
      ∑ D ∈ monicDivisors P, ∑ C ∈ monicDivisors (P/D),
        ((moebius F C : ℝ) * (Fintype.card F:ℝ)^D.natDegree:ℝ) *
          affSum ψ P (D*C) D L.S (L.u*a) (L.v*b) (L.t*a*b) l := by
  have he (x : F[X]) : linCount P (L.u*a+L.S*x) (-(L.t*a*b+L.v*b*x)) =
      ∑ D ∈ monicDivisors P, ∑ C ∈ monicDivisors (P/D),
        (moebius F C:ℝ) * (Fintype.card F:ℝ)^D.natDegree *
          testRow (D*C) D L.S (L.u*a) (L.v*b) (L.t*a*b) x := by
    rw [lin_divisors hp]
    simp only [testRow,mul_ite,mul_one,mul_zero,dvd_neg]
  have h (x : F[X]) :
      (∑ y : V F P.natDegree, if P ∣ L.value a b x y.val then
          residueChar F ψ P (l*x+0*y.val) else 0) =
        (linCount P (L.u*a+L.S*x) (-(L.t*a*b+L.v*b*x)):ℂ)*residueChar F ψ P (l*x) := by
    rw [linCount,Complex.ofReal_natCast,← sum_boole,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [show -(L.t*a*b+L.v*b*x)-(L.u*a+L.S*x)*y.val = -L.value a b x y.val
      by unfold value;ring,dvd_neg,zero_mul,add_zero,ite_mul,one_mul,zero_mul]
  rw [deltaSum]
  simp_rw [h,he,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  rw [affSum,mul_sum]
  exact sum_congr rfl fun x _ => by rw [Complex.ofReal_mul,mul_assoc]

theorem axis_norm (hp : P.Monic) (hψ : ψ ≠ 1) (a b l : F[X]) :
    ‖L.deltaSum ψ P a b l 0‖ ≤ ((monicDivisors P).card:ℝ)^2 *
      (Fintype.card F:ℝ)^(common P (a*b) 0).natDegree *
      (Fintype.card F:ℝ)^(common P l 0).natDegree := by
  let A := (Fintype.card F:ℝ)^(common P (a*b) 0).natDegree
  let B := (Fintype.card F:ℝ)^(common P l 0).natDegree
  rw [L.axis_formula hp]
  apply (norm_sum_le _ _).trans
  have hA : 0 ≤ A := by unfold A;positivity
  have hB : 0 ≤ B := by unfold B;positivity
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  conv_rhs => rw [pow_two,mul_assoc,mul_assoc]
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun D hd => ?_
  obtain ⟨hm,h₁⟩ := (mem_monicDivisors_iff hp.ne_zero).mp hd
  obtain ⟨hc,he,_⟩ := div_monic_of_mem_monicDivisors hp hd
  have hsub : monicDivisors (P/D) ⊆ monicDivisors P := by
    intro M hM
    rw [mem_monicDivisors_iff hc.ne_zero] at hM
    exact (mem_monicDivisors_iff hp.ne_zero).mpr
      ⟨hM.1,hM.2.trans ⟨D,by rw [mul_comm,he]⟩⟩
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (mul_nonneg hA hB))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun C hC => ?_
  have hdC := ((mem_monicDivisors_iff hc.ne_zero).mp hC).2
  have hk : D*C ∣ P := he ▸ mul_dvd_mul_left _ hdC
  by_cases h : D ∣ a*b
  · have hd' : D ∣ common P (a*b) 0 := dvd_common.mpr ⟨h₁,h,dvd_zero _⟩
    have hm' := ((mem_divisors3 hp.ne_zero).mp (common_mem hp (a*b) 0)).1
    have hD := pow_le_pow_right₀ hq (natDegree_le_of_dvd hd' hm'.ne_zero)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :
      (0:ℝ) ≤ (Fintype.card F:ℝ)^D.natDegree)]
    apply mul_le_mul _ (aff_norm hp hk h₁ hψ _ _ _ _ _) (norm_nonneg _) hA
    exact (mul_le_of_le_one_left (by positivity) (mu_bound C)).trans hD
  · have hh : ¬ D ∣ L.u*a*(L.v*b)-L.S*(L.t*a*b) := by
      rw [show L.u*a*(L.v*b)-L.S*(L.t*a*b) = a*b by linear_combination a*b*L.det]
      exact h
    simp only [affSum,test_det (dvd_mul_right D C) _ _ _ _ hh,Complex.ofReal_zero,
      zero_mul,sum_const_zero,mul_zero,norm_zero]
    exact mul_nonneg hA hB

end DswBreach.DualRows.Form
end
end

/- Selector -/
section
/- Allow all parameters by repeating complete residue classes in the
   dual sum. Their characters impose the two divisibility tests. -/
open Polynomial Finset BreachPort.OddTwin
open BreachPort.OddTwin.Char3ReflectionEngine BreachPort.FruitG1.Selberg
open scoped Classical
noncomputable section
namespace DswBreach.DualRows
variable {F : Type*} [Field F] [Fintype F] {P D E : F[X]} {ψ : AddChar F ℂ}

theorem selector (hd : D.Monic) (hp : P.Monic) (hψ : ψ ≠ 1)
    (a : F[X]) (f : F[X] → ℂ) (h : ∀ x y, P ∣ x-y → f x = f y) :
    (∑ x : V F (D*P).natDegree, f x.val * residueChar F ψ (D*P) (a*x.val)) =
      if D ∣ a then (Fintype.card F:ℂ)^D.natDegree *
        ∑ y : V F P.natDegree, f y.val * residueChar F ψ P (a/D*y.val)
      else 0 := by
  let g := fun x : V F (D*P).natDegree => reduce hp x.val
  have hg (x : V F (D*P).natDegree) (y : V F P.natDegree) :
      g x = y ↔ P ∣ x.val-y.val := by
    have h1 : P ∣ (g x).val-x.val := reduce_spec hp x.val
    exact ⟨fun he => by rw [he] at h1;exact dvd_sub_comm.mp h1,
      fun he => small_eq (by simpa using dvd_add h1 he)⟩
  have he (y : V F P.natDegree) :
      (∑ x ∈ univ.filter (fun x => g x = y), f x.val * residueChar F ψ (D*P) (a*x.val)) =
      f y.val * (if D ∣ a then (Fintype.card F:ℂ)^D.natDegree *
        residueChar F ψ (D*P) (a*y.val) else 0) := by
    have h' := sum_character_lifts hd hp hψ y.val a 0
    simp only [add_zero] at h'
    rw [← h',← sum_filter,mul_sum]
    simp_rw [hg]
    refine sum_congr rfl fun x hx => ?_
    rw [h _ _ (mem_filter.mp hx).2]
  rw [← sum_fiberwise_of_maps_to (g := g) (t := univ) (fun _ _ => mem_univ _)]
  simp_rw [he]
  by_cases ha : D ∣ a
  · simp only [ha,↓reduceIte,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_left_comm,← char_scale ψ hd hp (a/D*y.val),
      ← mul_assoc D,EuclideanDomain.mul_div_cancel' hd.ne_zero ha]
  · simp [ha]

namespace Form
variable (L : Form F[X])

def liftedSum (ψ : AddChar F ℂ) (P D E l m a b : F[X]) :=
  ∑ x : V F (D*P).natDegree, ∑ y : V F (E*P).natDegree,
    L.hit P l m x.val y.val *
      (residueChar F ψ (D*P) (a*x.val)*residueChar F ψ (E*P) (b*y.val))

theorem lifted_sum (hd : D.Monic) (he : E.Monic) (hp : P.Monic) (hψ : ψ ≠ 1)
    (l m a b : F[X]) :
    L.liftedSum ψ P D E l m a b =
      if D ∣ a ∧ E ∣ b then (Fintype.card F:ℂ)^(D.natDegree+E.natDegree) *
        L.deltaSum ψ P l m (a/D) (b/E)
      else 0 := by
  have h₁ (x : F[X]) := selector he hp hψ b (L.hit P l m x)
    (fun _ _ h => L.hit_period (by simp) h l m)
  have h₂ (y : F[X]) := selector hd hp hψ a (fun x => L.hit P l m x y)
    (fun _ _ h => L.hit_period h (by simp) l m)
  unfold liftedSum
  simp_rw [mul_left_comm (L.hit P l m _ _),← mul_sum,h₁]
  by_cases hb : E ∣ b
  · simp only [hb,↓reduceIte,and_true,mul_sum]
    rw [sum_comm]
    have h₃ (y : V F P.natDegree) :
        (∑ x : V F (D*P).natDegree, residueChar F ψ (D*P) (a*x.val) *
            ((Fintype.card F:ℂ)^E.natDegree * (L.hit P l m x.val y.val *
              residueChar F ψ P (b/E*y.val)))) =
        ((Fintype.card F:ℂ)^E.natDegree * residueChar F ψ P (b/E*y.val)) *
        (if D ∣ a then (Fintype.card F:ℂ)^D.natDegree *
          ∑ x : V F P.natDegree, L.hit P l m x.val y.val * residueChar F ψ P (a/D*x.val)
          else 0) := by
      rw [← h₂,mul_sum]
      exact sum_congr rfl fun x _ => by ring
    simp_rw [h₃]
    by_cases ha : D ∣ a
    · simp only [ha,↓reduceIte,pow_add,deltaSum,mul_sum]
      rw [sum_comm (s := (univ : Finset (V F P.natDegree))) (t := univ)]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [hit,residueChar_add]
      split <;> ring
    · simp [ha]
  · simp [hb]

end Form
end DswBreach.DualRows
end
end

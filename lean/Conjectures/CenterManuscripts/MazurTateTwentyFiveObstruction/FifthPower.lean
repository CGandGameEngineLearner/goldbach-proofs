import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.Multiples

namespace M25

/- Products of linear functions on the three points of a chord. -/
def normLine {R : Type*} [CommRing R] (c m d a b : R) : R :=
  b^3+a*b^2*(m^2+(1-c)*m+c)+a^2*b*(c*m-(2*m+1-c)*d)+a^3*d*(d-c)

theorem norm_eq {R : Type*} [CommRing R] {c x u w m d : R}
    (h : Meet c x u w m d) (a b : R) :
    (a*x+b)*(a*u+b)*(a*w+b) = normLine c m d a b := by
  unfold normLine
  linear_combination a*b^2*h.sum + a^2*b*h.pair + a^3*h.prod

section
variable {R : Type*} [Field R] {c x y u v w z m d : R}

def F (c x y : R) : R := y^2*(y-c*x)/(x-c)^2

theorem F_opp (h : On c x y) (hx : x ≠ c) :
    F c x y * F c x (rev c x y) = -x^5 := by
  calc
    _ = (y*rev c x y)^2 * ((y-c*x)*(rev c x y-c*x)) / (x-c)^4 := by
      unfold F
      rw [div_mul_div_comm]
      ring
    _ = _ := by
      rw [vertical h, vertical_shift h]
      field_simp [sub_ne_zero.mpr hx]

theorem F_chord (h : Meet c x u w m d) (hy : y = m*x+d) (hv : v = m*u+d)
    (hz : z = m*w+d) (hx : x ≠ c) (hu : u ≠ c) (hw : w ≠ c) :
    F c x y * F c u v * F c w z = d^5 := by
  have h1 : y*v*z = d^2*(d+c*m) := by
    rw [hy,hv,hz,norm_eq h]
    unfold normLine
    ring
  have h2 : (y-c*x)*(v-c*u)*(z-c*w) = d*(d+c*(m-c))^2 := by
    rw [hy,hv,hz]
    convert norm_eq h (m-c) d using 1 <;> (try unfold normLine) <;> ring
  have h3 : (x-c)*(u-c)*(w-c) = (d+c*m)*(d+c*(m-c)) := by
    convert norm_eq h 1 (-c) using 1 <;> (try unfold normLine) <;> ring
  unfold F
  rw [div_mul_div_comm,div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hx))
      (pow_ne_zero _ (sub_ne_zero.mpr hu))) (pow_ne_zero _ (sub_ne_zero.mpr hw)))]
  calc
    _ = (y*v*z)^2 * ((y-c*x)*(v-c*u)*(z-c*w)) := by ring
    _ = d^5 * ((x-c)*(u-c)*(w-c))^2 := by rw [h1,h2,h3]; ring
    _ = _ := by ring

private theorem F_double (h : Meet c x x u m d) (hy : y = m*x+d)
    (hv : rev c u v = m*u+d) (h2 : On c u v) (hx : x ≠ c) (hu : u ≠ c) :
    d^5 * F c u v = -u^5 * F c x y ^ 2 := by
  rw [← F_chord h hy hy hv hx hx hu, ← F_opp h2 hu]
  ring

end

def RootEq {R : Type*} [CommRing R] (c x y u v r m n k : R) : Prop :=
  k*(u^2*r*(y^2*(y-c*x))) = -c*(y-m*x)^2*(v-n*u)*(x-c)^2

private theorem fifth_identity {c d e u r A B C : ℚ}
    (h1 : d^5*B = -u^5*A^2) (h2 : e^5*C = -r^5*B^2)
    (h3 : A*C = c^4) : (-c*d^2*e)^5 = c*(u^2*r*A)^5 := by
  calc
    _ = -c*(d^10*e^5*c^4) := by ring
    _ = -c*(A*d^10*(e^5*C)) := by rw [← h3]; ring
    _ = c*r^5*A*(d^5*B)^2 := by rw [h2]; ring
    _ = _ := by rw [h1]; ring

theorem root_exists (t : Trace) :
    ∃ k : ℚ, k ≠ 0 ∧ t.c = k^5 ∧ RootEq t.c t.x t.y t.u t.v t.r t.m t.n k := by
  have h1 := F_double (y := t.y) t.good.add1 (by ring) t.good.neg2 t.good.on2 t.hxc t.huc
  have h2 := F_double (y := t.v) t.good.add2 (by ring) t.good.neg4 t.good.on4 t.huc t.hrc
  have h3 := F_chord t.good.add4 t.good.line1 t.good.line4
    (show t.c = t.l*0+t.c from by ring) t.hxc t.hrc (Ne.symm t.hc)
  have hf : F t.c 0 t.c = t.c := by
    unfold F
    field_simp [t.hc]
    ring
  rw [hf] at h3
  have h4 : F t.c t.x t.y * F t.c t.r t.s = t.c^4 := by
    apply mul_right_cancel₀ t.hc
    linear_combination h3
  have hn : F t.c t.x t.y ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h4
    exact (pow_ne_zero 4 t.hc) h4.symm
  have hu := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 t.hu) t.hr) hn
  let k := -t.c*(t.y-t.m*t.x)^2*(t.v-t.n*t.u) / (t.u^2*t.r*F t.c t.x t.y)
  have hk : t.c = k^5 := by
    unfold k
    rw [div_pow, eq_div_iff (pow_ne_zero _ hu)]
    exact (fifth_identity h1 h2 h4).symm
  have hk0 : k ≠ 0 := fun h => t.hc (by rw [hk,h]; norm_num)
  refine ⟨k,hk0,hk,?_⟩
  have he := div_mul_cancel₀ (-t.c*(t.y-t.m*t.x)^2*(t.v-t.n*t.u)) hu
  change k*(t.u^2*t.r*F t.c t.x t.y) = _ at he
  rw [F, ← mul_div_assoc, ← mul_div_assoc,
      div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr t.hxc))] at he
  exact he

end M25

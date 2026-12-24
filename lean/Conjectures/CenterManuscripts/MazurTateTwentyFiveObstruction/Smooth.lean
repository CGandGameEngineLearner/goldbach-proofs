import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.FifthPower

namespace M25

section
variable {R : Type*} [Field R] {c t x y u v w z m d : R}

/- On the singular fiber, this linear quotient is a fifth root of F. -/
def G (t x y : R) : R := (y-(2*t+1)*x)/(x+(3*t+2))

private theorem prod_G (ht : t^2-t-1 = 0) (hc : c = 5*t+3)
    (h : Meet c x u w m d) (hy : y = m*x+d) (hv : v = m*u+d) (hz : z = m*w+d)
    (hx : x+(3*t+2) ≠ 0) (hu : u+(3*t+2) ≠ 0) (hw : w+(3*t+2) ≠ 0) :
    G t x y * G t u v * G t w z = d := by
  have he : normLine c m d (m-(2*t+1)) d = d * normLine c m d 1 (3*t+2) := by
    rw [hc]
    unfold normLine
    linear_combination d*(-6*d*m+12*d*t+3*d+m^2+5*m*t+4*m+40*t^2+52*t+17)*ht
  rw [← norm_eq h, ← norm_eq h] at he
  rw [G,G,G,div_mul_div_comm,div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero hx hu) hw),hy,hv,hz]
  linear_combination he

private theorem opp_G (ht : t^2-t-1 = 0) (hc : c = 5*t+3)
    (h : On c x y) (hx : x+(3*t+2) ≠ 0) :
    G t x y * G t x (rev c x y) = -x := by
  subst c
  rw [G,G,div_mul_div_comm,div_eq_iff (mul_ne_zero hx hx)]
  unfold On at h
  unfold rev
  linear_combination -h - x*(6*x+1)*ht

private theorem fifth_G (ht : t^2-t-1 = 0) (hc : c = 5*t+3)
    (h : On c x y) (hx : x+(3*t+2) ≠ 0) (hx' : x ≠ c) :
    F c x y = (G t x y)^5 := by
  subst c
  let q := G t x y
  have hy : y = q*(x+(3*t+2))+(2*t+1)*x := by
    have he : q*(x+(3*t+2)) = y-(2*t+1)*x := div_mul_cancel₀ _ hx
    linear_combination -he
  have he : x = q*(q-t) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    unfold On at h
    rw [hy] at h
    linear_combination -h + (9*q*t+3*q*x+6*q-6*x^2-x)*ht
  have h1 : y = q^2*(q+t+1) := by rw [hy, he]; linear_combination -2*q*ht
  have h2 : y-(5*t+3)*x = q*(q-(2*t+1))^2 := by
    rw [hy, he]
    linear_combination -q*ht
  have h3 : x-(5*t+3) = (q+t+1)*(q-(2*t+1)) := by rw [he]; linear_combination 2*ht
  change F _ x y = q^5
  rw [F, div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr hx')), h2, h1, h3]
  ring

private theorem smooth_double (ht : t^2-t-1 = 0) (hc : c = 5*t+3)
    (hx : x+(3*t+2) ≠ 0) (hd : u*discr c x = cross c x x) :
    u+(3*t+2) ≠ 0 := by
  subst c
  intro h
  apply pow_ne_zero 4 hx
  unfold discr cross at hd
  have h1 : (u+(3*t+2))*discr (5*t+3) x = 0 := by rw [h, zero_mul]
  unfold discr at h1
  linear_combination -hd + h1 -
    (-81*t^2+75*t*x^2+42*t*x-97*t+46*x^2+26*x-29)*ht

private theorem smooth_values (hc : c ≠ 0) (hx : x ≠ 0) (hx' : x ≠ c)
    (h : Meet c x w 0 m c) (hd : w*discr c u = cross c u u) :
    w ≠ 0 ∧ u ≠ 0 := by
  obtain ⟨hs,hp,_⟩ := h
  have h0 : w ≠ 0 := by
    intro hw
    rw [hw] at hp hs
    have hm : m = c-1 := by
      apply mul_left_cancel₀ hc
      linear_combination hp
    apply hx'
    rw [hm] at hs
    linear_combination hs
  have h1 : w ≠ c := by
    intro hw
    rw [hw] at hp hs
    have hm : x = c-1-m := by
      apply mul_left_cancel₀ hc
      linear_combination hp
    have hh : x*(x-c) = 0 := by
      rw [hm] at hs ⊢
      linear_combination -hs
    exact hx' (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx))
  refine ⟨h0,?_⟩
  rintro rfl
  apply h1
  apply mul_right_cancel₀ (pow_ne_zero 2 hc)
  unfold discr cross at hd
  linear_combination hd

private theorem solve_root {u r k A B C e : R}
    (hc : c ≠ 0) (hu : u ≠ 0) (hr : r ≠ 0)
    (h1 : d*B = -u*A^2) (h2 : e*C = -r*B^2) (h3 : A*C*t = c)
    (hk : k*(u^2*r*A^5) = -c*d^2*e) : k = t := by
  have ha : A ≠ 0 := by
    intro h
    apply hc
    rw [← h3, h, zero_mul, zero_mul]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hr) (pow_ne_zero 5 ha))
  calc
    _ = -c*d^2*e := hk
    _ = -A*t*d^2*(e*C) := by rw [← h3]; ring
    _ = A*t*r*(d*B)^2 := by rw [h2]; ring
    _ = _ := by rw [h1]; ring

theorem smooth_specialization {r s n l k : R} (ht : t^2-t-1 = 0) (hc : c = 5*t+3)
    (hc' : c ≠ 0) (hx : x ≠ 0) (hx' : x ≠ c) (hn : x+(3*t+2) ≠ 0)
    (h : Diagram c x y u v r s m n l) (hk : RootEq c x y u v r m n k) :
    k = t := by
  have hu := smooth_double ht hc hn h.dup1
  have hr := smooth_double ht hc hu h.dup2
  have h0 : (0:R)+(3*t+2) ≠ 0 := by
    intro h0
    apply hc'
    rw [hc]
    linear_combination t*h0 - 3*ht
  have hG : G t 0 c = t := by
    rw [G, div_eq_iff h0, hc]
    linear_combination -3*ht
  have h1 := prod_G ht hc h.add1 (y := y) (v := y) (by ring) (by ring) h.neg2 hn hn hu
  have h2 := prod_G ht hc h.add2 (y := v) (v := v) (by ring) (by ring) h.neg4 hu hu hr
  have h3 := prod_G ht hc h.add4 h.line1 h.line4 (show c = l*0+c by ring) hn hr h0
  rw [hG] at h3
  have h1' : (y-m*x)*G t u v = -u*(G t x y)^2 := by
    rw [← h1, ← opp_G ht hc h.on2 hu]
    ring
  have h2' : (v-n*u)*G t r s = -r*(G t u v)^2 := by
    rw [← h2, ← opp_G ht hc h.on4 hr]
    ring
  obtain ⟨hr',hu'⟩ := smooth_values hc' hx hx' h.add4 h.dup2
  apply solve_root hc' hu' hr' h1' h2' h3
  rw [← fifth_G ht hc h.on1 hn hx', F, ← mul_div_assoc, ← mul_div_assoc,
      div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr hx'))]
  exact hk

end
end M25

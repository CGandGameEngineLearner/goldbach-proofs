import Conjectures.TriangleLogSaving.Eg05.EdgePower

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

variable {S M T n a b A H k C B : ℕ} {x y : PrimePart} {z z' : ℤ}
  {s : Site C B} {u : Slot} {w : Walk} {f : Frame}

namespace Built
variable (h : Built s u w f)
include h

lemma kp : 0 < w.1 := (s.moduli.prime _ h.take.mod).pos

lemma scales : Scales s.S s.M s.W (s.leftAt u) (s.baseAt u) (s.downAt u) (s.endAt u) :=
  s.scales h.take.slot

lemma vol : s.K*s.T^16 = s.leftAt u*s.baseAt u*s.downAt u*s.endAt u :=
  (s.slots_volume h.take.slot).symm

lemma cover (ha : Coord s.S s.M A a) (hz : CubicBounds s.S s.M H z)
    (hx : z = ↑(2*w.1*x.mult*x.p:ℕ)) (hv : s.leftAt u*s.baseAt u*s.downAt u*s.endAt u = A*H) :
    f.n ≤ 20*(a*x.mult*x.p) := by
  have hl := ha.product hz hv
  have hh := h.take.loc.det.2
  have he : (lift w.2).det ≤ 20*((a:ℤ)*z) := by omega
  rw [h.det,hx] at he
  have hg : 2*w.1*f.n ≤ 20*(a*(2*w.1*x.mult*x.p)) := by exact_mod_cast he
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) h.kp)
  exact hg.trans_eq (by ring)

lemma equation (hx : z = ↑(2*w.1*x.mult*x.p:ℕ)) (hy : z' = ↑(2*w.1*y.mult*y.p:ℕ))
    (he : (a:ℤ)*z + (b:ℤ)*z' = (lift w.2).det) :
    a*x.mult*x.p + b*y.mult*y.p = f.n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) h.kp)
  rw [hx,hy,h.det] at he
  have hh : a*(2*w.1*x.mult*x.p) + b*(2*w.1*y.mult*y.p) = 2*w.1*f.n := by exact_mod_cast he
  exact Eq.trans (by ring) hh

lemma p_end : Endpoint s.S f.n 50 80 (-1) f.p :=
  h.p.negative h.num (by decide) (by decide) (by decide)
lemma q_end : Endpoint s.S f.n 300 370 (-1) f.q :=
  h.q.negative h.num (by decide) (by decide) (by decide)
lemma r_end : Endpoint s.S f.n 50 80 0 f.r :=
  h.r.positive h.num (by decide) (by decide) (by decide)
lemma s_end : Endpoint s.S f.n 300 370 0 f.s :=
  h.s'.positive h.num (by decide) (by decide) (by decide)

lemma pq : f.cycle w.2 0 ∈ edges f.n := by
  have a := h.scales.a.highC h.take.loc.a
  have b := h.scales.f.lowC h.take.loc.b
  exact make_edge h.p_end h.q_end s.regime h.num a b
    (band_distinct s.sp h.p.p h.q.p (by decide))
    (h.equation h.p.eq h.q.eq (lift w.2).first)
    (h.cover a (h.take.loc.P h.scales) h.p.eq (by ring))
    (h.cover b (h.take.loc.Q h.scales) h.q.eq (by ring))

lemma ps : f.cycle w.2 1 ∈ edges f.n := by
  have c := h.scales.a.lowC h.take.loc.c
  have d := h.scales.d.highC h.take.loc.d
  exact make_edge h.p_end h.s_end s.regime h.num c d
    (band_distinct s.sp h.p.p h.s'.p (by decide))
    (h.equation h.p.eq h.s'.eq (lift w.2).second)
    (h.cover c (h.take.loc.P h.scales) h.p.eq (by ring))
    (h.cover d (h.take.loc.U h.scales) h.s'.eq (by ring))

lemma rq : f.cycle w.2 2 ∈ edges f.n := by
  have e := h.scales.e.lowC h.take.loc.e
  have b := h.scales.f.highC h.take.loc.f
  exact make_edge h.r_end h.q_end s.regime h.num e b
    (band_distinct s.sp h.r.p h.q.p (by decide))
    (h.equation h.r.eq h.q.eq (lift w.2).third)
    (h.cover e (h.take.loc.R h.scales) h.r.eq (by ring))
    (h.cover b (h.take.loc.Q h.scales) h.q.eq (by ring))

lemma rs : f.cycle w.2 3 ∈ edges f.n := by
  have a := h.scales.e.highC h.take.loc.g
  have b := h.scales.d.lowC h.take.loc.h
  exact make_edge h.r_end h.s_end s.regime h.num a b
    (band_distinct s.sp h.r.p h.s'.p (by decide))
    (h.equation h.r.eq h.s'.eq (lift w.2).fourth)
    (h.cover a (h.take.loc.R h.scales) h.r.eq (by ring))
    (h.cover b (h.take.loc.U h.scales) h.s'.eq (by ring))

end Built
end EG05
end

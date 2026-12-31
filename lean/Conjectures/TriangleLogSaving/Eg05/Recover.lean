import Conjectures.TriangleLogSaving.Eg05.LocateEdge

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

variable {B C k : ℕ} {s : Site C B} {i j : Fin 4} {u v : Slot}
  {w w' : Walk} {x : PrimePart} {f g : Frame} {z : ℤ}

lemma signal_pos (hk : 0 < k) (he : z = ↑(2*k*x.mult*x.p:ℕ)) :
    z / (k:ℤ) = 1*(2*(x.mult:ℤ)*x.p) := by
  have ht : z = (k:ℤ)*(1*(2*(x.mult:ℤ)*x.p)) := by rw [he]; push_cast; ring
  rw [ht,Int.mul_ediv_cancel_left _ (by omega)]

lemma signal_neg (hk : 0 < k) (he : z = ↑(2*k*x.mult*x.p:ℕ)) :
    -z / (k:ℤ) = -1*(2*(x.mult:ℤ)*x.p) := by
  have ht : -z = (k:ℤ)*(-1*(2*(x.mult:ℤ)*x.p)) := by rw [he]; push_cast; ring
  rw [ht,Int.mul_ediv_cancel_left _ (by omega)]

namespace Built
variable (h : Built s u w f)
include h

lemma locate_pq : LocatedEdge s u w 0 (f.cycle w.2 0) := by
  apply trace_edge (i:=0) (u:=u) (w:=w) (s:=s) (h.scales.a.highC h.take.loc.a)
    (h.scales.f.lowC h.take.loc.b) h.p_end h.q_end
  exact Prod.ext rfl (Prod.ext (signal_pos h.kp h.p.eq) (congrArg Neg.neg (signal_pos h.kp h.q.eq)))

lemma locate_ps : LocatedEdge s u w 1 (f.cycle w.2 1) := by
  apply trace_edge (i:=1) (u:=u) (w:=w) (s:=s) (h.scales.a.lowC h.take.loc.c)
    (h.scales.d.highC h.take.loc.d) h.p_end h.s_end
  refine Prod.ext ?_ ?_
  · rfl
  change ((lift w.2).col.P / (w.1:ℤ),-((lift w.2).col.Q / (w.1:ℤ))) = _
  rw [Oct.col_P,Oct.col_Q]
  exact Prod.ext (signal_neg h.kp h.p.eq) (congrArg Neg.neg (signal_neg h.kp h.s'.eq))

lemma locate_rq : LocatedEdge s u w 2 (f.cycle w.2 2) := by
  apply trace_edge (i:=2) (u:=u) (w:=w) (s:=s) (h.scales.e.lowC h.take.loc.e)
    (h.scales.f.highC h.take.loc.f) h.r_end h.q_end
  refine Prod.ext ?_ ?_
  · rfl
  change ((lift w.2).row.P / (w.1:ℤ),-((lift w.2).row.Q / (w.1:ℤ))) = _
  rw [Oct.row_P,Oct.row_Q]
  exact Prod.ext (signal_neg h.kp h.r.eq) (congrArg Neg.neg (signal_neg h.kp h.q.eq))

lemma locate_rs : LocatedEdge s u w 3 (f.cycle w.2 3) := by
  apply trace_edge (i:=3) (u:=u) (w:=w) (s:=s) (h.scales.e.highC h.take.loc.g)
    (h.scales.d.lowC h.take.loc.h) h.r_end h.s_end
  refine Prod.ext ?_ ?_
  · rfl
  change ((lift w.2).row.col.P / (w.1:ℤ),-((lift w.2).row.col.Q / (w.1:ℤ))) = _
  rw [Oct.col_P,Oct.col_Q,Oct.row_P,Oct.row_Sg,neg_neg,neg_neg]
  exact Prod.ext (signal_pos h.kp h.r.eq) (congrArg Neg.neg (signal_pos h.kp h.s'.eq))

lemma locate (i : Fin 4) : LocatedEdge s u w i (f.cycle w.2 i) := by
  fin_cases i
  · exact h.locate_pq
  · exact h.locate_ps
  · exact h.locate_rq
  · exact h.locate_rs

lemma recover (m : Built s v w' g) (hn : f.n = g.n) (he : f.cycle w.2 i = g.cycle w'.2 j) :
    u = v ∧ (Seat.atEdge i).same w w' := by
  have hf : ok g.n (f.cycle w.2) := hn ▸ h.good_frame.1
  have hi := hf.same_index m.good_frame.1 he
  subst j
  have hh := h.locate i
  rw [he] at hh
  exact hh.recover (m.locate i) h.take.slot m.take.slot

end Built
end EG05
end

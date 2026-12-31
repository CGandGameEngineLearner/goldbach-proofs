import Conjectures.TriangleLogSaving.Eg05.FrameLink

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

variable {C B n : ℕ} {s : Site C B} {u : Slot} {w : Walk} {f : Frame} {r t : Cycle}
  {i j : Fin 4}

lemma Built.good_frame (h : Built s u w f) : good f.n (f.cycle w.2) := by
  have a := h.p_end.attach (h.scales.a.highC h.take.loc.a) s.regime h.num
  have b := h.q_end.attach (h.scales.f.lowC h.take.loc.b) s.regime h.num
  have c := h.p_end.attach (h.scales.a.lowC h.take.loc.c) s.regime h.num
  have d := h.s_end.attach (h.scales.d.highC h.take.loc.d) s.regime h.num
  have e := h.r_end.attach (h.scales.e.lowC h.take.loc.e) s.regime h.num
  have f' := h.q_end.attach (h.scales.f.highC h.take.loc.f) s.regime h.num
  have g := h.r_end.attach (h.scales.e.highC h.take.loc.g) s.regime h.num
  have i := h.s_end.attach (h.scales.d.lowC h.take.loc.h) s.regime h.num
  refine ⟨⟨?_,rfl,rfl,band_distinct s.sp h.p.p h.r.p (by decide),rfl,rfl,
    band_distinct s.sp h.q.p h.s'.p (by decide),?_,
    a.2.1,c.2.1,e.2.1,g.2.1,b.2.1,f'.2.1,d.2.1,i.2.1⟩,
    a.2.2.trans c.2.2.symm,e.2.2.trans g.2.2.symm,b.2.2.trans f'.2.2.symm,
    d.2.2.trans i.2.2.symm⟩
  · intro j
    fin_cases j
    · exact h.pq
    · exact h.ps
    · exact h.rq
    · exact h.rs
  · intro j
    fin_cases j
    · exact ⟨a.1,b.1⟩
    · exact ⟨c.1,d.1⟩
    · exact ⟨e.1,f'.1⟩
    · exact ⟨g.1,i.1⟩

def edgeColor (n : ℕ) (e : Edge) := (EK03.wt n e.1.1,EK03.wt n e.1.2)
def patternAt : Fin 4 → ℝ × ℝ
  | 0 => (-1,-1)
  | 1 => (-1,0)
  | 2 => (0,-1)
  | 3 => (0,0)

lemma ok.color (hr : ok n r) (i : Fin 4) : edgeColor n (r i) = patternAt i := by
  obtain ⟨_,_,_,_,_,_,_,_,a,c,e,g,b,f,d,h⟩ := hr
  fin_cases i
  · exact Prod.ext a b
  · exact Prod.ext c d
  · exact Prod.ext e f
  · exact Prod.ext g h

lemma patternAt_injective : Function.Injective patternAt := by
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [patternAt] at he

lemma ok.same_index (hr : ok n r) (ht : ok n t) (he : r i = t j) : i = j :=
  patternAt_injective ((hr.color i).symm.trans ((congrArg (edgeColor n) he).trans (ht.color j)))

end EG05
end

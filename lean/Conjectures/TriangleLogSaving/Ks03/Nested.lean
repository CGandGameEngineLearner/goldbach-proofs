import Mathlib
import Conjectures.TriangleLogSaving.Ks03.Base
import Conjectures.TriangleLogSaving.Ks03.Rank
import Conjectures.TriangleLogSaving.Ks03.P14
import Conjectures.TriangleLogSaving.Ks03.P15
import Conjectures.TriangleLogSaving.Ks03.P16
import Conjectures.TriangleLogSaving.Ks03.P17

namespace InteriorRank
lemma verified : Passed := by
  intro i hi
  have h : i < 176 := Finset.mem_range.mp hi
  by_cases p0 : i < 1
  · exact cover packed0 (by omega) p0
  by_cases p1 : i < 2
  · exact cover packed1 (by omega) p1
  by_cases p2 : i < 3
  · exact cover packed2 (by omega) p2
  by_cases p3 : i < 4
  · exact cover packed3 (by omega) p3
  by_cases p4 : i < 5
  · exact cover packed4 (by omega) p4
  by_cases p5 : i < 6
  · exact cover packed5 (by omega) p5
  by_cases p6 : i < 8
  · exact cover packed6 (by omega) p6
  by_cases p7 : i < 11
  · exact cover packed7 (by omega) p7
  by_cases p8 : i < 17
  · exact cover packed8 (by omega) p8
  by_cases p9 : i < 69
  · exact cover packed9 (by omega) p9
  by_cases p10 : i < 89
  · exact cover packed10 (by omega) p10
  by_cases p11 : i < 99
  · exact cover packed11 (by omega) p11
  by_cases p12 : i < 117
  · exact cover packed12 (by omega) p12
  by_cases p13 : i < 130
  · exact cover packed13 (by omega) p13
  by_cases p14 : i < 145
  · exact cover packed14 (by omega) p14
  by_cases p15 : i < 168
  · exact cover packed15 (by omega) p15
  by_cases p16 : i < 173
  · exact cover packed16 (by omega) p16
  by_cases p17 : i < 176
  · exact cover packed17 (by omega) p17
  omega
end InteriorRank

namespace LiftFrame
open OnePoint (flag)
lemma untied {e : ℕ} {m d : ℕ → ℝ} (h : Data e m d) (hn : Distinct d)
    (i : ℕ) : flag e d i ≠ true := by
  intro f
  apply hn
  refine InteriorRank.clique InteriorRank.verified ⟨h.valid,fun _ => tiedVal h,?_⟩
    ⟨i,f⟩ (clique h hn)
  intro j hj x hx nx
  obtain ⟨a,_,_,b⟩ := of_decide_eq_true hj
  exact within h a b hx nx
end LiftFrame

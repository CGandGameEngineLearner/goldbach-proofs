import Conjectures.TriangleLogSaving.Ow03.HighA
import Conjectures.TriangleLogSaving.Ow03.HighB
import Conjectures.TriangleLogSaving.Ow03.HighC
import Conjectures.TriangleLogSaving.Ow03.HighD
import Conjectures.TriangleLogSaving.Ow03.HighE
import Conjectures.TriangleLogSaving.Ow03.HighF
import Conjectures.TriangleLogSaving.Ow03.HighG
import Conjectures.TriangleLogSaving.Ow03.HighH
import Conjectures.TriangleLogSaving.Ow03.Sound

namespace OW03
open PairErasure Finset OW02

private lemma following {m n : ℕ}
    (a : ((high.drop m).take n).all highOK = true)
    (b : (high.drop (m+n)).all highOK = true) :
    (high.drop m).all highOK = true := by
  have hh := congrArg (fun xs => xs.all highOK) (List.take_append_drop n (high.drop m))
  change (((high.drop m).take n) ++ (high.drop m).drop n).all highOK =
    (high.drop m).all highOK at hh
  rw [List.all_append, a, List.drop_drop, b] at hh
  exact hh.symm

private lemma all_high : high.all highOK = true := by
  change (high.drop 0).all highOK = true
  apply following blockH0
  apply following blockH1
  apply following blockH2
  apply following blockH3
  apply following blockH4
  apply following blockH5
  apply following blockH6
  apply following blockH7
  apply following blockH8
  apply following blockH9
  apply following blockH10
  apply following blockH11
  apply following blockH12
  apply following blockH13
  apply following blockH14
  exact blockH15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6500000 in
private theorem in_range : high.all (fun t =>
    decide (t.1 < 181) && decide (t.2.1 < 181) && decide (t.2.2 < 181)) = true := by
  decide +kernel

theorem high_case {t : Trio} (ht : t ∈ high) {e : ℕ} (he : e ∈ I)
    (out : e ∉ ({t.1,t.2.1,t.2.2} : Finset ℕ))
    {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (g : good b c d = true) {v : ℕ → ℝ}
    (hb : obs (w b) v = 0) (hc : obs (w c) v = 0) (hd' : obs (w d) v = 0) :
    HasMinor v t e := by
  have inside := List.all_eq_true.mp in_range t ht
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at inside
  have hi : t.1 ∈ I := mem_range.mpr inside.1.1
  have hj : t.2.1 ∈ I := mem_range.mpr inside.1.2
  have hk : t.2.2 ∈ I := mem_range.mpr inside.2
  simp only [mem_insert,mem_singleton,not_or] at out
  have on := tag_on he out.1 out.2.1 out.2.2
  have use (f : Vec) (small : Small f) (rel : ∑ i ∈ I, (f i : ℝ) * lin v i = 0)
      (solid_f : solid t f = true) : HasMinor v t e := by
    refine ⟨u,p,q,f,small_u,small_p,small_q,small,orth_u v,orth_p v,orth_q v,rel,?_⟩
    apply mask4_sound small_u small_p small_q small hi hj hk he
    rw [eq_of_beq solid_f]
    exact on
  have test := List.all_eq_true.mp all_high t ht
  rcases Bool.or_eq_true_iff.mp test with first | rest
  · exact use s small_s (orth_s v) first
  have useR {x : ℕ} (hx : x < 42) (rel : obs (w x) v = 0) (ox : ordinary x = true) :
      HasMinor v t e := by
    have check := List.all_eq_true.mp rest x (List.mem_range.mpr hx)
    exact use (fastR x) (small_fastR hx) (orth_fastR hx rel) (by simpa [ox] using check)
  rcases ordinary_covered bc cd g with a | a | a
  · exact useR (bc.trans (cd.trans hd)) hb a
  · exact useR (cd.trans hd) hc a
  · exact useR hd hd' a

end OW03

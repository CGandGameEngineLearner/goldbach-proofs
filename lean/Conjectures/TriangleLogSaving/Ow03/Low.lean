import Conjectures.TriangleLogSaving.Ow03.LowA
import Conjectures.TriangleLogSaving.Ow03.LowB
import Conjectures.TriangleLogSaving.Ow03.LowC
import Conjectures.TriangleLogSaving.Ow03.LowD
import Conjectures.TriangleLogSaving.Ow03.LowE
import Conjectures.TriangleLogSaving.Ow03.LowF
import Conjectures.TriangleLogSaving.Ow03.LowG
import Conjectures.TriangleLogSaving.Ow03.LowH
import Conjectures.TriangleLogSaving.Ow03.LowSound

namespace OW03
open PairErasure Finset OW02

namespace Low
private lemma all_complete {t : Trio} (ht : t ∈ low) : complete t = true := by
  simp only [low, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact item0
  · exact item1
  · exact item2
  · exact item3
  · exact item4
  · exact item5
  · exact item6
  · exact item7
  · exact item8
  · exact item9
  · exact item10
  · exact item11
  · exact item12
  · exact item13
  · exact item14
  · exact item15
  · exact item16
  · exact item17
  · exact item18
  · exact item19
  · exact item20
  · exact item21
  · exact item22
  · exact item23
  · exact item24
  · exact item25
  · exact item26
  · exact item27
  · exact item28
  · exact item29
end Low

theorem low_case {t : Trio} (ht : t ∈ low) {e : ℕ} (he : e ∈ I)
    (out : e ∉ ({t.1,t.2.1,t.2.2} : Finset ℕ))
    {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (g : good b c d = true) {v : ℕ → ℝ}
    (hb : obs (w b) v = 0) (hc : obs (w c) v = 0) (hd' : obs (w d) v = 0) :
    HasMinor v t e :=
  Low.sound ht (Low.all_complete ht) he out bc cd hd g hb hc hd'

end OW03

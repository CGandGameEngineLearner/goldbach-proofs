import Conjectures.TriangleLogSaving.Ow03.Finish
import Conjectures.TriangleLogSaving.Ow03.High
import Conjectures.TriangleLogSaving.Ow03.Low
import Conjectures.TriangleLogSaving.Ow03.Middle
import Conjectures.TriangleLogSaving.Ow03.MidSound
import Conjectures.TriangleLogSaving.Ow03.MidAll

namespace OW03
open PairErasure Finset OV01 OW02
open scoped Classical

/- For the intact repair readings only three classes of old
   triangles remain. Each class supplies a separating minor for
   every possible location of the erasure. -/
set_option maxRecDepth 16384 in
theorem answer :
    (((OU02.fixes.powersetCard 3).filter OW02.safe).filter Robust).card = 9248 := by
  apply finish
  intro b c d bc cd hd g t ht e he out v hb hc hd'
  rcases classify ht with l|m|h
  · exact low_case l he out bc cd hd g hb hc hd'
  · exact mid_case Mid.signal_sound Mid.all_pass m ht he out bc cd hd g hb hc hd'
  · exact high_case h he out bc cd hd g hb hc hd'

end OW03

import Conjectures.TriangleLogSaving.Ov01.Count
import Conjectures.TriangleLogSaving.Ov01.Census

namespace OV01
open PairErasure Finset

theorem answer [DecidablePred Exact] :
    ((M.powersetCard 2).filter Exact).card = 187 ∧
    ((M.powersetCard 3).filter Exact).card = 495 :=
  counts count2 count3

end OV01

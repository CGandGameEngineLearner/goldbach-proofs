import Conjectures.TriangleLogSaving.Hj05.DataQ0
import Conjectures.TriangleLogSaving.Hj05.DataQ1
import Conjectures.TriangleLogSaving.Hj05.DataQ2
import Conjectures.TriangleLogSaving.Hj05.DataQ3

namespace H5

def dataQ : ℕ := (dataQ0 <<< 0) ||| (dataQ1 <<< 262144) ||| (dataQ2 <<< 524288) ||| (dataQ3 <<< 786432)

end H5

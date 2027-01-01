import Conjectures.TriangleLogSaving.Lp08.Scan00
import Conjectures.TriangleLogSaving.Lp08.Scan01
import Conjectures.TriangleLogSaving.Lp08.Scan02
import Conjectures.TriangleLogSaving.Lp08.Scan03
import Conjectures.TriangleLogSaving.Lp08.Scan04
import Conjectures.TriangleLogSaving.Lp08.Scan05
import Conjectures.TriangleLogSaving.Lp08.Scan06
import Conjectures.TriangleLogSaving.Lp08.Scan07
import Conjectures.TriangleLogSaving.Lp08.Scan08
import Conjectures.TriangleLogSaving.Lp08.Scan09
import Conjectures.TriangleLogSaving.Lp08.Scan10
import Conjectures.TriangleLogSaving.Lp08.Scan11
import Conjectures.TriangleLogSaving.Lp08.Scan12
import Conjectures.TriangleLogSaving.Lp08.Scan13
import Conjectures.TriangleLogSaving.Lp08.Scan14
import Conjectures.TriangleLogSaving.Lp08.Scan15
import Conjectures.TriangleLogSaving.Lp08.Scan16
import Conjectures.TriangleLogSaving.Lp08.Scan17
import Conjectures.TriangleLogSaving.Lp08.Scan18
import Conjectures.TriangleLogSaving.Lp08.Scan19
import Conjectures.TriangleLogSaving.Lp08.Scan20
import Conjectures.TriangleLogSaving.Lp08.Scan21
import Conjectures.TriangleLogSaving.Lp08.Scan22
import Conjectures.TriangleLogSaving.Lp08.Scan23
import Conjectures.TriangleLogSaving.Lp08.Scan24
import Conjectures.TriangleLogSaving.Lp08.Scan25
import Conjectures.TriangleLogSaving.Lp08.Scan26
import Conjectures.TriangleLogSaving.Lp08.Scan27

namespace LP08
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem complete : Sweep 0 15015 :=
  (pairSweep (pairSweep (pairSweep (pairSweep run0 (pairSweep run1 run2)) (pairSweep (pairSweep run3 run4) (pairSweep run5 run6))) (pairSweep (pairSweep run7 (pairSweep run8 run9)) (pairSweep (pairSweep run10 run11) (pairSweep run12 run13)))) (pairSweep (pairSweep (pairSweep run14 (pairSweep run15 run16)) (pairSweep (pairSweep run17 run18) (pairSweep run19 run20))) (pairSweep (pairSweep (pairSweep run21 run22) (pairSweep run23 run24)) (pairSweep (pairSweep run25 run26) (pairSweep run27 gapB)))))
end LP08

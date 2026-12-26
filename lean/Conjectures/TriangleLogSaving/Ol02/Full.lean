import Conjectures.TriangleLogSaving.Ol02.Bounds
import Conjectures.TriangleLogSaving.Ol02.Simple
import Conjectures.TriangleLogSaving.Ol02.Plate00
import Conjectures.TriangleLogSaving.Ol02.Plate01
import Conjectures.TriangleLogSaving.Ol02.Plate02
import Conjectures.TriangleLogSaving.Ol02.Plate03
import Conjectures.TriangleLogSaving.Ol02.Plate04
import Conjectures.TriangleLogSaving.Ol02.Plate05
import Conjectures.TriangleLogSaving.Ol02.Plate06
import Conjectures.TriangleLogSaving.Ol02.Plate07
import Conjectures.TriangleLogSaving.Ol02.Plate08
import Conjectures.TriangleLogSaving.Ol02.Plate09
import Conjectures.TriangleLogSaving.Ol02.Plate10
import Conjectures.TriangleLogSaving.Ol02.Plate11
import Conjectures.TriangleLogSaving.Ol02.Plate12
import Conjectures.TriangleLogSaving.Ol02.Plate13
import Conjectures.TriangleLogSaving.Ol02.Plate14
import Conjectures.TriangleLogSaving.Ol02.Plate15
import Conjectures.TriangleLogSaving.Ol02.Plate16
import Conjectures.TriangleLogSaving.Ol02.Plate17
import Conjectures.TriangleLogSaving.Ol02.Plate18
import Conjectures.TriangleLogSaving.Ol02.Plate19
import Conjectures.TriangleLogSaving.Ol02.Plate20
import Conjectures.TriangleLogSaving.Ol02.Plate21
import Conjectures.TriangleLogSaving.Ol02.Plate22
import Conjectures.TriangleLogSaving.Ol02.Plate23

namespace Four
set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
lemma allDone : Tested fans := by
  have e : fans = series0 ++ (series1 ++ (series2 ++ (series3 ++ (series4 ++ (series5 ++ (series6 ++ (series7 ++ (series8 ++ (series9 ++ (series10 ++ (series11 ++ (series12 ++ (series13 ++ (series14 ++ (series15 ++ (series16 ++ (series17 ++ (series18 ++ (series19 ++ (series20 ++ (series21 ++ (series22 ++ (series23))))))))))))))))))))))) := by rfl
  rw [e]
  refine connect seriesOK0 ?_
  refine connect seriesOK1 ?_
  refine connect seriesOK2 ?_
  refine connect seriesOK3 ?_
  refine connect seriesOK4 ?_
  refine connect seriesOK5 ?_
  refine connect seriesOK6 ?_
  refine connect seriesOK7 ?_
  refine connect seriesOK8 ?_
  refine connect seriesOK9 ?_
  refine connect seriesOK10 ?_
  refine connect seriesOK11 ?_
  refine connect seriesOK12 ?_
  refine connect seriesOK13 ?_
  refine connect seriesOK14 ?_
  refine connect seriesOK15 ?_
  refine connect seriesOK16 ?_
  refine connect seriesOK17 ?_
  refine connect seriesOK18 ?_
  refine connect seriesOK19 ?_
  refine connect seriesOK20 ?_
  refine connect seriesOK21 ?_
  refine connect seriesOK22 ?_
  exact seriesOK23

lemma finishFour : Trip.lastCases := by
  refine conclude (q:=fan1) (l:=fans) (ts:=trios) rfl firstChecked hasCenters ?_ triList ?_ ?_
  · exact List.all_eq_true.mpr fun p hp => (allDone p hp).first
  · exact fun p hp => (allDone p hp).further
  exact List.all_eq_true.mpr fun p hp => (allDone p hp).spoke
end Four

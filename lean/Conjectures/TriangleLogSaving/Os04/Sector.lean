import Mathlib
import Conjectures.TriangleLogSaving.Os04.Sec0
import Conjectures.TriangleLogSaving.Os04.Sec1
import Conjectures.TriangleLogSaving.Os04.Sec2
import Conjectures.TriangleLogSaving.Os04.Sec3
import Conjectures.TriangleLogSaving.Os04.Sec4
import Conjectures.TriangleLogSaving.Os04.Sec5
import Conjectures.TriangleLogSaving.Os04.Sec6
import Conjectures.TriangleLogSaving.Os04.Sec7
import Conjectures.TriangleLogSaving.Os04.Sec8

namespace F.Probe
open Finset
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem screen_ok (i : ℕ) (hi : i < 4777) : screen i = true := by
  by_cases h0 : i < 320
  · exact piece sec0 (by omega) h0
  by_cases h320 : i < 640
  · exact piece sec320 (by omega) h320
  by_cases h640 : i < 960
  · exact piece sec640 (by omega) h640
  by_cases h960 : i < 1152
  · exact piece sec960 (by omega) h960
  by_cases h1152 : i < 1472
  · exact piece sec1152 (by omega) h1152
  by_cases h1472 : i < 1792
  · exact piece sec1472 (by omega) h1472
  by_cases h1792 : i < 2112
  · exact piece sec1792 (by omega) h1792
  by_cases h2112 : i < 2304
  · exact piece sec2112 (by omega) h2112
  by_cases h2304 : i < 2624
  · exact piece sec2304 (by omega) h2304
  by_cases h2624 : i < 2944
  · exact piece sec2624 (by omega) h2624
  by_cases h2944 : i < 3264
  · exact piece sec2944 (by omega) h2944
  by_cases h3264 : i < 3456
  · exact piece sec3264 (by omega) h3264
  by_cases h3456 : i < 3776
  · exact piece sec3456 (by omega) h3456
  by_cases h3776 : i < 4096
  · exact piece sec3776 (by omega) h3776
  by_cases h4096 : i < 4224
  · exact piece sec4096 (by omega) h4096
  by_cases h4224 : i < 4512
  · exact piece sec4224 (by omega) h4224
  by_cases h4512 : i < 4620
  · exact piece sec4512 (by omega) h4512
  by_cases h4620 : i < 4672
  · exact piece sec4620 (by omega) h4620
  by_cases h4672 : i < 4724
  · exact piece sec4672 (by omega) h4672
  exact piece sec4724 (by omega) hi
end F.Probe

import Conjectures.TriangleLogSaving.Nx01.Rules

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good5 : root 5 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good6 : root 6 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good7 : root 7 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good8 : root 8 := by decide +kernel

end XFour

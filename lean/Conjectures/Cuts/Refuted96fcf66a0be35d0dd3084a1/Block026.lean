import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part026to3587 : Span 3575 3587 := (Span.start 3575).step [
  0,131,23,14369,7,31,83,0,179,71,809,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026to3601 : Span 3575 3601 := part026to3587.step [
  199,1063,67,139,251,1439,0,524287,547,0,173,101,53,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026to3611 : Span 3575 3611 := part026to3601.step [
  1229,25171,127,31,59,67,29,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026to3629 : Span 3575 3629 := part026to3611.step [
  0,933463,67,11,0,16333,1473319,593,83944363,59,103,1093,57179,179,6661,30298663,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026to3650 : Span 3575 3650 := part026to3629.step [
  23,53,1187,23,1433,16087,509,2521,71,1789,31,229,0,3253,197,7,1194733,52131479,29,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026to3657 : Span 3575 3657 := part026to3650.step [
  0,7,61,269,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026to3661 : Span 3575 3661 := part026to3657.step [
  181,0,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026to3676 : Span 3575 3676 := part026to3661.step [
  0,810583,787,211,17389,31,399281,1083611,69763,0,79,1373,1367,19,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026to3701 : Span 3575 3701 := part026to3676.step [
  11,1171,67,0,1487,11,252457,32173,20149,0,666269,47237,854363,30549821,83,11443,1667,128201,116371,0,67,139,1867,23,
  0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part026 : Span 3575 3713 := part026to3701.step [
  137,7,18795397,431,487603,2693,711463,79,68531,619,0,0] (by decide +kernel)

end Cut43295

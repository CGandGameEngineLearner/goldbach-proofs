import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part022to3063 : Span 3037 3063 := (Span.start 3037).step [
  11,23,307,79,293,107,11,19,1571,1641053,1451,0,37,248981,4409,11,751,479,19,67,29,433,0,307,
  67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022to3077 : Span 3037 3077 := part022to3063.step [
  3491,29,11,1377293,15053,599,0,229,29,3643,11,371071,139,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022to3104 : Span 3037 3104 := part022to3077.step [
  23,127,1051,1093,3823,283,221873,31,1327,2591,31,0,61,1187,27943,31,19,79,983,2329499,197,11,127,1187,
  3821119,6961,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022to3110 : Span 3037 3110 := part022to3104.step [
  0,71,569,0,1377293,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022to3133 : Span 3037 3133 := part022to3110.step [
  2503,909529,107,647,1327,0,163,11,11,701,19,83,2198879,15433889,23,0,61,266351,15493,79,293,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022to3142 : Span 3037 3142 := part022to3133.step [
  2083,0,2480981,23539,101,9160243,0,77591,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022to3161 : Span 3037 3161 := part022to3142.step [
  67,149,87194687,37321,3181,7,6031409,433,127,229717,3697,131,0,47,53,29,6552121,31,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022to3181 : Span 3037 3181 := part022to3161.step [
  61,1087,6473,487,229,37,223,739,761,193,58864859,0,11,107,251879,765763,727,23,42293,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022to3192 : Span 3037 3192 := part022to3181.step [
  694783,0,59,38053,67,524287,53,7,0,1277,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part022 : Span 3037 3199 := part022to3192.step [
  227,67,181,80082361,1087,0,0] (by decide +kernel)

end Cut43295

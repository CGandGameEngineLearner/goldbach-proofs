import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part016to2223 : Span 2203 2223 := (Span.start 2203).step [
  233917,0,229,934597,11,356171,13,1783,137,11,223,773,11,31,15329,11,0,347,433,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016to2239 : Span 2203 2239 := part016to2223.step [
  8198191,563,9059,0,37,3823,19,137,163,4507,298579,148171,13789,653,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016to2270 : Span 2203 2270 := part016to2239.step [
  223,11,1721,967,2203,701,23,359,59,1051,983,4597,557,227,47,163,167,11,461,11,0,61,8191,823,
  0,11,364411,29,269,439,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016to2308 : Span 2203 2308 := part016to2270.step [
  47,36563,47279,797,11,263,0,5227,4929359,31,1130587,71,317,7,137,191,167,1834513,67,0,107,47,133283,107,
  8881391,7333,77469239,1129,229,127,937,45263,37,79,709,29,14030021,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016to2314 : Span 2203 2314 := part016to2308.step [
  0,123551,75161,4364431,173,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016to2335 : Span 2203 2335 := part016to2314.step [
  37,0,71,659,0,7516471,7,23887,47,237283,1381,5573,79,131,269,1571,22151117,23,647,241,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016to2342 : Span 2203 2342 := part016to2335.step [
  31,31855559,701,4799,4591,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016to2357 : Span 2203 2357 := part016to2342.step [
  1559,0,1033,83,617,6661,7,48119,587,5201939,39511,552649,83,14797,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016to2361 : Span 2203 2361 := part016to2357.step [
  0,0,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part016 : Span 2203 2363 := part016to2361.step [
  173,0] (by decide +kernel)

end Cut43295

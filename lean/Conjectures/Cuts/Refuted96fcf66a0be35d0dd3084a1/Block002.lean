import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part002to279 : Span 265 279 := (Span.start 265).step [
  29,263,19813,127,61,83,107,431,997,71,67,0,911,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part002to311 : Span 265 311 := part002to279.step [
  271,4729,2203,241,229,13291,997,23,293,149,61,21467,401,67,29,433,137,67,0,4391,29,19,521,283,
  7,3323,0,11,23,12281,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part002to334 : Span 265 334 := part002to311.step [
  419,19609,37,4328921,67,11,47,2767,2333,47,47,2245247,0,101533,229,4663,0,36325463,461,52105303,47,7,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part002to347 : Span 265 347 := part002to334.step [
  1471,0,3559,1153,307,7,7,433,332993,31,47269,419,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part002to377 : Span 265 377 := part002to347.step [
  0,434963,1223,40013,127,23,37,19,47,263,487211,11,151379,137,1361,43019,0,251,2423,347,179,24624707,227,2683,
  229,47,59,4268219,223,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part002to397 : Span 265 397 := part002to377.step [
  373,167,11,233,263,54617,107,5849,0,0,250693,37,61,29,37,1723,463,19861,74143,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part002to428 : Span 265 428 := part002to397.step [
  4756579,0,1831,271,23,167,10559,4629139,730969,107,11177,11,0,197,223,88897,33863,29,11,211333,8963,67,11,877,
  443,648239,441349,23,149,2338901,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part002to439 : Span 265 439 := part002to428.step [
  23,0,233,2719,18749,0,271,42019,11,269,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part002 : Span 265 455 := part002to439.step [
  0,197,0,5556367,2129,83,27253,197,61,461,463,47,23,19,233,0] (by decide +kernel)

end Cut43295

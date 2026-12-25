import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part053to8197 : Span 8185 8197 := (Span.start 8185).step [
  29,94903817,347,0,2039,29,2251,23,3083,47,7723,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8209 : Span 8185 8209 := part053to8197.step [
  0,11,619753,13633,61,889349,0,1823,19,557,161683,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8233 : Span 8185 8233 := part053to8209.step [
  59,19,101,67,15121,1567,0,13868339,23,5077,103,15959,0,149,7,23,569,11,389,37,1818407,29,1190899,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8251 : Span 8185 8251 := part053to8233.step [
  577,41589371,8081,19457,241,15791,103,83,2269,653,16360133,0,5606849,1987,11,20477,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8278 : Span 8185 8278 := part053to8251.step [
  29,7,0,73181,11,11,11,29,0,511417,0,15349,67,71353,23,139,7211,26731,433,1789,127,19,36571,2029241,
  467,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8313 : Span 8185 8313 := part053to8278.step [
  29,347,173,79843,47,7,652577,442579,269,23,57191,71,0,67,23,23,137,735689,3049,647,613,144341,0,3761,
  263,31,1741,9405761,439,269,557,11,13151,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8323 : Span 8185 8323 := part053to8313.step [
  2111,3137,91367,79,11,0,19,0,139,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8335 : Span 8185 8335 := part053to8323.step [
  137,7,4423,0,1237373,11,0,43539863,7,2678227,9187,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8339 : Span 8185 8339 := part053to8335.step [
  107,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053to8381 : Span 8185 8381 := part053to8339.step [
  0,163,79,0,47,23,37,6961231,37,11551,33076819,199,211,47,139,877,1523,11,0,67891,145903,23,11,23,
  743,67,1949,2377,61,15031319,67,12953387,223,590327,271,9194771,996859,234281,59,167,66923,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part053 : Span 8185 8399 := part053to8381.step [
  19,137,3061,0,1993,11,467,29,553589,0,577,169369,67,83,1489,7,1412051,0] (by decide +kernel)

end Cut43295

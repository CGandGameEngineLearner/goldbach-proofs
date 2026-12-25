import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part059to9327 : Span 9319 9327 := (Span.start 9319).step [
  332711,2351,293,0,263,49633,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9339 : Span 9319 9339 := part059to9327.step [
  0,0,23,197,9491453,7,29,941,31,223,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9349 : Span 9319 9349 := part059to9339.step [
  2722337,4549,9036091,11,223,0,10039,101,118861,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9370 : Span 9319 9370 := part059to9349.step [
  149,23,0,31,5843,241,263,557,241,11,20063,1093,23873,2828741,857,0,71,211,229,55799,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9382 : Span 9319 9382 := part059to9370.step [
  29,229,23,0,11,421,5647,0,29,22741,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9419 : Span 9319 9419 := part059to9382.step [
  1321483,442919,101,287437,281,136261,37,107,409,107,11,103,773683,17479907,19427,115561,26850529,2411,79,56872687,137,187339,191,1268791,
  367,3497891,23,0,1049,19,691,137,0,10846721,743,83,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9429 : Span 9319 9429 := part059to9419.step [
  2521,0,67,0,129593,283909,409,2069,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9437 : Span 9319 9437 := part059to9429.step [
  1286969,29,887,0,3620843,233,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9451 : Span 9319 9451 := part059to9437.step [
  823,257501,44647,18629939,11,77201,0,0,186619,1123,2399,47,1843859,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9455 : Span 9319 9455 := part059to9451.step [
  0,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059to9464 : Span 9319 9464 := part059to9455.step [
  283,877,0,11,461,0,241,845987,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part059 : Span 9319 9469 := part059to9464.step [
  31,3469019,0,2977739,0] (by decide +kernel)

end Cut43295

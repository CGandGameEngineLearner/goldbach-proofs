import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part005to752 : Span 748 752 := (Span.start 748).step [
  0,127,373,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part005to762 : Span 748 762 := part005to752.step [
  11,107,0,23,127,11,103,29,4337,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part005to779 : Span 748 779 := part005to762.step [
  209621,439,7,29,79,229,22003,132071,375709,7,29,1619,0,8088791,31,315691,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part005to792 : Span 748 792 := part005to779.step [
  127,37,0,70622311,8017,22157,0,61,1031,1319,0,18621569,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part005to807 : Span 748 807 := part005to792.step [
  4093,83,0,23,11,11,3671,14957,0,11,367,127,9677,863,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part005to818 : Span 748 818 := part005to807.step [
  11,3047309,1823,53,59,11,173,0,11,10861,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part005to845 : Span 748 845 := part005to818.step [
  11,375623,1249,241,1303,28039651,0,690607,11,11471,47,653,463,127,5441,2584583,71,0,3517,229,11,1031,653,19,
  534101,7,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part005to861 : Span 748 861 := part005to845.step [
  281,71,409,40483,56299,29,0,271,0,889501,29,103,0,79,47,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part005 : Span 748 865 := part005to861.step [
  2477639,37,0,0] (by decide +kernel)

end Cut43295

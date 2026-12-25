import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part033to4778 : Span 4753 4778 := (Span.start 4753).step [
  229,83,7,27329,708899,29,71,11,124213,1061,4363,47,619,865801,0,11,67,29179303,0,19,4903,140761,29,31,
  0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4798 : Span 4753 4798 := part033to4778.step [
  0,47,55220833,3709,340643,19,13522079,6829,29,2161,25070501,677,179,3547,647,461,191,47,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4823 : Span 4753 4823 := part033to4798.step [
  0,0,23,23297,2617,7,47,47,3761,51473,47,11,197,47,5857,149,17437081,31,6949,137,29,47,223,19,
  0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4845 : Span 4753 4845 := part033to4823.step [
  31,149,0,1831877,503,19,29,11,24043,127,163,67,3631,1595483,167,0,677,223,5332841,10159,5743,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4862 : Span 4753 4862 := part033to4845.step [
  14944219,101,0,797,467,85387301,503,1193,34283,131,37,1327,11,1117,71,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4891 : Span 4753 4891 := part033to4862.step [
  6823,127,8590573,3011,79,613,7,0,1721,83,1187,47,553543,117109,15749,211,199,4933,5387,30937,12541,101741,547,29,
  79,127,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4903 : Span 4753 4903 := part033to4891.step [
  127,1097,63188687,71,127,14737,0,24671,0,409,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4911 : Span 4753 4911 := part033to4903.step [
  4523,29,229,23291,1861,0,71,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4931 : Span 4753 4931 := part033to4911.step [
  7,29,59,1237211,0,7,57389,11,140207,503,3041,241,9661,42463,0,199,0,47,239,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033to4943 : Span 4753 4943 := part033to4931.step [
  1259,255487,67,3767,11,0,10723,29,2611507,991,39623,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part033 : Span 4753 4965 := part033to4943.step [
  107,2591,3571,823,127,27701,23,3001,29,823,31,18041,1151,29,0,11,61,0,7,241,191,0] (by decide +kernel)

end Cut43295

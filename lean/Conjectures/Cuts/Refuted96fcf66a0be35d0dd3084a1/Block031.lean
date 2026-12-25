import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part031to4455 : Span 4447 4455 := (Span.start 4447).step [
  29,0,0,167,2633,163,283,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4457 : Span 4447 4457 := part031to4455.step [
  0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4466 : Span 4447 4466 := part031to4457.step [
  0,103,263,11,47,727,59,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4484 : Span 4447 4484 := part031to4466.step [
  229,0,29,0,7,58207,3169,67,71,1848589,1039,307,569,439,233,0,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4495 : Span 4447 4495 := part031to4484.step [
  1787,0,61,57829,29,1816063,1901,0,343193,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4502 : Span 4447 4502 := part031to4495.step [
  0,167,51049241,0,127,47,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4529 : Span 4447 4529 := part031to4502.step [
  211,11,18587,3313,283,2533039,643,0,8221,86257,61,67,57259,11,67,1373,2405443,30133,21472391,23,1553,87869,76511,85298867,
  173,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4535 : Span 4447 4535 := part031to4529.step [
  26261,107,0,311,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4550 : Span 4447 4550 := part031to4535.step [
  0,11,11,11,7,19,1827703,0,5503,7,127,418169,4957,2129,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4576 : Span 4447 4576 := part031to4550.step [
  23,55001,2207,743,64474219,4493,0,67427,461,29,79,601751,19,2081,29,0,61,11,2437763,50087,23,0,14081017,2683,
  23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4581 : Span 4447 4581 := part031to4576.step [
  57859,0,0,245621,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031to4607 : Span 4447 4607 := part031to4581.step [
  11,577,0,59,0,587,1249,2689,24018023,57922219,0,269,77171,11,83,71693,433,263,5387,173,7489,83,633967,103,
  11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part031 : Span 4447 4622 := part031to4607.step [
  521,79,83,193,0,142271,11,79,28081,31,69371,11,107,142427,0] (by decide +kernel)

end Cut43295

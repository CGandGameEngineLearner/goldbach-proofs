import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part032to4631 : Span 4622 4631 := (Span.start 4622).step [
  1061,223,0,0,11,103,2975263,198337,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4652 : Span 4622 4652 := part032to4631.step [
  131,310663,53,2423,11,109313,85364593,23,0,26021,263,59,131,229,0,1297,26154391,23,11,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4670 : Span 4622 4670 := part032to4652.step [
  0,695641,37,4759,11,11,1611227,5297,3392161,0,11,18257,3761,61,239,0,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4677 : Span 4622 4677 := part032to4670.step [
  0,83,281,0,23,7,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4690 : Span 4622 4690 := part032to4677.step [
  11,125399,0,54277,0,1277,31,1523,0,61,409,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4696 : Span 4622 4696 := part032to4690.step [
  619,27000929,0,53,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4705 : Span 4622 4705 := part032to4696.step [
  0,0,263,149,131,79,67,149,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4713 : Span 4622 4713 := part032to4705.step [
  0,0,6553,79,11,23531,307,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4733 : Span 4622 4733 := part032to4713.step [
  211,359,37,127,11,223,5791,1381,223,23,67,25237,1637,0,11,11,131,197,131,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4739 : Span 4622 4739 := part032to4733.step [
  754967,79,0,31,40343,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032to4750 : Span 4622 4750 := part032to4739.step [
  11,2370569,0,967,479,22343,29,0,97,96171923,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part032 : Span 4622 4753 := part032to4750.step [
  1307,6199,0] (by decide +kernel)

end Cut43295

import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part010to1581 : Span 1567 1581 := (Span.start 1567).step [
  3821,47,10303,1153,67,207563,0,47,29,71,0,30307,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part010to1589 : Span 1567 1589 := part010to1581.step [
  4243,58171327,23,0,2559421,5279,223,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part010to1595 : Span 1567 1595 := part010to1589.step [
  645833,0,0,591881,31,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part010to1608 : Span 1567 1608 := part010to1595.step [
  1873,191,11,53,83,37,8412889,0,11,491,47,15467,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part010to1626 : Span 1567 1626 := part010to1608.step [
  11,47,79,1243367,127,83,129757,191,349,26107,124769,37,1327,0,823,0,148633,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part010to1634 : Span 1567 1634 := part010to1626.step [
  16561,53,10639,0,0,29,211,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part010to1640 : Span 1567 1640 := part010to1634.step [
  1297,233,11,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part010to1643 : Span 1567 1643 := part010to1640.step [
  0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part010 : Span 1567 1663 := part010to1643.step [
  1182611,3527,0,19,269,65407,4547,0,137,1721,401,37,617,53,1567,11,9029,59,2687,0] (by decide +kernel)

end Cut43295

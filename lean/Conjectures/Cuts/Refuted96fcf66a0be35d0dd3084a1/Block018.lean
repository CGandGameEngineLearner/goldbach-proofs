import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part018to2557 : Span 2552 2557 := (Span.start 2552).step [
  59,8311,0,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2564 : Span 2552 2564 := part018to2557.step [
  11,1747,0,31,467,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2575 : Span 2552 2575 := part018to2564.step [
  7,11,173,53,11,11,0,7,179,19,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2594 : Span 2552 2594 := part018to2575.step [
  0,302279,11,11,11,0,3299,74377,3313,227,19,61,11471,317,101,26003,137,13483537,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2616 : Span 2552 2616 := part018to2594.step [
  23,1723,32183,0,1774453,31,23,131,853,1061,29,0,0,3041,83,821,71,137,7,39341473,59,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2630 : Span 2552 2630 := part018to2616.step [
  23,0,0,11,6590869,173,2210447,2713,52067,1153,1019,2999,173,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2635 : Span 2552 2635 := part018to2630.step [
  53,634159,23,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2647 : Span 2552 2647 := part018to2635.step [
  9391,7,9041,11,0,6733,0,3387701,7,167,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2676 : Span 2552 2676 := part018to2647.step [
  868909,571,137,440753,29,3343631,0,4951,3833,23,24551,241,11,31,241,127,639679,271,13789,107,7537,2311,697603,0,
  211,26140187,199,461,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2686 : Span 2552 2686 := part018to2676.step [
  127,0,67,23,11,59,34171,59,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018to2698 : Span 2552 2698 := part018to2686.step [
  71,11,239,23,37,293,233,911413,1772341,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part018 : Span 2552 2703 := part018to2698.step [
  1543,0,30097,0,0] (by decide +kernel)

end Cut43295

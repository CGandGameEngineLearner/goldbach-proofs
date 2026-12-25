import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part055to8581 : Span 8574 8581 := (Span.start 8574).step [
  0,521,6301,57649,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8591 : Span 8574 8591 := part055to8581.step [
  0,587,0,22279,23747,2081,127,223,4958911,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8611 : Span 8574 8611 := part055to8591.step [
  521,389,1261427,1033,26153,101,137,0,5821,137,1901,195581,0,4241,29,1847,23,11,1873,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8617 : Span 8574 8617 := part055to8611.step [
  31,0,0,1303,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8629 : Span 8574 8629 := part055to8617.step [
  0,46853,4801,229,0,2888569,181,314357,0,11,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8653 : Span 8574 8653 := part055to8629.step [
  67,37,0,11,311,2879,0,5701,6478583,6547,31,4363927,29,0,31,114487,167,61,751,11,3102311,78163,41161,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8657 : Span 8574 8657 := part055to8653.step [
  0,0,2707,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8687 : Span 8574 8687 := part055to8657.step [
  25277173,1951,125141,132857,4321123,149,0,83,53719,2273,0,1031,4663,59,33168803,1093,229,229,229,5591,47,0,23833,47,
  47,173,11,269,12522701,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8694 : Span 8574 8694 := part055to8687.step [
  0,35018593,0,617,0,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8720 : Span 8574 8720 := part055to8694.step [
  3229,27734627,0,197,11,47,4919,293,31,229,381253,0,61,18481,0,19,643,47,36779,3461,4519139,11,771517,439,
  197,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8737 : Span 8574 8737 := part055to8720.step [
  67,0,3517,283,29,0,29,2069,21358439,64439,1489409,47,821,19,40253,5077,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055to8748 : Span 8574 8748 := part055to8737.step [
  419,9391,0,382621,0,32831,71,0,67,461,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part055 : Span 8574 8755 := part055to8748.step [
  0,0,182537,8867,179,229,0] (by decide +kernel)

end Cut43295

import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part000to12 : Span 3 12 := (Span.start 3).step [
  61,193,12983,0,11,23,10059337,79,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part000to29 : Span 3 29 := part000to12.step [
  773,229,20448409,8933,0,17609,29,524287,229,67,764273,227,631,911,19,3271,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part000to43 : Span 3 43 := part000to29.step [
  61,130051,5441,2027,0,2708821,401,2311,0,11,31,1567,3041,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part000to81 : Span 3 81 := part000to43.step [
  79,127,60129371,47,1867,9871,420941,46555559,23,7867,67,491,0,619,67,11,0,857,84576871,239,199,27372361,29,1439,
  0,4591,19,6577,677587,59,29,18917,4217,10613,199,173,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part000to92 : Span 3 92 := part000to81.step [
  71,1753,3203,293,0,59,137,4523,827,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part000to100 : Span 3 100 := part000to92.step [
  139,762053,0,137,135409,11,229,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part000to113 : Span 3 113 := part000to100.step [
  3917,37,23,0,630247,0,67,37,241463,947,19,67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part000to127 : Span 3 127 := part000to113.step [
  112577,8867,718357,0,6199,11,11,4363,13,761,19,227,2083,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part000 : Span 3 131 := part000to127.step [
  0,37,563,0] (by decide +kernel)

end Cut43295

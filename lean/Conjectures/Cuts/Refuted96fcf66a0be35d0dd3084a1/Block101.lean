import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part101to21497 : Span 21490 21497 := (Span.start 21490).step [
  31,37,0,643,28559,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21519 : Span 21490 21519 := part101to21497.step [
  0,871681,11,2371,127,67,61,0,0,6949,21368987,149,211,191657,167,4871,83,59,4398577,419,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21535 : Span 21490 21535 := part101to21519.step [
  0,0,54404939,149,167,839,0,24043,842323,47,4397,61,198641,11,27592373,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21555 : Span 21490 21555 := part101to21535.step [
  74551,821,830579,0,699863,11,53,409,1606889,29,223,79,0,7,127,503,8519491,2269,351413,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21570 : Span 21490 21570 := part101to21555.step [
  149,449,241,0,2383,47,19,0,521,1031,23,773,4519,677,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21583 : Span 21490 21583 := part101to21570.step [
  15787,0,31,23,0,127,47,11,171653,419,52843381,1471,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21591 : Span 21490 21591 := part101to21583.step [
  19,137,8191,0,11,31,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21607 : Span 21490 21607 := part101to21591.step [
  0,191,3408593,37,0,229,7877,11,383,127,71,53,4337,11623769,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21626 : Span 21490 21626 := part101to21607.step [
  139,11,1553,13309,29,229,59797,1031,0,23,5689,83,0,7,1667,119993,3559,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101to21644 : Span 21490 21644 := part101to21626.step [
  0,29363,37,31,0,137,281,5077,82591829,701,227,67,3259,31,128971,0,433,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part101 : Span 21490 21648 := part101to21644.step [
  1381,156677,1153,0] (by decide +kernel)

end Cut43295

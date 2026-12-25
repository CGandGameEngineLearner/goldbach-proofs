import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part024to3319 : Span 3307 3319 := (Span.start 3307).step [
  107,51193,19,131,593,36013,0,11057,0,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part024to3359 : Span 3307 3359 := part024to3319.step [
  131,8191,293,0,172297,67,499,80473,11,2459,239,233,131249,18253,44351,14593,173,1153,8581,179,144307,59,567779,24007,
  19,59,29,11,79,367,101,8025331,50929,43319,11,923953,59,7,1033,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part024to3368 : Span 3307 3368 := part024to3359.step [
  0,11,381413,0,11,1063,426287,25640309,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part024to3383 : Span 3307 3383 := part024to3368.step [
  877,21929,1871,0,79,4289,45433,144247,19181,229,59,127,596831,47,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part024to3405 : Span 3307 3405 := part024to3383.step [
  11,3557,11393,1021,67,167,47,11,1483,31,103,26214473,479,11,11,1933,281,0,44483,263,2279839,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part024to3427 : Span 3307 3427 := part024to3405.step [
  193,10133,11,83,0,1153,11,2177531,191,61,11,8629,823663,11,821,557,0,67,83,2064379,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part024to3437 : Span 3307 3437 := part024to3427.step [
  55694803,53,2711,0,0,697583,47,523,36587,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part024to3447 : Span 3307 3447 := part024to3437.step [
  0,29,29,19,7451,521,19559,0,19,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part024 : Span 3307 3451 := part024to3447.step [
  1789,0,83,0] (by decide +kernel)

end Cut43295

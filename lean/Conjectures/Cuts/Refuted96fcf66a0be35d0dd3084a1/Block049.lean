import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part049to7553 : Span 7545 7553 := (Span.start 7545).step [
  1061,67,419,0,53,59,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7575 : Span 7545 7575 := part049to7553.step [
  31,359,563,0,20543,11,37,736147,19489,31,7187,311,2819,349,0,49499,64483,139,251,63541,8839,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7583 : Span 7545 7583 := part049to7575.step [
  67,31,67,1193,0,23,271,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7594 : Span 7545 7594 := part049to7583.step [
  1627,107,15907,19,23737261,23,0,839,1543,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7603 : Span 7545 7603 := part049to7594.step [
  809,3353087,0,2939,223,0,1123,59,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7609 : Span 7545 7609 := part049to7603.step [
  0,7,0,79,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7616 : Span 7545 7616 := part049to7609.step [
  11,2389,229,61,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7625 : Span 7545 7625 := part049to7616.step [
  23,11,197,0,509,7040687,0,103,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7635 : Span 7545 7635 := part049to7625.step [
  467,2139461,23,137,1693,0,37,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7666 : Span 7545 7666 := part049to7635.step [
  0,853,293,14293,29,2843,32892617,549863,227,160687,1153,131,7,11,133723,307,53819,31,521,1823,16823,19,5801,252949,
  29,199,229,0,107,227,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7678 : Span 7545 7678 := part049to7666.step [
  0,5953,229,155569,79,821,47,79,4549,0,937,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049to7700 : Span 7545 7700 := part049to7678.step [
  503,163,1270111,67,101,733,31,179,0,131639,26003,127,414629,0,521,131,19,1265657,409,619,241,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part049 : Span 7545 7705 := part049to7700.step [
  3062821,0,37,173,0] (by decide +kernel)

end Cut43295

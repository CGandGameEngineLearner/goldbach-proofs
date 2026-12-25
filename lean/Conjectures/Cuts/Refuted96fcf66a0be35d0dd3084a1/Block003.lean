import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part003to466 : Span 455 466 := (Span.start 455).step [
  11,131,11,467,11,61,29,0,541,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003to471 : Span 455 471 := part003to466.step [
  461,37,0,941,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003to497 : Span 455 497 := part003to471.step [
  2099,2753,3005293,67,14821,2675467,115763,131149,74165053,2711,0,11903,143779,137,29,1473443,3770051,23,173,2753,23,29,26339,127,
  223,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003to511 : Span 455 511 := part003to497.step [
  150833,229,29,0,19,37,24309517,48733,299857,20543,23,176809,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003to516 : Span 455 516 := part003to511.step [
  0,0,3307,131,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003to542 : Span 455 542 := part003to516.step [
  389,16073,199,31,19,173,23,1987,7,197,47,8191,23,13,37,0,432589,60539,503,14051,107227,11,2273,0,
  2707,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003to551 : Span 455 551 := part003to542.step [
  107,386051,23,29,67,0,7,11783,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003to564 : Span 455 564 := part003to551.step [
  11743,0,149,163,307,137,2203,280129,2753,757,769,131,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003to575 : Span 455 575 := part003to564.step [
  6359,743,19,31,0,61,1511,6248399,379,57781,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part003 : Span 455 577 := part003to575.step [
  7,0] (by decide +kernel)

end Cut43295

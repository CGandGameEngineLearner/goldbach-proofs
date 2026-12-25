import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part004to590 : Span 577 590 := (Span.start 577).step [
  189743,7,127,0,347,47,397289,59,67,613,0,28738691,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004to611 : Span 577 611 := part004to590.step [
  1399,1039,5693,23,5261,139,0,13099,47,2699,127,37,5689,0,37,379,61,103,26903,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004to623 : Span 577 623 := part004to611.step [
  101,133733,463,173,461,0,769,352493,137,1997,2683,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004to640 : Span 577 640 := part004to623.step [
  11,19777,0,327647,5407,12889147,23,179,0,39863,881173,67,11173,37,75381671,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004to659 : Span 577 659 := part004to640.step [
  23,137,39953,421,5839,0,79,11,211,713927,359,281,137,2017,2617,23,129733,1789,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004to673 : Span 577 673 := part004to659.step [
  2591,0,13477,52733,31,59,0,29,137,67,125141,47,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004to682 : Span 577 682 := part004to673.step [
  827,19,0,222127,241,607,3947861,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004to701 : Span 577 701 := part004to682.step [
  233,20426513,101,0,4001,163,131,79801,107,467,137,3919717,59,0,19,33987973,4973,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004to713 : Span 577 713 := part004to701.step [
  28502833,29,86861,36013,0,83203,122501,151471,71,179,229,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part004 : Span 577 748 := part004to713.step [
  52859,108533,1187,11,2377,11,11,461,1045493,613,137,8291,131071,48197,11,103,9337,821,71,547,743,11,57527,491,
  19,907,11,0,37897,23,467,4373,7983631,0,0] (by decide +kernel)

end Cut43295

import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part019to2719 : Span 2703 2719 := (Span.start 2703).step [
  19,5101,2423,373,79,7669,0,587,29,8387,29423,72823,23,191,10909,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2733 : Span 2703 2733 := part019to2719.step [
  424889,0,83,1039,937,31,223,1412189,22695581,37,61,59,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2741 : Span 2703 2741 := part019to2733.step [
  126031,347,31,0,887,167,7,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2766 : Span 2703 2766 := part019to2741.step [
  0,991,3203,577,877,59,60103,0,55103,16421,59,251,769,59,11,729139,11,223,1153,48883,122219,367,79,9768091,
  0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2780 : Span 2703 2780 := part019to2766.step [
  61,19,0,7079,35353,149,3323,23,38753593,0,12323,23,433,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2806 : Span 2703 2806 := part019to2780.step [
  13099,3467,409,19,83,1693,233,79,6277,397759,241141,223,541,139,8191,1319,179,11,11,0,47,23389063,167,449,
  0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2812 : Span 2703 2812 := part019to2806.step [
  0,29,79,910787,19,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2821 : Span 2703 2821 := part019to2812.step [
  53479,0,743,0,15204947,971,369893,887,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2838 : Span 2703 2838 := part019to2821.step [
  0,13691,197,48991,0,563,19333,67,0,3121493,2969,236053,37,719,3691783,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2845 : Span 2703 2845 := part019to2838.step [
  97387,37,0,541,11,521,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019to2849 : Span 2703 2849 := part019to2845.step [
  0,197,67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part019 : Span 2703 2853 := part019to2849.step [
  47,29,0,0] (by decide +kernel)

end Cut43295

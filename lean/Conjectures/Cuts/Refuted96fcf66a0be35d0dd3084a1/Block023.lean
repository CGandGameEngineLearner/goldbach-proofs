import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part023to3218 : Span 3199 3218 := (Span.start 3199).step [
  11,23,307,139,10404841,127,0,0,577,1061,418709,4013369,36360199,13841,11,47293,29,2879,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023to3226 : Span 3199 3226 := part023to3218.step [
  29,11,24049,67,0,47,419,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023to3232 : Span 3199 3232 := part023to3226.step [
  0,0,37,150697,139,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023to3238 : Span 3199 3238 := part023to3232.step [
  367,757,0,173617,281227,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023to3248 : Span 3199 3248 := part023to3238.step [
  197,2213,271,223,23,59,192121,1307,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023to3255 : Span 3199 3255 := part023to3248.step [
  479023,30881,37,107,0,773,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023to3259 : Span 3199 3259 := part023to3255.step [
  839327,107,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023to3279 : Span 3199 3279 := part023to3259.step [
  11,11,751,133033,944579,16103,154753,37,127,47,941,47,29,0,150203,67,3667231,23,2621,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023to3295 : Span 3199 3295 := part023to3279.step [
  7127,0,23,137,101,7,29,2297,11,109367,491,31,23,127,414641,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part023 : Span 3199 3307 := part023to3295.step [
  6763,1531,101,4639,29,0,0,419,809,57373,137,0] (by decide +kernel)

end Cut43295

import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part014to1984 : Span 1979 1984 := (Span.start 1979).step [
  23,0,0,24821,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part014to1998 : Span 1979 1998 := part014to1984.step [
  4931,12690151,14269483,787,5573,53,59,3209,19,0,0,83,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part014to2010 : Span 1979 2010 := part014to1998.step [
  239,863,7,0,0,179,127,229,27683917,401,187669,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part014to2023 : Span 1979 2023 := part014to2010.step [
  1951,883,14303,327983,5834167,131,167,11,11,167,0,491,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part014to2043 : Span 1979 2043 := part014to2023.step [
  16547,523,4050751,179,83,2048569,433,10267,7,0,488897,131267,83,7,229,11,29,307,971,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part014to2059 : Span 1979 2059 := part014to2043.step [
  297151,1377293,37,10420723,11,367,5791,1871,67,0,131,25673,131,919,1583,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part014to2068 : Span 1979 2068 := part014to2059.step [
  0,0,11,29,271,15607,937,223,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part014to2089 : Span 1979 2089 := part014to2068.step [
  79,137,84179,1307,0,334427,170953,0,11,883,5611553,773,37,1259,241,67,59,29,179,991,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part014 : Span 1979 2105 := part014to2089.step [
  15319,107,7,9697,31,71,0,0,4013,11,5014783,3457,61512149,83,3643,0] (by decide +kernel)

end Cut43295

import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part021to2923 : Span 2915 2923 := (Span.start 2915).step [
  1877,0,197,4651,23,191,1951,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part021to2939 : Span 2915 2939 := part021to2923.step [
  41765047,0,23,107,53,5323,313,547,7,20804947,449,29,43963519,281,347,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part021to2959 : Span 2915 2959 := part021to2939.step [
  13513,547,0,19,8887,3461,2677,19,137,6343,23,317,13897661,5483,9413,103,47,977,1163,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part021to2963 : Span 2915 2963 := part021to2959.step [
  0,79,58743851,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part021to2979 : Span 2915 2979 := part021to2963.step [
  0,56113,4759,13457,19,199,229,29,0,269,229,56767,23,83,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part021to2989 : Span 2915 2989 := part021to2979.step [
  112087,379,71,173,59453,11,281,0,379,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part021to3011 : Span 2915 3011 := part021to2989.step [
  5701,11,307,19,3823,433,57295577,347,2273,11,139,19,509,3001,0,188179,0,11,42391,3389,130579,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part021to3029 : Span 2915 3029 := part021to3011.step [
  1734973,521,107,0,307,37,80279,239,11,761,5717,149,313,1493,0,9209,313,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part021 : Span 2915 3037 := part021to3029.step [
  8147,23189,0,373,103,29,15887,0] (by decide +kernel)

end Cut43295

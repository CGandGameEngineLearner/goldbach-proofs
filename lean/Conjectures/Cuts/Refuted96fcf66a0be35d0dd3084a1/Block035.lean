import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part035to5129 : Span 5117 5129 := (Span.start 5117).step [
  23,137,1423,239,11,37,93683,0,47,907,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035to5139 : Span 5117 5139 := part035to5129.step [
  4799,23,67,991,887,1303,31,0,5801899,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035to5143 : Span 5117 5143 := part035to5139.step [
  7283,0,55711,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035to5170 : Span 5117 5170 := part035to5143.step [
  79,834007,467,433,29,23,21322729,5685557,7,5261,71,70121,8191,7,47297,797,103,31,0,293,7,233,15121,71,
  1833457,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035to5215 : Span 5117 5215 := part035to5170.step [
  29,971,37,11,71,521,2437,137,16901,9241,127,83,37,3469019,2333,67,11455669,0,1223,11,131071,47441,1741,19919,
  107,55441,127,433,107,7,103,21997,23,19,19,11,29,33291197,29,53,3724393,58631,20873,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035to5227 : Span 5117 5227 := part035to5215.step [
  13417,199,0,47,68825473,0,101,93187,3769,709769,33337519,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035to5243 : Span 5117 5243 := part035to5227.step [
  9511,7,179,677,47,67,137,11,19,1723,0,11,0,37,179,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035to5258 : Span 5117 5258 := part035to5243.step [
  0,59,13472497,14855219,761,0,80251,47,37,202127,71,643,229,68099,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035to5276 : Span 5117 5276 := part035to5258.step [
  47,17299,23,0,443,1361,907,197,23,233,0,79,23,2203,131,14046499,67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part035 : Span 5117 5279 := part035to5276.step [
  0,11,0] (by decide +kernel)

end Cut43295

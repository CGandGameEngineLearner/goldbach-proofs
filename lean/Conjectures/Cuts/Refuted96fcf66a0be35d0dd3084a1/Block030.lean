import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part030to4304 : Span 4298 4304 := (Span.start 4298).step [
  11,7,0,0,38447,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part030to4319 : Span 4298 4319 := part030to4304.step [
  7,6151,273271,47,37,4999,1439,0,28081,6977,23,0,23,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part030to4329 : Span 4298 4329 := part030to4319.step [
  0,1493,67,0,7,137,211,431,1257517,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part030to4355 : Span 4298 4355 := part030to4329.step [
  29,0,367,119311,11279,14593,29,439,2393,119027,11,38449,173,773,937,154669,3967,15277,0,12437,61,263,53,11,
  3361,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part030to4363 : Span 4298 4363 := part030to4355.step [
  2447,677,11,11,557,0,25409,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part030to4393 : Span 4298 4393 := part030to4363.step [
  24943,53,271,499,179,0,23,47,23,12007,82279,223,944579,31,67,3929,249721,79,587,101,855607,29,2111,461,
  691,1783,15139,26981,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part030to4403 : Span 4298 4403 := part030to4393.step [
  741913,0,0,101,79,349,67,83,719,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part030to4445 : Span 4298 4445 := part030to4403.step [
  11,14827,29,0,23,23,67,0,9811,31,179,401,1823,11,127189,7,137,233,229,22637,3067,293,431,223,
  174737,65101,15451,19,398219,199,199,67,31,7,83,191,31,53,29,163,116099,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part030 : Span 4298 4447 := part030to4445.step [
  3491,0] (by decide +kernel)

end Cut43295

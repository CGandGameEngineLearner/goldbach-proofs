import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part025to3463 : Span 3451 3463 := (Span.start 3451).step [
  23,0,241,158017,39161,137,11,53,911,19,79,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025to3473 : Span 3451 3473 := part025to3463.step [
  0,1733,0,65257,23189,11,0,29,4783,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025to3488 : Span 3451 3488 := part025to3473.step [
  877,191,0,691,79,9203,67,11,199,167,11,4139,919,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025to3505 : Span 3451 3505 := part025to3488.step [
  8191,3169,4169621,23,7759,97879,0,7741,9730727,249911,467,11,0,47,18947,149,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025to3517 : Span 3451 3517 := part025to3505.step [
  3560477,23982113,0,173713,625133,31,7607,0,167,23,35099,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025to3523 : Span 3451 3523 := part025to3517.step [
  11,11,83,0,1852013,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025to3537 : Span 3451 3537 := part025to3523.step [
  0,85199,23,409,11,3617,33647,0,7,229583,131,2237,189599,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025to3553 : Span 3451 3553 := part025to3537.step [
  139,4930151,67,37,0,23857189,167,607,1123,11,239,0,47,359,359,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025to3562 : Span 3451 3562 := part025to3553.step [
  8753,1153,2939,307,0,617,179,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part025 : Span 3451 3575 := part025to3562.step [
  3967,137,26387,521,139,8861,8231,67,7853,0,15107,1061,0] (by decide +kernel)

end Cut43295

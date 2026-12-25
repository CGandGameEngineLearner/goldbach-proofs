import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part036to5285 : Span 5279 5285 := (Span.start 5279).step [
  467,33134131,547,0,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part036to5303 : Span 5279 5303 := part036to5285.step [
  12203,179,103,29678713,333691,1031,0,0,10333,67,53,4292251,601259,2837,28933,197,5507,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part036to5323 : Span 5279 5323 := part036to5303.step [
  59,64007,149,1301,883,47,383,3673,52609097,7,521,79,931883,0,67,11,139,197,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part036to5336 : Span 5279 5336 := part036to5323.step [
  3167,18371,79,0,131,11,3539,19,1663,21433,0,307,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part036to5359 : Span 5279 5359 := part036to5336.step [
  31,357661,4840127,10228487,0,1019,144139,31,821,2377,23,36497,29,0,7277549,23,11,126691,181,281,1087,1031,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part036to5377 : Span 5279 5377 := part036to5359.step [
  271,739,0,23,1963679,167,35363,29,37,463,0,139,126143,19,1351991,79,1187,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part036to5389 : Span 5279 5389 := part036to5377.step [
  11,2467,215261,8191,8779,173,23,0,506479,1213,67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part036to5393 : Span 5279 5393 := part036to5389.step [
  233,0,59,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part036 : Span 5279 5413 := part036to5393.step [
  4903,2129,23,3637,101,11,37,877,181,251,3140701,23899,0,23,83,11,709,0,59,0] (by decide +kernel)

end Cut43295

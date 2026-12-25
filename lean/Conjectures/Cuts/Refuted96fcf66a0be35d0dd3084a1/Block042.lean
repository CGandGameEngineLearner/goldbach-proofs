import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part042to6374 : Span 6365 6374 := (Span.start 6365).step [
  29,61,66416921,0,1471,0,28219,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6400 : Span 6365 6400 := part042to6374.step [
  29,8087,0,172561,31,29,7,11,2287,311,127,47,33975937,7,863,67,8537,3163,37,47,3229,3341501,29,311,
  137,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6418 : Span 6365 6418 := part042to6400.step [
  17994271,0,47,49003,2385199,599,0,11,349,515231,4561,2459,47,12889559,7741,61,13043,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6439 : Span 6365 6439 := part042to6418.step [
  11,172561,19,0,17602309,0,746231,7,11,0,127,3561907,1069,1150739,2887,661,307,271,794641,19,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6449 : Span 6365 6449 := part042to6439.step [
  0,2153,1471,131,1141351,13789,66541,47,16729,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6465 : Span 6365 6465 := part042to6449.step [
  11,23887,79,7,0,1488427,59,19,1039,47,7,31,53,23,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6469 : Span 6365 6469 := part042to6465.step [
  0,29,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6491 : Span 6365 6491 := part042to6469.step [
  911,35797,163,53,199,9067,111949,239,0,229,0,8521,72763,14633,0,1871,2675129,97,11,1212811,11047,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6503 : Span 6365 6503 := part042to6491.step [
  47,71,23371,3167771,131,103,114193,2237,0,79,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6514 : Span 6365 6514 := part042to6503.step [
  12743,191969,29,19,1622591,42179,114319,23,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042to6541 : Span 6365 6541 := part042to6514.step [
  139,149,311,240503,89501,0,1867,164837,131,19891,31,1495261,37,1637,11,73312511,47,81710677,47,71,185477,2297,31,11,
  0,229,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part042 : Span 6365 6553 := part042to6541.step [
  0,47,11,0,367,61,191,149,11,4001,131,0] (by decide +kernel)

end Cut43295

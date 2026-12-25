import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part041to6206 : Span 6193 6206 := (Span.start 6193).step [
  191,39177377,29,23857,3085499,229,0,620003,107,0,107,2269,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6233 : Span 6193 6233 := part041to6206.step [
  1901,239,409,17542037,31,0,7,0,47,165103,11,11,239,167,3659,691,39323,139,131,59,619,1843487,167329,10267,
  419,4493,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6238 : Span 6193 6238 := part041to6233.step [
  370631,0,31,743,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6243 : Span 6193 6243 := part041to6238.step [
  11,11,0,78979,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6253 : Span 6193 6253 := part041to6243.step [
  5988139,7643,137,11,367,0,23,23,71,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6268 : Span 6193 6268 := part041to6253.step [
  47,0,607,11,135283,29,23,11,0,349,37,199,79,1031,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6280 : Span 6193 6280 := part041to6268.step [
  8191,0,23,0,0,21673,967,557,27191,197,31,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6290 : Span 6193 6290 := part041to6280.step [
  1627,83,0,139,21521,193,83,11,176227,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6300 : Span 6193 6300 := part041to6290.step [
  1451,11903,86927,0,0,421,89041,61,433,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6328 : Span 6193 6328 := part041to6300.step [
  23,1171,0,7,1487,0,23,31321,293,971,96737,101,19,23,29,0,11,229,347,131,37,59,24793,40543,
  53,4957,99409,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6343 : Span 6193 6343 := part041to6328.step [
  47,37,409,0,5087,19,449,461,103,0,53881,19,11,67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041to6359 : Span 6193 6359 := part041to6343.step [
  0,12451,739111,4057,127,4729,107923,137,0,1174247,487,137,19,23,74831,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part041 : Span 6193 6365 := part041to6359.step [
  126541,31,3834577,3467,1033,0] (by decide +kernel)

end Cut43295

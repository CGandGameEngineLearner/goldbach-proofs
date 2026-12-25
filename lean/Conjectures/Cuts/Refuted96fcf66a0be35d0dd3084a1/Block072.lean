import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part072to12252 : Span 12245 12252 := (Span.start 12245).step [
  8641,229,986477,0,6553,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12263 : Span 12245 12263 := part072to12252.step [
  29,18461,173,739,0,0,409,179951,647,26557,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12295 : Span 12245 12295 := part072to12263.step [
  67,1034069,6719,211,67,2137,61,47,0,4999,19,47,1031,29,47,229,31,11,23,67,1381,56821493,23,79,
  23,4787,0,139,7465603,1049,67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12313 : Span 12245 12313 := part072to12295.step [
  48871,31,210481,53,53,107,67,0,11,170873,11,23,2297,1523,0,93553,84309847,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12319 : Span 12245 12319 := part072to12313.step [
  17359,19,0,4518881,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12347 : Span 12245 12347 := part072to12319.step [
  479,66179,16768343,5039,163,0,359,102253,271,11,467,841349,67,19,22651,1058147,31,37,0,6553,47,4057,6715297,37,
  8737,47,71,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12360 : Span 12245 12360 := part072to12347.step [
  617,163,0,523,181,53,29,0,11,7,389,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12377 : Span 12245 12377 := part072to12360.step [
  31,0,35771,139,79,0,281,4903,709,67,229,127,8093,6078029,0,13399,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12396 : Span 12245 12396 := part072to12377.step [
  7537,27116339,260791,62057,19,0,131,107,239,0,19,6029131,2441,19913,83,1249,211,1599131,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12407 : Span 12245 12407 := part072to12396.step [
  0,139,52903,7,29,1702061,251,6312937,11113,19,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12425 : Span 12245 12425 := part072to12407.step [
  10273,19,37,0,173,11,241,67,0,29,11,1741,0,167,69691,67,12601,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12434 : Span 12245 12434 := part072to12425.step [
  557,0,2789,0,29,23,379,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072to12441 : Span 12245 12441 := part072to12434.step [
  1296101,0,11,19867,0,59,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part072 : Span 12245 12443 := part072to12441.step [
  0,0] (by decide +kernel)

end Cut43295

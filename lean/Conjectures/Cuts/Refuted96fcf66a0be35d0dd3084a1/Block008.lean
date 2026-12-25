import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part008to1203 : Span 1195 1203 := (Span.start 1195).step [
  709,409,23,5683,821,0,1033,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1236 : Span 1195 1236 := part008to1203.step [
  19,1007129,557,11,1510121,383,1704499,1329287,23,131,131,269,199,877,5934991,0,251,2671,47,577,179,2543,53,13744583,
  431,30119,0,29,1117,83,47,149,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1253 : Span 1195 1253 := part008to1236.step [
  11,269,421,23,4517,0,59,0,7,193,11,30091,1519261,29,181,1063,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1260 : Span 1195 1260 := part008to1253.step [
  0,0,59,31,11,59,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1270 : Span 1195 1270 := part008to1260.step [
  103,0,2087,229,179,199,22039,0,7,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1278 : Span 1195 1278 := part008to1270.step [
  51263,55949,0,179,10501,349,439,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1283 : Span 1195 1283 := part008to1278.step [
  223,0,7,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1298 : Span 1195 1298 := part008to1283.step [
  23,137,0,1447,0,1039,61,6263,67,23,6791,67,0,787,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1303 : Span 1195 1303 := part008to1298.step [
  0,61,827987,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008to1310 : Span 1195 1310 := part008to1303.step [
  0,0,470957,3739,686891,599,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part008 : Span 1195 1321 := part008to1310.step [
  59,65442721,69239,0,23,6247,46332709,4397,11,23,0] (by decide +kernel)

end Cut43295

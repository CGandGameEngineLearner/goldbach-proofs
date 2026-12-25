import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part052to8078 : Span 8065 8078 := (Span.start 8065).step [
  47,0,19,47,11,7,0,421,29,433,1493,4651,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8087 : Span 8065 8087 := part052to8078.step [
  0,8269,61,919,0,127,6539801,13109,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8097 : Span 8065 8097 := part052to8087.step [
  29,13008917,577,37,0,1867,241,0,1747951,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8113 : Span 8065 8113 := part052to8097.step [
  11,1231,701,23,67,83,137,0,29,5172383,0,47,3449,13613,179,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8122 : Span 8065 8122 := part052to8113.step [
  403363,0,233,8513,47,47,31,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8133 : Span 8065 8133 := part052to8122.step [
  839,0,79,137,11,1195171,25603973,2111,293,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8149 : Span 8065 8149 := part052to8133.step [
  83,67,31,21859,11,719,127,33331,922261,10067,226657,7,431,0,181,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8164 : Span 8065 8164 := part052to8149.step [
  521,83,521,83,0,0,41513,11,11,1399,1187,223,59697073,1499,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8177 : Span 8065 8177 := part052to8164.step [
  23,0,61,0,127,3643,269,1427,23,31699,211,8081,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052to8181 : Span 8065 8181 := part052to8177.step [
  0,0,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part052 : Span 8065 8185 := part052to8181.step [
  23,0,0,0] (by decide +kernel)

end Cut43295

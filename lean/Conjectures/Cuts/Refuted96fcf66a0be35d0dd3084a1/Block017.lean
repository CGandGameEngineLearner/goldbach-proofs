import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part017to2372 : Span 2363 2372 := (Span.start 2363).step [
  1531,0,20627,30389,23,79,2741,22189,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2381 : Span 2363 2381 := part017to2372.step [
  488353,0,71,0,27259,71,19,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2391 : Span 2363 2391 := part017to2381.step [
  23,227,0,6007,0,22637,271,34303,991,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2419 : Span 2363 2419 := part017to2391.step [
  103,264263,0,3614477,349,19,91591,131,139,107,10139,6047,31,467,197,19,67,59611,1061,0,79,149,79,2797,
  127,194479,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2423 : Span 2363 2423 := part017to2419.step [
  15817,0,28933,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2440 : Span 2363 2440 := part017to2423.step [
  0,19,16193,233,127,229,83,0,131071,101,1244611,379,1481,467,433,40637,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2469 : Span 2363 2469 := part017to2440.step [
  0,37,479881,11,31,23,37,139,11,83,1049,263,29,1973,67,8946893,31,23,1621,29,37,37,71,0,
  23,19853,11,170887,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2498 : Span 2363 2498 := part017to2469.step [
  79,1296749,0,37,37,23,0,11,137,11,7181609,0,441841,83,29,189389,6547,419,59,47,389,29,473353,17359,
  239,465809,41351,91823,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2521 : Span 2363 2521 := part017to2498.step [
  163,51047,29,29,4036537,0,0,79,11,229,59,15661,229,223,71,127,19,8305769,79,11,37,2917,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2529 : Span 2363 2529 := part017to2521.step [
  12351041,0,31,1109,29,7537,8233,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017to2543 : Span 2363 2543 := part017to2529.step [
  523,33937,0,67,37,653,6781,22116187,3313,11,0,0,137,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part017 : Span 2363 2552 := part017to2543.step [
  22447,199,0,29,64033,248401,61,67,0] (by decide +kernel)

end Cut43295

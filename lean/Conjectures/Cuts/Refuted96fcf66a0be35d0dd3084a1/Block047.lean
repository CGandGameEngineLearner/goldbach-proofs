import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part047to7229 : Span 7213 7229 := (Span.start 7213).step [
  239,8273,137,367219,127,297683,5130253,1039,19,0,172969,72647,4643,44041,2351,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7239 : Span 7213 7239 := part047to7229.step [
  61,131071,137,2311,17740409,67,4591,0,9257,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7247 : Span 7213 7247 := part047to7239.step [
  0,59,131,19,359,0,1789,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7257 : Span 7213 7257 := part047to7247.step [
  29,47,37,479,7,23,0,0,107,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7270 : Span 7213 7270 := part047to7257.step [
  23,0,5869,1063,43067,19,31,191,0,127,389,1579,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7279 : Span 7213 7279 := part047to7270.step [
  0,0,467,911,491537,85469,233,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7292 : Span 7213 7292 := part047to7279.step [
  547,31,139,139,0,67,2200031,47,271,83,1327,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7305 : Span 7213 7305 := part047to7292.step [
  7,223,422987,839,0,4567,5953,443,33331,137,239,24889,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7328 : Span 7213 7328 := part047to7305.step [
  0,439,15559,12703,3659,0,0,19203389,883,7933,991,47,563,11,31,5689,71,28181,234979,29,23413051,1307,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047to7339 : Span 7213 7339 := part047to7328.step [
  4871,137,479,29,78517,3449,223,791387,0,223,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part047 : Span 7213 7345 := part047to7339.step [
  67,10847,12721,269,11,0] (by decide +kernel)

end Cut43295

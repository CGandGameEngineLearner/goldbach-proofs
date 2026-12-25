import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part054to8414 : Span 8399 8414 := (Span.start 8399).step [
  0,103,10837,937,0,29,7,433,0,59,107,1223,16364137,809,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8423 : Span 8399 8423 := part054to8414.step [
  23,0,29,0,37,11,1091,163,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8429 : Span 8399 8429 := part054to8423.step [
  37,0,199,19,2201431,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8444 : Span 8399 8444 := part054to8429.step [
  11,83,1979,1423,49577513,239,178903,0,5939,5903,16553,6257,0,2480281,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8457 : Span 8399 8457 := part054to8444.step [
  19,7,58661,0,5441,0,8231,7541,7241459,0,67,101,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8461 : Span 8399 8461 := part054to8457.step [
  11,0,25700033,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8487 : Span 8399 8487 := part054to8461.step [
  0,293,862423,190339,0,347,5278303,79,83,6637,2659,11,4666931,355847,719,2069,0,23,1061,359,3971027,47,32669171,29,
  0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8503 : Span 8399 8503 := part054to8487.step [
  16453,13633,19,11083,0,41161,167,1278209,47,18541,0,53,19,179,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8509 : Span 8399 8509 := part054to8503.step [
  367,23057,32321,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8533 : Span 8399 8533 := part054to8509.step [
  431,4967,17239,11,431,2039,23,61,179,11,0,808739,37,4440031,23410099,67,0,59,19,197,907,79,31,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8538 : Span 8399 8538 := part054to8533.step [
  7703,11839,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8549 : Span 8399 8549 := part054to8538.step [
  0,11,36441469,103,313,47,34949,37,23,26042267,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054to8571 : Span 8399 8571 := part054to8549.step [
  433,491,709,107,137,67,23,227,0,50951,11,3677,0,2377,11351,181,0,37,11,281,199,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part054 : Span 8399 8574 := part054to8571.step [
  739,914293,0] (by decide +kernel)

end Cut43295

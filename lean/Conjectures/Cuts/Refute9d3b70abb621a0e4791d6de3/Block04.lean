import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Verifier

namespace Sum37581

set_option maxHeartbeats 12000000 in
def part04to1277 : Span 1127 1277 := (Span.start 1127).step [
  4,17,4,7408147,4,4,4,1,433,8,4,17,4,4,1,4,4,4,4,1,10,4,1,17,8723321,
  5,4,10,4,17,4,4,16,8,4,4,5153,4,257,41,17,4,4,4,16,5,257,17,41,4,
  1,1,4,14177,6,2,10,4993,4,97,17,4,17,4,4,5,89,10,8,4,28,5,6,6,577,
  4,41,4,41,4,41,4,10,41,4,1697,1,307,10,10,5,4,5,4,16,4,14,5,16,4,
  4,1,1,257,16,4,4,939713,4,4049,4,4,4,6,4,1,41,1,20129,4,148,4,4,1,4,
  4,4,4,6,4,1,4,1049,5,4481,4,41,4,2,4,136,809,1,4,16,2,4,10,2,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part04to1306 : Span 1127 1306 := part04to1277.step [
  1,6,10,5,6,2,2,17,167873,4,41,5,8,22,16,5,1,43,1303,2,4,6,5,16,1,
  10,4,4,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part04to1327 : Span 1127 1327 := part04to1306.step [
  1,2,2,17,41,10,5,4,10,5,2,1,59,97,2689,4,6,4,4,6,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part04to1361 : Span 1127 1361 := part04to1327.step [
  4,5,14,2,6,4,8,12,4657,32401,16,4,4,4,4,16,61,14081,5,77801,17,4,4,4,2,
  4,41,1,10,101921,1,10,4,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part04to1406 : Span 1127 1406 := part04to1361.step [
  6,1,2,4,4,83,872369,5,4,5,577,1,1,4,6,4,4,4,4,2,16,70019,6,5,4,
  10,4,1,22,151,4,1289,28,2,10,4,8,14009,4,4,1,6,41,4,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part04to1439 : Span 1127 1439 := part04to1406.step [
  4,12,6,12,5,2,5,17,4,4,17,2,4,106,6,8,4,499,17,6,4,2,4,4,16,
  4,17,2,1,16,1,1,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part04 : Span 1127 1457 := part04to1439.step [
  281,4,1,1,10,1,17,16,4,6,17569,6,1753,5,4,34,4,2] (by decide +kernel)

end Sum37581

import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Verifier

namespace Sum37581

set_option maxHeartbeats 12000000 in
def part01to222 : Span 171 222 := (Span.start 171).step [
  4,8,1,8,41,6,1,12,17,4,6,3929,16,5,4,4,6,1,10,4,2,431801,4,4,4,
  22,1,4,4,2,34,13,4,17,2,4,4,4,10,4,16,4513,1,89,4,17,6,4,4,6,
  2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part01to252 : Span 171 252 := part01to222.step [
  10,4,4,16,2,17,4,4,2,16,43969,433,4,5,1,1,4,5,719377,4,223,28,41,4,6,
  17,4,1,1,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part01to275 : Span 171 275 := part01to252.step [
  10,12,10,2,17,17,22,4,4,17,2,4760201,10529,953,4,5,12,1,24001,46,5,4,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part01to301 : Span 171 301 := part01to275.step [
  6,17,4,4,4,4,6,1,2,6,10,4,4,4,5,17,257,4,1,4,2,2,4,1,34,
  2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part01to377 : Span 171 377 := part01to301.step [
  1,6,7537,5,4,4,4,4,1,16,89,4,4,1,10,1,1,137,6,5,1,4,4,4,4,
  307,4,5,70,5,6,1,4,11,4,4,8,4,2,5,4,1,22,5,2657,1,1499,8,4,16,
  10,6,2,1,5,563041,4,1129,113,4,4,10,25309,2,193,4,1667,12,4,10,4,4,94,41,17,
  2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part01 : Span 171 407 := part01to377.step [
  8,1,10,4,4,5,8699,2,4,4,4,4,1,4,12,4,1,1,17,4,4,10,2,6,6,
  4,6,17,10,2] (by decide +kernel)

end Sum37581

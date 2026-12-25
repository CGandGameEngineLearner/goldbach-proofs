import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Verifier

namespace Sum37581

set_option maxHeartbeats 12000000 in
def part00to35 : Span 1 35 := (Span.start 1).step [
  0,0,11,123953,1,43,4,2,4,13,59,1,1,4,5,241,5,4,10,1678889,4,6,12,2,6,
  4,257,1,1,89,16,5,1,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part00to61 : Span 1 61 := part00to35.step [
  5,4,10,9473,17,17,17,4,4177,1,17,11,9257,5,4,1,17,2,1,4,41,4,1,8,2,
  2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part00to71 : Span 1 71 := part00to61.step [
  4,2,10,5,577,6,4,2,1,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part00to116 : Span 1 116 := part00to71.step [
  6,5,17,4,5260529,10,1,4,1744993,5,72251,6,2,929,2,80153,5,5,17,17,10,12,6,89,61,
  257,5,4,4,113,1,17,4,5,4,1,1856147,2,10,6,4,4,8,10,2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part00to167 : Span 1 167 := part00to116.step [
  8,10,2099,2,5,2,1,6,16,6,1,10,17,4,4,6,17,10,4,4,257,17,12,4,4,
  1,36,56629,5,8,4707841,4,17,1,5,4,10,14489,4,41,4,1,4,1433,5,12,2,11,6,17,
  2] (by decide +kernel)

set_option maxHeartbeats 12000000 in
def part00 : Span 1 171 := part00to167.step [
  59,4,4,2] (by decide +kernel)

end Sum37581

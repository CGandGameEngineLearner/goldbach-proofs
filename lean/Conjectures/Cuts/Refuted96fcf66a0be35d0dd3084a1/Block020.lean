import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part020to2859 : Span 2853 2859 := (Span.start 2853).step [
  127,0,59,11,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part020to2863 : Span 2853 2863 := part020to2859.step [
  0,23,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part020to2870 : Span 2853 2870 := part020to2863.step [
  11,101,19,0,1543,2161,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part020to2883 : Span 2853 2883 := part020to2870.step [
  10871507,4357,0,19,23,14779,599,951479,11,1601,229,233923,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part020to2893 : Span 2853 2893 := part020to2883.step [
  12757,32916439,245071,0,1291,11,192781,769,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part020to2902 : Span 2853 2902 := part020to2893.step [
  131,367,71,2465891,229,1319,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part020to2905 : Span 2853 2905 := part020to2902.step [
  0,179,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part020 : Span 2853 2915 := part020to2905.step [
  1342753,101,191,41051,23,3929,659,0,621301,0] (by decide +kernel)

end Cut43295

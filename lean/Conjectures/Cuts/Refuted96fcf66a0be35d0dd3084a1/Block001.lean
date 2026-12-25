import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part001to137 : Span 131 137 := (Span.start 131).step [
  26387,617,223,19,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part001to159 : Span 131 159 := part001to137.step [
  83,19,11,29,107,39869,0,59,599,769751,31,1151,0,5309,0,23,11447,659,269,127,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part001to202 : Span 131 202 := part001to159.step [
  31,31,167,2877283,29,7,14969,7069,593,127,6971,587,0,37,241,283,0,59,11,11,10891,23,67,109267,
  37,59,263,83,127,7,751,191747,107,137,1123,11,13681,121721,0,433,114577,147083,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part001to205 : Span 131 205 := part001to202.step [
  0,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part001to220 : Span 131 220 := part001to205.step [
  29,293,2801,83,0,59,137,8887,15101,431,11,349,45677,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part001to226 : Span 131 226 := part001to220.step [
  5717,6133,0,179,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part001to236 : Span 131 236 := part001to226.step [
  11527,557,764081,167,51899,92641,0,137,421,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part001to263 : Span 131 263 := part001to236.step [
  1091,11,5849,139,83,191299,0,523,137,501197,61,405749,23161891,0,53,53609,1109,78929,137,83,1087,11,27197,379,
  39829,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part001 : Span 131 265 := part001to263.step [
  79,0] (by decide +kernel)

end Cut43295

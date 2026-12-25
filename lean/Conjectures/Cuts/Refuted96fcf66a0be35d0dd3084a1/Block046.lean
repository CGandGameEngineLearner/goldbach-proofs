import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part046to7091 : Span 7075 7091 := (Span.start 7075).step [
  59,137,79,11,46856591,11,4217,23,6299,0,13499,61,0,479,6553,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7099 : Span 7075 7099 := part046to7091.step [
  859,191,47711,0,3691,31,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7107 : Span 7075 7107 := part046to7099.step [
  1499,11917849,499,37,1847,0,31802339,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7115 : Span 7075 7115 := part046to7107.step [
  0,191,0,2797,8268763,31,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7136 : Span 7075 7136 := part046to7115.step [
  379,229,23,311,0,19,67,643,37,1579,0,11,0,408719,11,5791,127,31,23,769,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7145 : Span 7075 7145 := part046to7136.step [
  1440233,461,0,137,11,23,269,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7172 : Span 7075 7172 := part046to7145.step [
  2011,36473867,23,19,137,2377,859,37,606247,53,4292921,37,113921,137,17521109,23,191,0,23,102251,0,9041,11,10038907,
  11,7,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7185 : Span 7075 7185 := part046to7172.step [
  0,32261,37,229,586361,11,29,7,0,22655401,83,5518109,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7195 : Span 7075 7195 := part046to7185.step [
  19,0,23,79,11,149,11,137,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7201 : Span 7075 7201 := part046to7195.step [
  0,15391,11,53,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046to7209 : Span 7075 7209 := part046to7201.step [
  0,0,129527,1637,173,79,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part046 : Span 7075 7213 := part046to7209.step [
  49459,68760007,463,0] (by decide +kernel)

end Cut43295

import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part011to1675 : Span 1663 1675 := (Span.start 1663).step [
  479,229,107,67,643,3463541,0,29,47,919,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part011to1689 : Span 1663 1689 := part011to1675.step [
  367,61,0,11,0,223,2539,23,59,359,0,61,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part011to1715 : Span 1663 1715 := part011to1689.step [
  1493963,83219,31,59471,79,179,6392461,127,479,1283,11,281,29,0,97170701,8696137,362969,26676421,419,191,72221,191,19,7,
  439,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part011to1723 : Span 1663 1723 := part011to1715.step [
  411577,7451,30893,11,0,1117,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part011to1733 : Span 1663 1733 := part011to1723.step [
  0,29,29,1123,127,63294311,11,11,197,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part011to1749 : Span 1663 1749 := part011to1733.step [
  10143401,0,2293,127,59,42491,11,178247,271,251,35699533,227,173191,11,367,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part011to1753 : Span 1663 1753 := part011to1749.step [
  0,11880251,36637,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part011 : Span 1663 1765 := part011to1753.step [
  29,659,107,11,10024939,0,137,54503,6971,29,31179737,0] (by decide +kernel)

end Cut43295

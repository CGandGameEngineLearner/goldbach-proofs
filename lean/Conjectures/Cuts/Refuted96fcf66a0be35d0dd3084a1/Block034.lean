import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part034to4975 : Span 4965 4975 := (Span.start 4965).step [
  37,23,11,29,5701,523,0,5307661,2372023,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034to4983 : Span 4965 4983 := part034to4975.step [
  1483,2843,14976001,47,86137,0,82141,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034to4999 : Span 4965 4999 := part034to4983.step [
  191,33479,691,1187,107,163,0,293,0,37,0,6301,941461,11,1080787,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034to5015 : Span 4965 5015 := part034to4999.step [
  4877,0,317,3023,1733,3847,5130493,53711243,137,263,1627,29,48383,59,24371,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034to5043 : Span 4965 5043 := part034to5015.step [
  561047,547,11,47,487,367,271,11467,587,701,223,86929,137,127,236701,379,23,0,0,71,59,11,804893,103,
  11,1549,137,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034to5059 : Span 4965 5059 := part034to5043.step [
  359,31,0,31,167,131,359,149,1968383,86677583,643,0,191,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034to5073 : Span 4965 5073 := part034to5059.step [
  10193,7,47,107,29,37,20982239,17305331,7417,0,79,59,59,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034to5086 : Span 4965 5086 := part034to5073.step [
  102607,19727,1346419,11,139,11,0,11,3234701,0,128987,167,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034to5103 : Span 4965 5103 := part034to5086.step [
  691,439,19,11,6763,7,1319,433,179,149,131,842173,11,38569,0,47629,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part034 : Span 4965 5117 := part034to5103.step [
  2063,1583,29,21769487,137,2984131,20956321,4957,47,0,243227,83,29,0] (by decide +kernel)

end Cut43295

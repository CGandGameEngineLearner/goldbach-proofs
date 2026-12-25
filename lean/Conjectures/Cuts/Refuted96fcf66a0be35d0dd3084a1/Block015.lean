import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part015to2109 : Span 2105 2109 := (Span.start 2105).step [
  103,0,173,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part015to2117 : Span 2105 2117 := part015to2109.step [
  943429,6983,1669,0,34483,73571,347,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part015to2126 : Span 2105 2126 := part015to2117.step [
  0,67,31,29,4457,23,137,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part015to2145 : Span 2105 2145 := part015to2126.step [
  47,35771,271,11,131071,10091,307,59,84691,547,2351,47,887,13018003,0,53,11,149,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part015to2161 : Span 2105 2161 := part015to2145.step [
  1949,368129,11,16657,11,229,23,64781,563,241,1033387,0,130687,47639,211,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part015to2167 : Span 2105 2167 := part015to2161.step [
  47,0,79,16927,7429633,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part015to2175 : Span 2105 2175 := part015to2167.step [
  47,0,409,127,37,127,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part015to2184 : Span 2105 2184 := part015to2175.step [
  211,31,479,2381,26893,59,3823,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part015 : Span 2105 2203 := part015to2184.step [
  3463,169489,1981607,389,137,29,59,16111,11,9001,11551,65837,619,37,2357,0,149,911,0] (by decide +kernel)

end Cut43295

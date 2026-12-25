import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part013to1885 : Span 1882 1885 := (Span.start 1882).step [
  911,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013to1897 : Span 1882 1897 := part013to1885.step [
  4021,122599,0,167,367,269,58913,0,207197,229,307,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013to1911 : Span 1882 1911 := part013to1897.step [
  23,61,83,271,239,19,12163,115933,263,139939,0,2959091,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013to1923 : Span 1882 1923 := part013to1911.step [
  229,23,59,4013,373,0,2647,15541,3209,59,1193,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013to1933 : Span 1882 1933 := part013to1923.step [
  7,79,67,3620753,59,0,31,29,422573,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013to1943 : Span 1882 1943 := part013to1933.step [
  0,2221,983449,271,3271517,67,1723,1132883,1039067,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013to1946 : Span 1882 1946 := part013to1943.step [
  11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013to1959 : Span 1882 1959 := part013to1946.step [
  1093,7,101,11,0,12377,2591,751,67,164117,11,229,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013to1977 : Span 1882 1977 := part013to1959.step [
  31,92551,0,3313,16657,7,61,23,2557,0,367,2590129,103,43678247,37,127,127,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part013 : Span 1882 1979 := part013to1977.step [
  61,0] (by decide +kernel)

end Cut43295

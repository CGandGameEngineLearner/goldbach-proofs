import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part007to1051 : Span 1033 1051 := (Span.start 1033).step [
  0,241,11,23,23,137,365509,31,349,31699,0,3793,2351,52879,6781,41965513,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007to1066 : Span 1033 1066 := part007to1051.step [
  3335947,7,617,37,53,103,2213,59,7,743,7529,0,3872567,1019,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007to1076 : Span 1033 1076 := part007to1066.step [
  0,0,758963,22876141,5417,11,269,9334079,241,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007to1085 : Span 1033 1085 := part007to1076.step [
  229,2063,142151,31,0,2053,5717,53,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007to1098 : Span 1033 1098 := part007to1085.step [
  29,82632289,11,103,59,0,0,11110591,613,12491,23,3919,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007to1134 : Span 1033 1134 := part007to1098.step [
  312383,0,179,4027,1163,1489,37,1259,51749,29,348353,37,13597,8461,19237,281,71,227,20089,11,317,47,1489,0,
  1249,1091681,7,0,24517,59,11,577,67,49811,46456931,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007to1156 : Span 1033 1156 := part007to1134.step [
  229,8088329,113591,5659,11,29,65801257,16937783,23,0,18143,71308219,10090943,1723,0,1451,15581,139,127,79,13451,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007to1165 : Span 1033 1165 := part007to1156.step [
  383,29,2441,12377,0,0,6991,67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007to1175 : Span 1033 1175 := part007to1165.step [
  311,152393,7,23,577327,79,0,0,7541,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part007 : Span 1033 1195 := part007to1175.step [
  211,12149,5779,229,229,50013811,67,307,0,11,37,167,2011,6563,79,127,0,1367,23,0] (by decide +kernel)

end Cut43295

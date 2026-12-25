import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part009to1341 : Span 1321 1341 := (Span.start 1321).step [
  577,409,131,42036919,0,2909,4335469,107,3361,23,71,509,2897107,12697,0,12899,0,83,3528587,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1361 : Span 1321 1361 := part009to1341.step [
  127,23,797,23,223,47,7,67,173,168391,0,0,8857273,367,70325777,11,733,223,131071,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1384 : Span 1321 1384 := part009to1361.step [
  37,199,61,29,191,107,11,17879909,7538761,509,0,47,0,432527,49193,1721,118529,37,0,134219,1289,937,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1395 : Span 1321 1395 := part009to1384.step [
  29,131071,4783,0,76873,120737,19,29,401,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1419 : Span 1321 1419 := part009to1395.step [
  0,71,761,1039,71,2477639,32911,67,131,522749,919,3623,225977,13320893,11,103,1063,31,0,23,11,5647,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1427 : Span 1321 1427 := part009to1419.step [
  21067,62092423,0,10079,0,7,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1458 : Span 1321 1458 := part009to1427.step [
  8472053,29,131,8191,11,4101971,671647,19,0,1465441,11,11,488263,127,2239,7621,31,149,47,137,0,10639,2129,23,
  0,103,139,11,23,9967,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1474 : Span 1321 1474 := part009to1458.step [
  59,11,1201,1117,53,15478873,47,0,0,4003,223,19,4127,53,31,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1493 : Span 1321 1493 := part009to1474.step [
  12802901,29,83,23,2093573,61,11,4357,191137,421,27061,0,3083,0,13831,0,8699,1847,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1509 : Span 1321 1509 := part009to1493.step [
  0,4789,211,0,11,727267,563,751,347,173,283,11,107,125399,88919,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1521 : Span 1321 1521 := part009to1509.step [
  0,29,37,283,79,0,379,52937,3373,1377427,65839,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009to1544 : Span 1321 1544 := part009to1521.step [
  139,2099,103,79804951,511013,11,11,701,4987,27529,0,19,2087,23,101,59,11,2663,0,71,1609,307,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part009 : Span 1321 1567 := part009to1544.step [
  229,727,5827,13728511,23,71389,0,7,23,0,19546157,0,7,733,311,67,23,168803,223,7,31,11,0] (by decide +kernel)

end Cut43295

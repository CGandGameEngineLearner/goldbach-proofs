import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part038to5557 : Span 5549 5557 := (Span.start 5549).step [
  29,0,13619,3847,59,11923,48883,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5570 : Span 5549 5570 := part038to5557.step [
  11,11,29,761,77863,11,37633,10949,815989,0,23,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5585 : Span 5549 5585 := part038to5570.step [
  19583,79,0,241,79,811,386921,1523,11,787,191,149,73011517,1451,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5600 : Span 5549 5600 := part038to5585.step [
  191803,1733,229,3319,0,467,5197,11,83,0,23,11,2120203,16610999,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5603 : Span 5549 5603 := part038to5600.step [
  0,6733,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5623 : Span 5549 5623 := part038to5603.step [
  83,19763,47,1733,53,263,9928937,4299509,137,0,241,857,5879,29,163061,0,61,7,23813,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5644 : Span 5549 5644 := part038to5623.step [
  3739,199,0,23,0,5147,59,23,5763481,40787,143063,131,0,19,5839,11,16127,211,131,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5660 : Span 5549 5660 := part038to5644.step [
  29,37,61,18695953,11,11,1381,74717,3181,2029,3420299,23,127,228211,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5680 : Span 5549 5680 := part038to5660.step [
  8431,499,24505627,773,7,14851,1879,37501,1330583,293,1571,479,19699781,90078049,0,53,37,223,20029,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038to5705 : Span 5549 5705 := part038to5680.step [
  61,127,191,421,379,5073067,83,29,67,8707,383,7949,409,32051,2137,0,19,8707,316861,79,0,67,7109,15263,
  0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part038 : Span 5549 5710 := part038to5705.step [
  295039,11,173,1174669,0] (by decide +kernel)

end Cut43295

import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part027to3728 : Span 3713 3728 := (Span.start 3713).step [
  11,587,23,196661,1049,29,51659,23,173,46381,129037,0,7,3877,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027to3759 : Span 3713 3759 := part027to3728.step [
  32831,10529,1019,260467,317,1448309,17789,59,37,23,127,124717,23,0,45949,11,1949,5752031,0,19,2837,787,23,179,
  71,151939,139,9817,419,31,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027to3763 : Span 3713 3763 := part027to3759.step [
  761,0,907,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027to3776 : Span 3713 3776 := part027to3763.step [
  451103,313,1237,11,0,0,29,199,223,164911,24407,1913,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027to3801 : Span 3713 3801 := part027to3776.step [
  619,11,11,591623,1447,28358597,19462447,197257,503,761,821,4110089,4068221,2381,47,3457,29,0,9587,103,1427,0,87559,23,
  0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027to3815 : Span 3713 3815 := part027to3801.step [
  0,30307,65993,0,131,163,187111,149,229,229,23,1759,1231,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027to3823 : Span 3713 3823 := part027to3815.step [
  173,59,39733,0,121687,919,98251,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027to3835 : Span 3713 3835 := part027to3823.step [
  21911,1381559,2099,0,223,102653,11,1877,307,191,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027to3839 : Span 3713 3839 := part027to3835.step [
  19,0,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part027 : Span 3713 3841 := part027to3839.step [
  509,0] (by decide +kernel)

end Cut43295

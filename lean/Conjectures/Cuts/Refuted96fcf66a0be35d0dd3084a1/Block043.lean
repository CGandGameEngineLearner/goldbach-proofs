import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part043to6560 : Span 6553 6560 := (Span.start 6553).step [
  1123,26981,8166317,0,23201,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6583 : Span 6553 6583 := part043to6560.step [
  0,457,36847,29363,577,23,43313,29,349,51203,599,67,293,1381,79,49486039,2803,131,0,79016887,3733,16651,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6596 : Span 6553 6596 := part043to6583.step [
  11,83,37,38543,552751,23,3344021,19,0,71,29,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6605 : Span 6553 6605 := part043to6596.step [
  127,349,11,1310509,829,809,0,84247,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6623 : Span 6553 6623 := part043to6605.step [
  12703,29,106753,1049,23,139,173,227,23,19,0,31,0,173,167,1997,241,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6629 : Span 6553 6629 := part043to6623.step [
  137,473383,127,0,101,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6650 : Span 6553 6650 := part043to6629.step [
  11,11,227,149,71209,1319,2819,329639,11,45853,107,0,175361,45345301,0,16453,538121,137,29,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6655 : Span 6553 6655 := part043to6650.step [
  821,229,0,53,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6670 : Span 6553 6670 := part043to6655.step [
  79,271,0,11,37,8191,0,173,0,283,53,61,53,17383,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6695 : Span 6553 6695 := part043to6670.step [
  463,421,317,555589,67,88397,137,19,593,419,349,29,293,47,37,94399,23,95382349,249107,61,29,0,1601,383,
  0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043to6706 : Span 6553 6706 := part043to6695.step [
  47,41299,8837,19,0,409,2017,0,28031,7,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part043 : Span 6553 6713 := part043to6706.step [
  11,12239,211,433,8468777,0,0] (by decide +kernel)

end Cut43295

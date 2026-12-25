import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part063to10118 : Span 10111 10118 := (Span.start 10111).step [
  0,137,35951,23,51263,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10123 : Span 10111 10123 := part063to10118.step [
  11,173,0,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10135 : Span 10111 10135 := part063to10123.step [
  281,7,137,0,1553,941,263,0,23,23,797,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10145 : Span 10111 10145 := part063to10135.step [
  26660639,233,349,0,11,38321,167,37,31,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10159 : Span 10111 10159 := part063to10145.step [
  199,487,101,1783,101,773,37,12923,1049,887,797,0,1191301,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10173 : Span 10111 10173 := part063to10159.step [
  1093,613,11,0,59,173,137,707321,0,2311843,10201049,1663,7377259,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10192 : Span 10111 10192 := part063to10173.step [
  131,181,71,439,547,179471,0,53,241,557671,643,0,3581,81649,521,3659,101,8583137,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10208 : Span 10111 10208 := part063to10192.step [
  229,0,433,349,7,3041,11,0,9133,19,13577,34126867,52863451,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10219 : Span 10111 10219 := part063to10208.step [
  59,103,1447,101,263,23,0,59,47,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10227 : Span 10111 10227 := part063to10219.step [
  37,131,241,47,0,0,2417,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10233 : Span 10111 10233 := part063to10227.step [
  57131,439,0,0,75415331,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063to10247 : Span 10111 10247 := part063to10233.step [
  12114241,2105209,31,29,11,0,127,2204953,139,29,59399,26339,71,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part063 : Span 10111 10257 := part063to10247.step [
  11,23,67,523,0,104297,241,11,11,0] (by decide +kernel)

end Cut43295

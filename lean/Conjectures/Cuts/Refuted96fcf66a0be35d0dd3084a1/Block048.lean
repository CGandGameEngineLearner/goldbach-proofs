import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part048to7351 : Span 7345 7351 := (Span.start 7345).step [
  16217,21599,0,0,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7362 : Span 7345 7362 := part048to7351.step [
  0,4999,7639,2719,23,19793,53,48673,691,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7381 : Span 7345 7381 := part048to7362.step [
  0,64747,461,61,3733,0,1741,467,139,8039,324809,691,30314237,80527,347437,11,431,23,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7397 : Span 7345 7397 := part048to7381.step [
  37,131,231841,0,4021,13513,1061,7,29,23,23,4507,20521,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7431 : Span 7345 7431 := part048to7397.step [
  1583861,11,461,379,23,23,773,31,29,2341,75539,33826633,19,0,4858043,11,743,149,127,2346857,11,11,19,17047297,
  0,1301,23,23,1471,433,103,1811,11,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7452 : Span 7345 7452 := part048to7431.step [
  109831,29,1039,149,281,29,6311,11,0,37,11489,17341,79,229,78707,0,1427,23,303287,19,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7469 : Span 7345 7469 := part048to7452.step [
  14293,443,0,83,492761,0,103,58325879,59,29,1427,11,92717,548323,435569,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7477 : Span 7345 7477 := part048to7469.step [
  1171,211,0,23,0,4001,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7500 : Span 7345 7500 := part048to7477.step [
  11,11,29,827,271981,383,11,0,25609,47,37,17609,0,67,7,479,0,271,4157,31,5927,3518863,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7515 : Span 7345 7515 := part048to7500.step [
  137,629171,139,0,389,0,29,449,1151,4918129,205319,1723,733,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048to7529 : Span 7345 7529 := part048to7515.step [
  31,2609,18371,517471,74941,4663,0,1795639,239,239,2341,0,199,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part048 : Span 7345 7545 := part048to7529.step [
  11,193,229,49409,65068481,4441,0,11,107,7414843,24631,0,691,79,59,0] (by decide +kernel)

end Cut43295

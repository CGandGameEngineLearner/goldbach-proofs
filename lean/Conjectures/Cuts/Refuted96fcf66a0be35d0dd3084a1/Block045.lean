import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part045to6905 : Span 6881 6905 := (Span.start 6881).step [
  29,79,83207,12671,499,167,0,229,11,23,271,4021151,23,96174973,27893,7,47,34949,11,26881,83,10067,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to6937 : Span 6881 6937 := part045to6905.step [
  0,61,79,13159,31,83,479,5251039,6961,7490783,7,1031,523,37321,29,417719,11,3526217,0,32341,83,1949,7,29,
  23,29,0,587,2591,859,211,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to6947 : Span 6881 6947 := part045to6937.step [
  8807,11,0,13711,1229647,79,1427,419,25903,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to6959 : Span 6881 6959 := part045to6947.step [
  269,0,347,3947,47,13513,11,67,0,55337,757,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to6965 : Span 6881 6965 := part045to6959.step [
  11,11959,522523,29,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to6975 : Span 6881 6975 := part045to6965.step [
  131,11,0,11,67,167,947,0,2383,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to6995 : Span 6881 6995 := part045to6975.step [
  0,11,719,0,179,30859,59,37,907,443,13573897,88019,811,229,347,11,38321,15159013,83,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to7015 : Span 6881 7015 := part045to6995.step [
  40443703,163,11,6703,31,330287,97,70423,0,71,0,811,1111991,4049,1429543,139,0,463,241,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to7035 : Span 6881 7035 := part045to7015.step [
  2083,31,3607,107,0,127,1133357,20707,311,35291,46309,45215671,47,7129,0,4510579,13789,547,743,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045to7056 : Span 6881 7056 := part045to7035.step [
  11,229,433,69247,313549,227,23,1627,0,6366937,2677,59,11,0,31517,3373,1511,419,131,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part045 : Span 6881 7075 := part045to7056.step [
  23,11,4919,383,59,29,1423,2309,15629,29,139,47,47,0,127,0,29,2357,0] (by decide +kernel)

end Cut43295

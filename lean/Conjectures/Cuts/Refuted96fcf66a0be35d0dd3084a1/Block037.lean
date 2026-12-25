import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part037to5441 : Span 5413 5441 := (Span.start 5413).step [
  107,22921111,79,29,97,137,470551,3228103,22789603,4349,52967,59,8191,1021,2447,47,1163,29,0,2909,919,521,0,26339,
  269,11,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5445 : Span 5413 5445 := part037to5441.step [
  101221,0,13623641,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5460 : Span 5413 5460 := part037to5445.step [
  75206531,11,11,11,548749,4211,191,67,3389,740969,379,0,0,50567411,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5465 : Span 5413 5465 := part037to5460.step [
  13859,10421233,0,4430941,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5471 : Span 5413 5471 := part037to5465.step [
  11,87403,0,0,19,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5491 : Span 5413 5491 := part037to5471.step [
  23,227729,79,569,5869,431,55160323,14779,5413,467,101,613,2003,1607,0,0,2711,431,307,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5513 : Span 5413 5513 := part037to5491.step [
  0,4027,229,521,0,37,11,8429,0,29,71,127,59,11,37,4967,1500701,11,11,1489,59,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5528 : Span 5413 5528 := part037to5513.step [
  71,229,66529,4228759,0,3989809,11,61,23,0,23,80629,1062683,3347,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5539 : Span 5413 5539 := part037to5528.step [
  577,0,0,5233,127,229,9337,60037,118739,2069,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037to5545 : Span 5413 5545 := part037to5539.step [
  37,107,5527,0,521,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part037 : Span 5413 5549 := part037to5545.step [
  3023,0,19,0] (by decide +kernel)

end Cut43295

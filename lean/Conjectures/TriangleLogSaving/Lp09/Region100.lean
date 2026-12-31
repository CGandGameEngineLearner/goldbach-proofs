import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts15000 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400800020209000000000040,(branchAt 65 (leaf [11477935678,12200719930,105930993086]) (leaf [230816430567,7174161768,34853313190,93335868726]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band15000 : Verified 15000 15015 :=
  of_run (data := cuts15000) (by decide +kernel) (by decide +kernel)

theorem Region100 : Verified 15000 15015 :=
  band15000

end LP09

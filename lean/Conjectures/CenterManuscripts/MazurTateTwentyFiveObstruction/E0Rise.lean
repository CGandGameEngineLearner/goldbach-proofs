import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.E0Small

namespace M25.E0


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem rise9 : Step (2^9) (window 4) (window 4) := by
  decide +kernel

theorem cover9 : Covers (2^9) (window 4) :=
  advance cover8 rise9 (by decide +kernel) (by norm_num) (by norm_num)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem rise11 : Step (2^11) (window 4) (window 5) := by
  decide +kernel

theorem cover11 : Covers (2^11) (window 5) :=
  advance cover9 rise11 (by decide +kernel) (by norm_num) (by norm_num)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem rise14 : Step (2^14) (window 5) (window 5) := by
  decide +kernel

theorem cover14 : Covers (2^14) (window 5) :=
  advance cover11 rise14 (by decide +kernel) (by norm_num) (by norm_num)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem rise21 : Step (2^21) (window 5) (window 7) := by
  decide +kernel

theorem cover21 : Covers (2^21) (window 7) :=
  advance cover14 rise21 (by decide +kernel) (by norm_num) (by norm_num)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem rise35 : Step (2^35) (window 7) (window 9) := by
  decide +kernel

theorem cover35 : Covers (2^35) (window 9) :=
  advance cover21 rise35 (by decide +kernel) (by norm_num) (by norm_num)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem rise62 : Step (2^62) (window 9) (window 12) := by
  decide +kernel

theorem cover62 : Covers (2^62) (window 12) :=
  advance cover35 rise62 (by decide +kernel) (by norm_num) (by norm_num)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem rise116 : Step (2^116) (window 12) (window 16) := by
  decide +kernel

theorem cover116 : Covers (2^116) (window 16) :=
  advance cover62 rise116 (by decide +kernel) (by norm_num) (by norm_num)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem rise224 : Step (2^224) (window 16) (window 23) := by
  decide +kernel

theorem cover224 : Covers (2^224) (window 23) :=
  advance cover116 rise224 (by decide +kernel) (by norm_num) (by norm_num)

end M25.E0

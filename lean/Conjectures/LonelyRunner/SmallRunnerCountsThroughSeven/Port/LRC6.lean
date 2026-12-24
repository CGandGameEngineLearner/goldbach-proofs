import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.LRC6Base
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q37
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q41
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q47
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q53
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q59
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q61
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q67
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q71
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q73
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q79
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q83
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q89
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q97
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q101
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q103
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q107
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q109
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q113
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q127
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K6.Q131

/-
MIT License

Copyright (c) 2026 David Silver

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: David H. Silver, The lonely runner conjecture holds for up to twenty runners:
proofs, subproblems, barriers, and formalizations, MIT repository
https://github.com/silverdavi/lonely-runner
pinned commit fd974da2ae3005e88234f4a756561be865078f41.
This is an attributed adaptation of the unconditional k<=6 moving-runner
proof, not a new mathematical bound. The original library uses prior mathematical
results and finite-case methods of the lonely runner literature; see its source
and cited works. The proof of seven total runners is originally due to J. Barajas
and O. Serra, Electronic Journal of Combinatorics 15(1), R48 (2008),
doi:10.37236/772. Upstream formal certificate design and exact arithmetic
proof are by David Silver. This submission only adapts those permitted
sources to the requested presentation and proves the representation/time shift.
Port modifications: ordinary imports, distinct namespace, scoped resource
settings, one true prime proof per module, and splitting large certificate
trees into named constructor subtrees. All original tree expressions
are restored byte-identically when the named subtrees are substituted,
and every original prime checker remains fully verified in the kernel.
The original MIT permission and disclaimer are retained here; punctuation
in the prose quotation marks is typeset. No endorsement is asserted.
-/

namespace LRSevenPort.LonelyRunner
namespace Sieve567

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem P6_dvd (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ q ∈ P6, q ∣ ∏ i, v i := by
  intro q hq
  simp only [P6, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd6_37 v hv hprim
  · exact dvd6_41 v hv hprim
  · exact dvd6_47 v hv hprim
  · exact dvd6_53 v hv hprim
  · exact dvd6_59 v hv hprim
  · exact dvd6_61 v hv hprim
  · exact dvd6_67 v hv hprim
  · exact dvd6_71 v hv hprim
  · exact dvd6_73 v hv hprim
  · exact dvd6_79 v hv hprim
  · exact dvd6_83 v hv hprim
  · exact dvd6_89 v hv hprim
  · exact dvd6_97 v hv hprim
  · exact dvd6_101 v hv hprim
  · exact dvd6_103 v hv hprim
  · exact dvd6_107 v hv hprim
  · exact dvd6_109 v hv hprim
  · exact dvd6_113 v hv hprim
  · exact dvd6_127 v hv hprim
  · exact dvd6_131 v hv hprim

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lcm_Icc_2_7 : (Finset.Icc 2 (6 + 1)).lcm id = 420 := by decide

end Sieve567

open Sieve567 in
 
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lrc_six : LRC 6 := by
  refine lrc_of_sieve P6 4084101 ?_ ?_ ?_ (by decide) ?_ P6_dvd
  · intro v hv hprim i
    have := LRC567.coord_le_of_counterexample hypH_six hv hprim i
    simpa using this
  · intro q hq
    simp only [P6, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    rw [lcm_Icc_2_7]
    simp only [P6, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [lcm_Icc_2_7]; decide

 
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hypH_seven : HypH 7 := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
  · exact hypH_six m h
  · subst h; exact lrc_six

end LRSevenPort.LonelyRunner

import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.LRC5Base
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q83
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q101
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q103
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q107
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q131
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q149
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q151
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q163
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q167
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q173
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.K5.Q179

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
theorem P5_dvd (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ q ∈ P5, q ∣ ∏ i, v i := by
  intro q hq
  simp only [P5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd5_83 v hv hprim
  · exact dvd5_101 v hv hprim
  · exact dvd5_103 v hv hprim
  · exact dvd5_107 v hv hprim
  · exact dvd5_131 v hv hprim
  · exact dvd5_149 v hv hprim
  · exact dvd5_151 v hv hprim
  · exact dvd5_163 v hv hprim
  · exact dvd5_167 v hv hprim
  · exact dvd5_173 v hv hprim
  · exact dvd5_179 v hv hprim

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lcm_Icc_2_6 : (Finset.Icc 2 (5 + 1)).lcm id = 60 := by decide

end Sieve567

open Sieve567 in
 
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lrc_five : LRC 5 := by
  refine lrc_of_sieve P5 50625 ?_ ?_ ?_ (by decide) ?_ P5_dvd
  · intro v hv hprim i
    have := LRC567.coord_le_of_counterexample hypH_five hv hprim i
    simpa using this
  · intro q hq
    simp only [P5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    rw [lcm_Icc_2_6]
    simp only [P5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [lcm_Icc_2_6]; decide

 
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hypH_six : HypH 6 := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
  · exact hypH_five m h
  · subst h; exact lrc_five

end LRSevenPort.LonelyRunner

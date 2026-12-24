import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.LRC5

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

def orbits6 : List (List ℕ) := [[1, 2, 3, 4, 5, 6]]

def P6 : List ℕ := [37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem orbit6_getD (j : Fin 6) : (([1, 2, 3, 4, 5, 6] : List ℕ).getD j 0 : ℤ) = (j : ℕ) + 1 := by
  fin_cases j <;> rfl

 
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem horb6 {q : ℕ} (hq : q.Prime) (hq37 : 37 ≤ q) :
    ∀ o : ℕ, ∀ v : Fin 6 → ℕ, IsPrimitive v →
      IsTightOrbitLift 6 q (fun j => (orbits6.getD o []).getD j 0) (fun i => (v i : ℤ)) →
        HasLR v := by
  intro o v hprim hlift
  rcases o with _ | o
  · obtain ⟨b, b', ε, σ, hbb, hε, hw⟩ := hlift
    have hcop : Nat.Coprime q (6 + 1) :=
      (Nat.coprime_primes hq (by norm_num)).mpr (by omega)
    refine tight_lift_hasLR_of_tight tight_6_37 hq37 hcop hprim ⟨b, b', ε, σ, hbb, hε, fun i => ?_⟩
    have := hw i
    simp only [orbits6, List.getD_cons_zero] at this
    rwa [orbit6_getD] at this
  · exfalso
    obtain ⟨b, b', ε, σ, -, -, hw⟩ := hlift
    have hall : ∀ i, q ∣ v i := by
      intro i
      have h2 : ((v i : ℕ) : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by simpa [orbits6] using hw i
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h2)
    exact hq.one_lt.ne' (hprim q hall)


end Sieve567
end LRSevenPort.LonelyRunner

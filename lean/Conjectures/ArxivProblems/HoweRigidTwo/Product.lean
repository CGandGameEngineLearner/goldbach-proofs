import Conjectures.ArxivProblems.HoweRigidTwo.OddHit

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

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
-/


/- Upstream section NeighbourFullNeighbours. -/
section
namespace RigidTwo.NeighbourFullNeighbours

set_option maxHeartbeats 1500000 in
def Residues (n : ℕ) : Prop :=
  n % 8 = 5 ∧ n % 3 = 2 ∧ n % 5 = 1 ∧ n % 7 = 1 ∧ n % 11 = 1 ∧ n % 13 = 1

end RigidTwo.NeighbourFullNeighbours
end

section
namespace RigidTwo.NeighbourProduct

open scoped BigOperators
open RigidTwo.NeighbourFullNeighbours

def candidate (A B : Finset ℕ) : ℕ := ∏ p ∈ A ∪ B, p

structure OldConditions (p t d Q : ℕ) : Prop where
  pred_dvd : p - 1 ∣ d
  pred_mod : t ≡ 1 [MOD p - 1]
  succ_split : ∃ M R : ℕ, p + 1 = M * R ∧ M ∣ d ∧ R ∣ Q ∧
    M.Coprime R ∧ M ∣ t + 1

structure ProductWitness (A B : Finset ℕ) (t d Q : ℕ) : Prop where
  disjoint : Disjoint A B
  two_le_card : 2 ≤ (A ∪ B).card
  primes : ∀ p ∈ A ∪ B, p.Prime ∧ 13 < p ∧ Residues p
  modulus_dvd : 8 ∣ d
  paid : candidate A B ≡ 1 [MOD d]
  shared : candidate A B ≡ 1 [MOD Q]
  old : ∀ p ∈ A, OldConditions p t d Q
  auxiliary : ∀ p ∈ B, candidate A B ≡ 1 [MOD (p^2-1)]

end RigidTwo.NeighbourProduct
end

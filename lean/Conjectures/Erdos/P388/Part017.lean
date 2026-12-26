import Conjectures.Erdos.P388.Part009
import Conjectures.Erdos.P388.Part014
import Conjectures.Erdos.P388.Part016

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.FinalBridge
section FileFinalBridge
section
namespace Consecutive.Final

open Ratio Endpoint

theorem erdos_388_general_of_laws (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (fixed : FixedExclusion b) (moving : PairEstimate) (primeSums : MangoldtLaw) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  general_of_estimates a b ha hb fixed moving.highPair (eventually_no_low primeSums ha hb)

theorem erdos_388_of_laws (fixed : FixedExclusion 1)
    (moving : PairEstimate) (primeSums : MangoldtLaw) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  main_of_estimates fixed moving.highPair
    (eventually_no_low primeSums zero_lt_one zero_lt_one)

end Consecutive.Final
end
end FileFinalBridge

import Conjectures.Erdos.P388.Part032
import Conjectures.Erdos.P388.Part092
import Conjectures.Erdos.P388.Part117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
Statement copyright 2026 The Formal Conjectures Authors.
https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/388.lean
The interval arguments adapt arithmetic tensor comparison, radical
estimates and reciprocal phase methods from OpenAI.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
-/

theorem Conjectures.Erdos.P388 : (letI := Classical.propDecidable;
{(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite) := by
  exact Consecutive.Final.erdos_388_of_divisor_estimates
    (Consecutive.Gamma.fixed_exclusion zero_lt_one)
    Consecutive.Final.pair_estimate

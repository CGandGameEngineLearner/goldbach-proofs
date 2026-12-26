import Conjectures.Goldbach.Ogp06SquareMobius.Ramanujan
import Conjectures.Goldbach.Ogp06SquareMobius.Shift.Rate

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Correlation.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-!
The fixed-shift estimate for a real bounded multiplicative sign taking
the value -1 at the primes. The hypotheses on the cusp form do not
exclude complex multiplication.
-/
noncomputable section
open Finset ArithmeticFunction
namespace OGP

def Sign (g : ℕ → ℝ) : Prop :=
  Ogp.Bdd (fun n => (g n:ℂ)) ∧ ∀ p : ℕ, p.Prime → (g p:ℂ) = -1

theorem Form.correlation {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    (f : Form N k χ a) {g : ℕ → ℝ} (hg : Sign g) (h : ℤ) (hh : h ≠ 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      |∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => 0 < (n:ℤ)+h),
        wt k a n * g ((n:ℤ)+h).toNat| ≤ C*X*Real.log X ^ (-1/2+ε) := by
  obtain ⟨P,hP⟩ := f.ramanujan
  have hu := Shift.uniform f.weights (fun p hp => f.exponential hp) P hP
  obtain ⟨C,X₀,hC,hb⟩ := Shift.rate hu hg.1 hg.2 hh he
  refine ⟨C,X₀,hC,?_⟩
  intro X hx
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  exact hb X hx

theorem liouville_sign : Sign (fun n => (-1 : ℝ)^n.primeFactorsList.length) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro n
    simp
  · simp
  · intro m n hc
    dsimp only
    rw [(Nat.perm_primeFactorsList_mul_of_coprime hc).length_eq, List.length_append, pow_add,
      Complex.ofReal_mul]
  · intro p hp
    simp [Nat.primeFactorsList_prime hp]

theorem moebius_sign : Sign (fun n => (ArithmeticFunction.moebius n : ℝ)) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro n
    simpa only [DeltaTransfer.mob,Complex.ofReal_intCast] using DeltaTransfer.mob_le n
  · simp
  · intro m n hc
    simp [isMultiplicative_moebius.map_mul_of_coprime hc]
  · intro p hp
    simp [moebius_apply_prime hp]

end OGP

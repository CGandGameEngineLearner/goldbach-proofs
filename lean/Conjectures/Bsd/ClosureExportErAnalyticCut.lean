import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

/-!
Signature-only export for the EllipticRank analytic cut (`PNT.Effective` and
`Arithmetic`) over accepted `BsdClosureExportArithEnv` and `BsdClosureExportArithTests`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/RankCircuits/Analytic/PNT.lean:15-26 and
OAI/NumberTheory/RankCircuits/Arithmetic.lean:12-71.
-/

noncomputable section

namespace Conjectures.Bsd.ErAnalyticCut

namespace PNT

open Filter Real

def logp (p : Nat.Primes) : ℝ := log p.val

def W (x : ℝ) : ℝ := ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0

def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |W x - exp x| ≤ C * exp (x / 2) * (1 + x) ^ 2

end PNT

namespace HW

open Filter
open scoped Topology

variable (E : WeierstrassCurve ℚ)

noncomputable def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

noncomputable def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

def Euler (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ Euler E L

def IsCompletion (L Λ : ℂ → ℂ) : Prop :=
  IsLFunction E L ∧
  Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)

def RankBound : Prop :=
  ∀ L : ℂ → ℂ, IsLFunction E L →
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a

def EllipticRH : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1

def Radial : Prop :=
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      ∀ c : ℝ, c < r →
        ∀ᶠ x : ℝ in 𝓝[>] 0,
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re

end HW

def Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    HW.RankBound E ∧ HW.EllipticRH E ∧ HW.Radial E

end Conjectures.Bsd.ErAnalyticCut

theorem Conjectures.Bsd.ClosureExportErAnalyticCut (n : ℕ) : 29 ∣ n ^ 29 - n := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hle : n ≤ n ^ 29 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 29 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

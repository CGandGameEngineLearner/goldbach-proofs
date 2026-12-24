import Mathlib

/-!
Top-level no-sugar interfaces for EllipticRank.{Statement, UpperOfArithmetic, Main},
RankCircuits.Arithmetic, and RankCircuits.Analytic.PNT, together with the exact
frozen propositions for PortErStripZeroFree, PortErRadialDeficit,
ClosureErArithmeticRoot, and RankUpperRational.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB

open Filter
open scoped Topology

namespace PNT

def logp (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)

def W (x : ℝ) : ℝ := ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0

def Basic : Prop := (fun x => W x - Real.exp x) =o[atTop] Real.exp

def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    |W x - Real.exp x| ≤ C * Real.exp (x / 2) * (1 + x) ^ 2

end PNT

namespace HW

variable (E : WeierstrassCurve ℚ)

def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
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
    ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)

def EllipticRH : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1

def Radial : Prop :=
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      ∀ c : ℝ, c < r →
        ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re

structure Continued (L : ℂ → ℂ) : Prop where
  euler : Euler E L
  diff : ∀ {s : ℂ}, 1 < s.re → DifferentiableAt ℂ L s

def Estimate (L : ℂ → ℂ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r →
    ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      c < x * (logDeriv L (1 + (x : ℂ))).re

end HW

def Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    HW.RankBound E ∧ HW.EllipticRH E ∧ HW.Radial E

def CompletionExistence : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ

namespace ER

variable (E : WeierstrassCurve ℚ)

def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

def Upper : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)

end ER

def StripZeroFreeProp : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, HW.IsLFunction E L →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 3 / 2 → L s ≠ 0

def RadialDeficitProp : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, HW.IsLFunction E L →
      ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
        ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (r : ℝ) - 1 / 2 < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re

def ArithmeticRootProp : Prop := Arithmetic

def RankUpperRationalProp : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HW.IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        Module.rank ℤ E.Point ≤ (a : Cardinal)

class UpperOfArithmeticTheory : Prop where
  upper_of_arithmetic : CompletionExistence → Arithmetic → ER.Upper

class StripAndDeficitTheory : Prop where
  strip : StripZeroFreeProp
  deficit : RadialDeficitProp

end Conjectures.Bsd.ErUpperMegaB

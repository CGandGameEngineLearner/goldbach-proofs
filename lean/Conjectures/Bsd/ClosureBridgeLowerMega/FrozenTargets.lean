import Mathlib

/-!
Exact frozen official statement definitions for the WeakBSD Lower Bound chain
(derived from Goldbach-Proofs official frozen targets; Apache-2.0 source:
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2).
-/

noncomputable section

namespace Conjectures.Bsd.BridgeLowerMega

/-- Local Euler factor of a rational affine Weierstrass curve at prime `p`. -/
def localFactorAffine (E : WeierstrassCurve.Affine ℚ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- L-function predicate for `WeierstrassCurve.Affine ℚ`. -/
def IsLFunctionAffine (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactorAffine E s) (L s)

/-- Mordell-Weil rank of a rational affine Weierstrass curve. -/
def pointRank (E : WeierstrassCurve.Affine ℚ) : Cardinal.{0} :=
  Module.rank ℤ E.Point

/-- L-function predicate for `WeierstrassCurve ℚ`. -/
def IsLFunction (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
    (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
     ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂
       (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)

/-- Rational short Weierstrass model `y^2 = x^3 + a x + b`. -/
def weier (a b : ℤ) : WeierstrassCurve ℚ :=
  WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)

/-- Analytic order `k` at `s = 1` for a curve isomorphic to the short model `(a, b)`. -/
def HasOrder (a b : ℤ) (k : ℕ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
    ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = weier a b ∧
      ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)

/-- Inner quadratic-form track datum from `L-bsd-port-short-track-data`. -/
def TrackQuadDatum (a b : ℤ) (k : ℕ) : Prop :=
  let S := fun w : Fin k → ℤ => 10 * (8 * k) * ∑ i, (w i).natAbs ^ 2
  ∃ (R : ℝ) (c : Fin k → ℚ), 0 < R ∧ (∀ i, 200 * (k : ℝ) * R ≤ (c i : ℝ) ^ 2) ∧
  let Q := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (z y : Fin k → ℝ) =>
    (∑ i, (m i : ℝ) * (z i - (c i : ℝ) * y i) ^ 2) + 8 * (k : ℝ) * (∑ i, (w i : ℝ) * z i) ^ 2
  let bound := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (h : ℝ) =>
    ∀ u : Fin k → ℝ, (∀ z y : Fin k → ℝ, 4 * (k : ℝ) * (∑ i, u i * y i) ^ 2 ≤ Q w m z y) →
      4 * (k : ℝ) * (∑ i, (u i) ^ 2) ≤ h
  ∃ (P : Fin k → (weier a b).toAffine.Point) (C : ℝ) (B : ℕ),
    (∀ w : Fin k → ℤ, (∑ i, w i • P i) = 0 → B ≤ S w →
      ∃ m : Fin k → ℕ, (∀ i, S w ≤ m i) ∧ (∀ i, m i ≤ 2 * S w) ∧
        bound w m ((∑ i, R * (m i : ℝ)) + C))

/-- Exact frozen statement of `L-bsd-closure-radcom-spine-lower-short`. -/
def SpineLowerShort : Prop :=
  ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k → HasOrder a b k →
    ∃ P : Fin k → (weier a b).toAffine.Point,
      ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0

/-- Exact frozen statement of `L-bsd-port-short-track-data`. -/
def PortShortTrackData : Prop :=
  ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k → HasOrder a b k →
    TrackQuadDatum a b k

/-- Exact frozen statement of `L-bsd-rank-lower-rational`. -/
def RankLowerRational : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunctionAffine E L →
    ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ pointRank E

/-- Exact frozen statement of `L-bsd-rank-upper-rational`. -/
def RankUpperRational : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunctionAffine E L →
    (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
    ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)

end Conjectures.Bsd.BridgeLowerMega

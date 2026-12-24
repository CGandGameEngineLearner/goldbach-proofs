import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

/-!
Exact frozen official target propositions for the WeakBSD Upper Bound chain,
copied verbatim from bridge_targets_frozen.json:
1. L-bsd-closure-hw-tests-provider
2. L-bsd-port-er-radial-deficit
3. L-bsd-port-er-strip-zero-free
4. L-bsd-closure-er-arithmetic-root
5. L-bsd-rank-upper-rational

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
FormalConjectures Millennium/BSD.lean.
Zero theorems, zero lemmas, and zero instances are declared in this module.
-/

noncomputable section

namespace Conjectures.Bsd.BridgeUpperMega.Frozen

def HwTestsProvider : Prop :=
  ∀ (e : Conjectures.Bsd.SeedEc.Env) (r : ℕ),
    (r = 0 ∨ r = e.r ∧ e.Untwisted) →
    ∀ T : Set Nat.Primes, Tᶜ.Finite →
      ∃ S ⊆ T, Sᶜ.Finite ∧ Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r

def ErRadialDeficit : Prop :=
  let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
    (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
  let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
    Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
  ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
    ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (r : ℝ) - 1 / 2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x

def ErStripZeroFree : Prop :=
  let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
    (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
  let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
    Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
  ∀ s : ℂ, 1 < s.re → s.re ≤ 3 / 2 → L s ≠ 0

def ErArithmeticRoot : Prop :=
  let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
    (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
  let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
    Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
  let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
  let IsC : WeierstrassCurve ℚ → (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun E L Λ =>
    IsL E L ∧ Differentiable ℂ Λ ∧
    (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)
  let RankBound : WeierstrassCurve ℚ → Prop := fun E =>
    ∀ L : ℂ → ℂ, IsL E L → ∃ a : ℕ, analyticOrderAt L 1 = a ∧ (Module.rank ℤ E.toAffine.Point) ≤ a
  let EllipticRH : WeierstrassCurve ℚ → Prop := fun E =>
    ∀ L Λ : ℂ → ℂ, IsC E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1
  let Radial : WeierstrassCurve ℚ → Prop := fun E =>
    ∃ L : ℂ → ℂ, Euler E L ∧
      (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
      ∀ r : ℕ, (r : Cardinal) ≤ (Module.rank ℤ E.toAffine.Point) →
        ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → RankBound E ∧ EllipticRH E ∧ Radial E

def RankUpperRational : Prop :=
  let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
    fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
  let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
    fun E L => Differentiable ℂ L ∧
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
  let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
    fun E => Module.rank ℤ E.Point
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
    (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
    ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)

end Conjectures.Bsd.BridgeUpperMega.Frozen

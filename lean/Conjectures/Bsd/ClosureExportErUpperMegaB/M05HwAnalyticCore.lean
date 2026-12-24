import Conjectures.Bsd.ClosureExportErUpperMegaB.M03ZetaAnalytic
import Conjectures.Bsd.ClosureExportErUpperMegaB.M04WindowCore

/-!
Pure no-sugar RankCircuits.Analytic.HW definitions and bridge pillar classes:
Lap, Table, Mass, Scalar, Local, Euler, and Continue.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB.HW

open Filter Set MeasureTheory Real DirSeries Window
open scoped Topology

def test (f : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-s * (x : ℂ)) * (f x : ℂ)

def xlap (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), test f s x

def boxR (a : ℝ) : ℝ := ∫ x in (0 : ℝ)..Window.width, Real.exp (a * x)

def boxC (s : ℂ) : ℂ := ∫ x in (0 : ℝ)..Window.width, Complex.exp (s * (x : ℂ))

def momentR (a : ℝ) : ℝ := boxR a * boxR (-a)

def moment (s : ℂ) : ℂ := boxC s * boxC (-s)

structure Table where
  a : PP → ℝ
  bound : ∀ q : PP, |a q| ≤ 2

namespace Table

def coeff (T : Table) (q : PP) : ℂ := (T.a q : ℂ) / (q.k : ℂ)

def lo (T : Table) (S : Set Nat.Primes) : Table where
  a := {q : PP | q.p ∈ S ∧ q.k ≤ 2}.indicator T.a
  bound q := by
    unfold Set.indicator
    split
    · exact T.bound q
    · norm_num

def hi (T : Table) (S : Set Nat.Primes) : Table where
  a := {q : PP | q.p ∈ S ∧ q.k ≤ 2}ᶜ.indicator T.a
  bound q := by
    unfold Set.indicator
    split
    · exact T.bound q
    · norm_num

def tone (T : Table) (s : ℂ) : ℂ := total (diff T.coeff) (s + 1 / 2)

def ampl (T : Table) (q : PP) : ℝ :=
  T.a q * Window.logp q.p * Real.exp (-q.y / 2)

end Table

def inc (i : PPIdx) : PP := (i.1, ⟨ppow i, by unfold ppow; split <;> decide⟩)

open Classical in
def mass (S : Set Nat.Primes) (x : ℝ) : ℝ :=
  ∑' i : PPIdx, if i.1 ∈ S ∧ Window.shift i ≤ x then Window.weight i else 0

open Classical in
def raw (S : Set Nat.Primes) (x : ℝ) : ℝ :=
  ∑' i : PPIdx, if i.1 ∈ S ∧ Window.shift i ≤ x then Window.logp i.1 else 0

namespace Scalar

def one : Table where
  a _ := 1
  bound _ := by norm_num

def X (s : ℂ) : ℂ :=
  letI : IsGalois ℚ ℚ := IsGalois.self ℚ
  Zeta.xi ℚ (s + 1 / 2)

def D (s : ℂ) : ℂ := X s * (s - 1 / 2)

def g (s : ℂ) : ℂ :=
  letI : IsGalois ℚ ℚ := IsGalois.self ℚ
  deriv (Zeta.regular ℚ) s / Zeta.regular ℚ s

def num (s : ℂ) : ℂ :=
  letI : IsGalois ℚ ℚ := IsGalois.self ℚ
  (X s * g (s + 1 / 2) - deriv (Zeta.xi ℚ) (s + 1 / 2)) * (s - 1 / 2) + X s

def a (S : Set Nat.Primes) (s : ℂ) : ℂ :=
  num s - D s * (one.hi S).tone s

def b (s : ℂ) : ℂ :=
  (tentMoment : ℂ) * (X s + D s / (s + 1 / 2))

def rhs (S : Set Nat.Primes) (s : ℂ) : ℂ :=
  a S s * moment s - b s

def polar (s : ℂ) (x : ℝ) : ℂ :=
  (tentMoment : ℂ) * (Complex.exp (-(s - 1 / 2) * (x : ℂ)) +
    Complex.exp (-(s + 1 / 2) * (x : ℂ)))

end Scalar

def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : Polynomial ℤ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

def basePow (p : Nat.Primes) (s : ℂ) : ℂ := (p.val : ℂ) ^ (-s)

def den (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (lp E p).eval₂ (Int.castRingHom ℂ) (basePow p s)

def Nice (E : WeierstrassCurve ℚ) (p : Nat.Primes) (θ : ℝ) : Prop :=
  ∀ s : ℂ, den E p s =
    1 - ((2 * Real.sqrt (p.val : ℝ) * Real.cos θ : ℝ) : ℂ) * basePow p s +
      (p.val : ℂ) * (basePow p s) ^ 2

def angles (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : Table where
  a q := S.indicator (fun p => 2 * Real.cos ((q.k : ℝ) * θ p)) q.p
  bound q := by
    unfold Set.indicator
    split
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
    · norm_num

def pitch (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (s : ℂ) : ℂ :=
  xlap (Window.K S θ) s / moment s + ((angles S θ).hi S).tone s

def shortCurve (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, a, b⟩

def curveTrace (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)

def Admissible (W : WeierstrassCurve ℤ) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.Δ ≠ 0

class ScalarKernelTheory : Prop where
  patch_bound : ∀ (S : Set Nat.Primes), Sᶜ.Finite → PNT.Effective →
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, patchMass S d ≤ C * Real.exp (d / 2)
  z_poly : ∀ (S : Set Nat.Primes), Sᶜ.Finite → PNT.Effective → polyBound (Window.Z S)
  cleared : ∀ (S : Set Nat.Primes), Sᶜ.Finite → polyBound (Window.Z S) →
    ∀ {s : ℂ}, 0 < s.re → Scalar.D s * xlap (Window.Z S) s = Scalar.rhs S s
  lap_bounded : ∀ (S : Set Nat.Primes), Sᶜ.Finite → polyBound (Window.Z S) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), |lap (Window.Z S) σ| ≤ C
  kernel_facts : ∀ (S : Set Nat.Primes), PNT.Effective → Sᶜ.Finite → KernelFacts S

class ContinuedScoresTheory : Prop where
  continued_scores : ∀ (E : WeierstrassCurve ℚ) (S : Set Nat.Primes)
    (θ : Nat.Primes → ℝ) (r : ℕ),
    Sᶜ.Finite → RadialScores S θ r → (∀ p ∈ S, Nice E p (θ p)) →
    ∃ L : ℂ → ℂ, Continued E L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ Estimate L r

class WindowToUpperRootsTheory : Prop where
  strip_of_radial : (∀ E : WeierstrassCurve ℚ, E.IsElliptic → Radial E) → StripZeroFreeProp
  deficit_of_radial : (∀ E : WeierstrassCurve ℚ, E.IsElliptic → Radial E) → RadialDeficitProp
  upper_of_arithmetic_and_completion : CompletionExistence → Arithmetic → ER.Upper
  rank_upper_of_arithmetic : CompletionExistence → Arithmetic → RankUpperRationalProp

end Conjectures.Bsd.ErUpperMegaB.HW

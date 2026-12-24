import Mathlib

/-!
Signature-only zero-command export pack for verified EllipticRank and
HeckeWeil building blocks (E1 digamma series, standard normal Mills excess
moments, angular window cone and rear energy, and Helly particle pinning).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/E1/Digamma.lean:155-199
- OAI/NumberTheory/HeckeWeil/M/Gauss/Mills.lean:16-140
- OAI/NumberTheory/HeckeWeil/Window/Profile.lean:17-59
- OAI/NumberTheory/HeckeWeil/Window/Rear.lean:18-59
- OAI/NumberTheory/EllipticRank/Particle/Ledger.lean:14-39
- OAI/NumberTheory/EllipticRank/Particle/Pin.lean:15-18
-/

noncomputable section

namespace Conjectures.Bsd.ErZeroMacro

namespace E1

/-- Series term for the logarithmic derivative of `Complex.Gammaℝ`. -/
def gammaCoeff (s : ℂ) (n : ℕ) : ℂ :=
  (2 + 2 * (n : ℂ))⁻¹ - (s + 2 * (n : ℂ))⁻¹

/-- Baseline constant `(logDeriv Gamma 1 - log pi) / 2`. -/
def gammaBase : ℂ :=
  (logDeriv Complex.Gamma 1 - Complex.log (Real.pi : ℂ)) / 2

end E1

namespace Gauss

/-- Standard normal probability density. -/
def dens : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1

/-- Standard normal upper tail probability. -/
def tail (t : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t)

/-- Upper-tail excess moment of order `n` above threshold `t`. -/
def excess (t : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ici t, (x - t) ^ n ∂ProbabilityTheory.gaussianReal 0 1

end Gauss

namespace Win

/-- Normalized top angle cell `[0, 1]`. -/
def cell : Set ℝ := Set.Icc 0 1

/-- Angular anchor profile on `cell`. -/
structure IsTap (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  convex : ConvexOn ℝ cell g
  continuous : ContinuousOn g cell

/-- Momentum point at radius `r` and angle `θ`. -/
def mom (r θ : ℝ) : ℝ × ℝ := (r, r * θ)

/-- Polar log-slope and angle coordinates away from the vertex. -/
def polar (z : ℝ × ℝ) : ℝ × ℝ := (-Real.log z.1, z.2 / z.1)

/-- Momentum cone over an angle set `S`, including the vertex `0`. -/
def cone (S : Set ℝ) : Set (ℝ × ℝ) :=
  {z | z = 0 ∨ (0 < z.1 ∧ z.2 / z.1 ∈ S)}

/-- Homogeneous energy associated to a temperature profile `f`. -/
def energy (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * f (polar z)

/-- Angular rear temperature extended constantly along log-slope. -/
def rear (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f z.2

end Win

namespace Particle

/-- Cost-coordinate vector indexed by `X`. -/
abbrev Point (X : Type) := X → ℝ

/-- Closed convex constraint region in cost space. -/
structure Cell (X : Type) where
  zone : Set (Point X)
  closed : IsClosed zone
  convex : Convex ℝ zone

/-- Collection of closed convex constraint cells. -/
abbrev Ledger (X : Type) := Set (Cell X)

/-- Compact convex feasible domain in cost space. -/
structure Desk (X : Type) where
  domain : Set (Point X)
  compact : IsCompact domain
  convex : Convex ℝ domain

namespace Desk

variable {X : Type} (D : Desk X)

/-- Intersection of `D.domain` with finitely many ledger cells. -/
def locus (s : Finset (Cell X)) : Set (Point X) :=
  D.domain ∩ {x | ∀ c ∈ s, x ∈ c.zone}

/-- Predicate `P` deduced from at most `n` cells of `L`. -/
def Ded (L : Ledger X) (n : ℕ) (P : Point X → Prop) : Prop :=
  ∃ s : Finset (Cell X), (s : Set (Cell X)) ⊆ L ∧ s.card ≤ n ∧ ∀ x ∈ D.locus s, P x

/-- Every subset of at most `n` cells from `L` leaves a nonempty locus. -/
def Viable (L : Ledger X) (n : ℕ) : Prop :=
  ¬ D.Ded L n (fun _ => False)

/-- A single cell in `L` pins all coordinates in `s` to `v`. -/
def Pins (L : Ledger X) (s : Finset X) (v : Point X) : Prop :=
  D.Ded L 1 (fun x => ∀ f ∈ s, x f = v f)

end Desk

end Particle

end Conjectures.Bsd.ErZeroMacro

theorem Conjectures.Bsd.ClosureExportErZeromacro (n : ℕ) : 107 ∣ n ^ 107 - n := by
  have : Fact (Nat.Prime 107) := ⟨by decide⟩
  have hle : n ≤ n ^ 107 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 107 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

import Mathlib
import Conjectures.Bsd.ClosureFieldFull

/-!
Pure signature-only core for the sampling palettes and the finite-support measure
calculus shared by Echo.Audible and the Pas.Pulse audit
(OAI.NumberTheory.RankCircuits.SQ.Sampling.Reduced, .Principal, SQ.Units, and
NSA.FMeasure).

Reuses the merged palette vocabulary of ClosureFieldFull (bits, Full) without
restating it.

Covers: lifted coverage Covers, finite-support nonnegative measures FMeasure with
mass, point weights and support, and the sweet-spot proposition
EchoSamplingFMeasureProp.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsV1.Echo

open OAI.NumberTheory.RankCircuits.SQ.Sampling

/-- A list lifts a coverage along a ring map: every target is the image of a bit
combination of the list. -/
def Covers {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (l : List A) : Prop :=
  ∀ x, ∃ y ∈ bits 1 l, f y = x

/-- A finite-support nonnegative measure, given as a positive linear functional. -/
structure FMeasure (I : Type*) where
  eval : (I → ℝ) → ℝ
  eval_add (f g : I → ℝ) : eval (fun i => f i + g i) = eval f + eval g
  eval_mul (a : ℝ) (f : I → ℝ) : eval (fun i => a * f i) = a * eval f
  mono {f g : I → ℝ} : (∀ i, f i ≤ g i) → eval f ≤ eval g
  finite_support : ∃ s : Finset I, ∀ f g : I → ℝ, (∀ i ∈ s, f i = g i) → eval f = eval g

namespace FMeasure

variable {I : Type*} (μ : FMeasure I)

/-- Total mass. -/
def mass : ℝ := μ.eval (fun _ => 1)

open Classical in
/-- Point weight. -/
def weight (i : I) : ℝ := μ.eval fun x => if i = x then 1 else 0

open Classical in
/-- Support: points of nonzero weight inside the chosen finite support. -/
def supp : Finset I := μ.finite_support.choose.filter (fun i => μ.weight i ≠ 0)

end FMeasure

/-- Sweet-spot target (SQ sampling plus FMeasure calculus, about 500 to 900 lines):
finite reduced rings and finite principal ideal rings have short full palettes,
with unit palettes when two is a unit; full palettes lift along surjections; and
finite-support measures are weighted sums over their support, have nonempty
support exactly when the mass is positive, satisfy Fubini and Cauchy-Schwarz, and
are determined by their point weights. -/
def EchoSamplingFMeasureProp : Prop :=
  (∀ (A : Type) [CommRing A] [Finite A] [IsReduced A] (k : ℕ),
      Nat.card A ≤ 2 ^ (2 ^ k) → ∃ l : List A, l.length = 3 * k ∧ Full l) ∧
  (∀ (A : Type) [CommRing A] [Finite A] [IsPrincipalIdealRing A] (k : ℕ),
      Nat.card A ≤ 2 ^ (2 ^ k) → ∃ l : List A, l.length = 4 * k ∧ Full l) ∧
  (∀ (A : Type) [CommRing A] [Finite A] [IsPrincipalIdealRing A], IsUnit (2 : A) →
      ∀ k : ℕ, Nat.card A ≤ 2 ^ (2 ^ k) →
      ∃ l : List Aˣ, l.length = 8 * k ∧ Full (l.map Units.val)) ∧
  (∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B), Function.Surjective f →
      ∀ l : List B, Full l → ∃ d : List A, d.length = l.length ∧ Covers f d) ∧
  (∀ (I : Type) (μ : FMeasure I) (f : I → ℝ),
      μ.eval f = ∑ i ∈ μ.supp, μ.weight i * f i) ∧
  (∀ (I : Type) (μ : FMeasure I), μ.supp.Nonempty ↔ 0 < μ.mass) ∧
  (∀ (I J : Type) (μ : FMeasure I) (ν : FMeasure J) (f : I → J → ℝ),
      μ.eval (fun i => ν.eval (f i)) = ν.eval (fun j => μ.eval (fun i => f i j))) ∧
  (∀ (I : Type) (μ : FMeasure I) (f g : I → ℝ),
      μ.eval (fun i => f i * g i) ^ 2 ≤
        μ.eval (fun i => f i ^ 2) * μ.eval (fun i => g i ^ 2)) ∧
  (∀ (I : Type) (μ ν : FMeasure I), (∀ i, μ.weight i = ν.weight i) → μ = ν)

end Conjectures.Bsd.UpperAirSubsV1.Echo

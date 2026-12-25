import Conjectures.Bsd.ClosureUpperAirSubsV1.M01VeloLabels

/-!
Pure signature-only core for the Torque velocity tilt and push layers
(OAI.NumberTheory.RankCircuits.Torque.Velocity.Tilt and .Push), feeding
Por.Motion and Collision.Compass.

Covers: label-linear functionals LL, tilts (concave modular potentials), active
tilts on a plane, shrinking maps, pushes, and the sweet-spot proposition
VeloTiltPushProp.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsV1.Velo

open OAI.NumberTheory.RankCircuits.Velo

/-- Linearity of a label functional on PL labels. -/
structure LL (L : Label → ℝ) : Prop where
  add {f g : Label} : PL f → PL g → L (fun z => f z + g z) = L f + L g
  scale {f : Label} : PL f → ∀ a : ℝ, L (fun z => a * f z) = a * L f

/-- A tilt: a normalized potential that is concave along kit segments and
supermodular for the lattice operations. -/
structure Tilt {P : Type*} [Lattice P] [Zero P] [Kit P] (b : P → ℝ) : Prop where
  zero : b 0 = 0
  conc (x y : P) {t : ℝ} : UnitSeg t → (1 - t) * b x + t * b y ≤ b (seg x y t)
  modular (x y : P) : b x + b y ≤ b (x ⊓ y) + b (x ⊔ y)

/-- A potential is active on a plane when it is label-linear after rendering. -/
abbrev Plane.Active {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)
    (b : P → ℝ) : Prop :=
  LL (fun f => b (A.render f))

/-- A monotone map that does not increase the kit distance. -/
structure Shrinks {P : Type*} [Lattice P] [Zero P] [Kit P]
    {Q : Type*} [Lattice Q] [Zero Q] [Kit Q] (T : P → Q) : Prop where
  mono : Monotone T
  bound (x y : P) : D (T x) (T y) ≤ D x y

/-- A push along a potential with constant displacement K. -/
structure Push {P : Type*} [Lattice P] [Zero P] [Kit P]
    (b : P → ℝ) (T : P → P) (K : ℝ) : Prop extends Shrinks T where
  fixed (x : P) : D (T x) x = K
  upper (x y : P) : D (T x) y ≤ D x y + K + 2 * (b x - b y)

/-- Sweet-spot target (Velocity Tilt plus Push on top of the label layer, about
600 to 1,000 lines): the rendered trace is label-linear; a tilt that is even along
the two axes and the vertical shift is active; a tilt dominating a label-linear
functional agrees with it; and an active push is isometric on rendered labels and
commutes with max, min, and kit segments. -/
def VeloTiltPushProp : Prop :=
  ∀ (P : Type) [Lattice P] [Zero P] [Kit P] (A : Plane P),
    LL (fun f => tr (A.render f)) ∧
    (∀ b : P → ℝ, Tilt b →
      (∀ t : ℝ, 0 ≤ b (A.base (t, 0)) + b (A.base (-t, 0))) →
      (∀ t : ℝ, 0 ≤ b (A.base (0, t)) + b (A.base (0, -t))) →
      (∀ t : ℝ, 0 ≤ b (shift 0 t) + b (shift 0 (-t))) →
      A.Active b) ∧
    (∀ b : P → ℝ, Tilt b → ∀ L : Label → ℝ, LL L →
      (∀ f : Label, PL f → L f ≤ b (A.render f)) →
      ∀ f : Label, PL f → b (A.render f) = L f) ∧
    (∀ (b : P → ℝ) (T : P → P) (K : ℝ), Push b T K → A.Active b →
      ∀ f g : Label, PL f → PL g →
        D (T (A.render f)) (T (A.render g)) = D (A.render f) (A.render g) ∧
        T (A.render (fun z => max (f z) (g z))) = T (A.render f) ⊔ T (A.render g) ∧
        T (A.render (fun z => min (f z) (g z))) = T (A.render f) ⊓ T (A.render g) ∧
        ∀ t : ℝ, UnitSeg t →
          T (A.render (fun z => (1 - t) * f z + t * g z)) =
            seg (T (A.render f)) (T (A.render g)) t)

end Conjectures.Bsd.UpperAirSubsV1.Velo

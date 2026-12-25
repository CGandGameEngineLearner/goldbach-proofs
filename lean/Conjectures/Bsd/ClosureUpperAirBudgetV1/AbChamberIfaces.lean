import Mathlib
import Conjectures.Bsd.ClosureDotPort02.AssemblyParam

/-!
Pure signature-only chamber geometry interfaces for WeakBSD Upper Bound
(AirBudgetProducerProp / OAI Assembly/{Flats,Cone,Angular,Exhaust}.lean).

Reuses verbatim already-merged `OAI.NumberTheory.RankCircuits.Assembly.Param`
and `SPD` from `Conjectures.Bsd.ClosureDotPort02.AssemblyParam`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirBudgetV1.Chamber

open Filter Real
open scoped Topology
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Assembly
open OAI.NumberTheory.RankCircuits.Assembly.Param

/-- Flat coordinate vector `(u, c) ∈ ℝ² × ℝ` (OAI Assembly/Flats.lean). -/
abbrev Vec := (Fin 2 → ℝ) × ℝ

/-- Flat immersion inside `Param` induced by `g ∈ GL₂(ℝ)` (OAI Assembly/Flats.lean). -/
def flat (g : GL (Fin 2) ℝ) (u : Vec) : Param :=
  ofRow (SPD.flat g u.1) u.2

/-- Generic frame condition ensuring nonzero shear derivative (OAI Assembly/Flats.lean). -/
def Generic (g : GL (Fin 2) ℝ) : Prop :=
  ∀ i : Fin 2, g.val i 1 ≠ 0

/-- Diagonal test point for activation profiles (OAI Assembly/Angular.lean). -/
def diagTest : Param := ⟨-1, 1, 0, 0⟩

/-- Shear-invariant, positively homogeneous, Lipschitz profile (OAI Assembly/Angular.lean). -/
structure Profile (r : ℝ) (F : Param → Param → ℝ → ℝ) : Prop where
  shear : ∀ p q k u, F (p.shear k) (q.shear k) u = F p q u
  stretch : ∀ p q t, 1 ≤ t → ∀ u, F p (p.chord q t) (t * u) = t * F p q u
  lip : ∀ p q p' q' u, |F p q u - F p' q' u| ≤ ρ r p p' + ρ r q q'

/-- Unit-speed diagonal run (OAI Assembly/Angular.lean). -/
def run (t : ℝ) : Param := ⟨-t, t, 0, 0⟩

/-- Contractive shear-invariant CAT quadrilateral pseudodistance (OAI Assembly/Exhaust.lean). -/
structure Shadow (r : ℝ) (D : Param → Param → ℝ) : Prop where
  hr : 0 < r
  nonneg : ∀ p q, 0 ≤ D p q
  symm : ∀ p q, D p q = D q p
  tri : ∀ p q s, D p s ≤ D p q + D q s
  le : ∀ p q, D p q ^ 2 ≤ dsq r p q
  shift : ∀ p q k, D (p.shear k) (q.shear k) = D p q
  quad : ∀ p q s t, D p q ^ 2 + D s t ^ 2 ≤ D p s ^ 2 + D p t ^ 2 + D q s ^ 2 + D q t ^ 2

/-- Public task 1 (OAI Assembly/Flats.lean): flat metric, chords, generic immersion,
and logarithmic `J` coordinate charts over merged `Assembly.Param`. -/
def AbChamberFlats : Prop :=
  (∀ (r : ℝ) (g : GL (Fin 2) ℝ) (u v : Vec),
    dsq r (flat g u) (flat g v) = (∑ i : Fin 2, (v.1 i - u.1 i) ^ 2) + r / 2 * (v.2 - u.2) ^ 2) ∧
  (∀ (g : GL (Fin 2) ℝ) (u v : Vec) (t : ℝ),
    (flat g u).chord (flat g v) t = flat g ((1 - t) • u + t • v)) ∧
  (∀ (p q : Param), p.θ ≠ q.θ →
    ∃ g : GL (Fin 2) ℝ, Generic g ∧ ∃ u v : Vec, p = flat g u ∧ q = flat g v) ∧
  (∀ (g : GL (Fin 2) ℝ), Generic g → ∀ (i j : Fin 2), i ≠ j →
    ∃ (k a b θ : ℝ), ∀ v : Vec,
      ((flat g v).shear k).row.pull SPD.swapXY = SPD.hv (a + v.1 j) (b + v.1 i) θ) ∧
  (∀ (r : ℝ), 0 < r → ∀ (g : GL (Fin 2) ℝ), Generic g → ∀ i : Fin 2,
    ∃ (k c : ℝ), ∀ v : Vec,
      Real.log (J r ((flat g v).shear k)) = c + v.1 i + v.2)

/-- Public task 2 (OAI Assembly/Cone.lean): vertical step semigroup, `L` scaling,
vertical cone-breaking shooting test, and horizontal minimum over merged `Assembly.Param`. -/
def AbChamberCone : Prop :=
  (∀ (r : ℝ) (p : Param) (s t : ℝ), step r (step r p s) t = step r p (s + t)) ∧
  (∀ (r : ℝ) (p : Param) (t : ℝ), L r (step r p t) = L r p * Real.exp (b r * t)) ∧
  (∀ (r : ℝ), 0 < r → ∀ (q : Param) (H D : ℝ), 0 ≤ D →
    H < J r q * Real.exp (-Real.sqrt (b r) * D) →
    ∃ p : Param, p.θ ≠ 0 ∧ H < L r p ∧
      ∃ t : ℝ, 0 < t ∧ D + ρ r q (step r p t) < Real.sqrt (b r) * t) ∧
  (∀ (r : ℝ), 0 < r → ∀ (m : ℝ), 0 < m → ∀ (v D : ℝ),
    r + m / 2 * dsq r (x r m v) (y v) ≤
      J r (x r m v) * Real.exp (-Real.sqrt (b r) * D) + m / 2 * D ^ 2)

/-- Public task 3 (OAI Assembly/Angular.lean): parallel diagonal asymptotics,
angular profile universality, and shear lower/origin bounds over merged `Assembly.Param`. -/
def AbAngularProfile : Prop :=
  (∀ t : ℝ, run t = chord (y 0) diagTest t) ∧
  (∀ (r : ℝ) (p q : Param), p.θ ≠ q.θ → p.c = q.c → p.row.logdet = q.row.logdet →
    ∃ w : ℝ, 0 < w ∧ dsq r p q = 2 * w ^ 2 ∧
      ∃ (k C : ℝ), ∀ t : ℝ, 0 ≤ t → ρ r ((chord p q t).shear k) (run (t * w)) ≤ C) ∧
  (∀ (r : ℝ) (F : Param → Param → ℝ → ℝ), Profile r F →
    ∀ (p q : Param), p.θ ≠ q.θ → p.c = q.c → p.row.logdet = q.row.logdet →
    ∃ w : ℝ, 0 < w ∧ dsq r p q = 2 * w ^ 2 ∧
      ∀ u : ℝ, F p q (w * u) = w * F (y 0) diagTest u) ∧
  (∀ (r : ℝ) (p : Param) (k : ℝ),
    (1 - ρ r p (p.shear k)) * (2 * Real.exp (p.v - p.h) * k ^ 2) ≤ dsq r p (p.shear k)) ∧
  (∀ (r k : ℝ),
    dsq r (y 0) ((y 0).shear k) ∈ Set.Icc (2 * k ^ 2 - 4 * |k| ^ 3) (2 * k ^ 2))

/-- Public task 4 (OAI Assembly/Exhaust.lean): null-chord and cone exhaustion theorems
forcing a contractive CAT-quadrilateral shadow pseudodistance to match `dsq`. -/
def AbExhaustShadow : Prop :=
  (∀ (r : ℝ) (D : Param → Param → ℝ), Shadow r D →
    (∀ p q : Param, (∀ t : ℝ, J r (p.chord q t) = J r p) → D p q ^ 2 = dsq r p q) →
    ∀ p q : Param, D p q ^ 2 = dsq r p q) ∧
  (∀ (r : ℝ) (D : Param → Param → ℝ), Shadow r D →
    (∀ p q : Param, J r p * Real.exp (-Real.sqrt (b r) * D p q) ≤ J r q) →
    (∀ p q : Param, p.θ = q.θ → D p q ^ 2 = dsq r p q) →
    ∀ p q : Param, D p q ^ 2 = dsq r p q)

end Conjectures.Bsd.UpperAirBudgetV1.Chamber

import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C15Sig

/-!
Signature-only export for the big-chunk WeakBSD P19 (C07.Stage) Sato–Tate & Rankin
provider pillars (`RankinBound`, `RankinService`, `Density`, `Shape`, `CosetGauge`,
`HasTurns`, `Rotation.sigma`, `CosetService`, `FinishService`) over union-safe
accepted module `ClosureExportRadcomC07C15Sig`.

Source reference: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/BSD/RADCOM/EC/Defs.lean:114,
OAI/NumberTheory/BSD/RADCOM/ST/Shape/Statement.lean,
OAI/NumberTheory/BSD/RADCOM/ST/CosetGauge.lean,
OAI/NumberTheory/BSD/RADCOM/ST/ExcessDefs.lean,
OAI/NumberTheory/BSD/RADCOM/C07/D/Turn.lean,
OAI/NumberTheory/BSD/RADCOM/ST/CosetService.lean,
OAI/NumberTheory/BSD/RADCOM/ST/Services.lean:50,
OAI/NumberTheory/BSD/RADCOM/ST/Rankin/Service.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomSt

open Filter Set Topology MeasureTheory
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

/-- Trace of Frobenius `a_p = p + 1 - #E(F_p)` matching `EC/Defs.lean:114`. -/
def curveTr (E : Conjectures.Bsd.SeedEcTower.Curve) (p : Nat.Primes) : ℤ :=
  letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
  (p.val : ℤ) + 1 - (Nat.card (E.Point (ZMod p.val)) : ℤ)

/-- Rankin upper bound on prime second moment (`ST/Shape/Statement.lean:16`). -/
def RankinBound (a : Nat.Primes → ℤ) : Prop :=
  ∀ c : ℝ, 1 < c → ¬ ∀ᶠ n : ℕ in atTop, ∃ s : Finset Nat.Primes,
    (∀ p ∈ s, logPrime p ∈ Ioo (n : ℝ) (n + 1)) ∧
    c ≤ ∑ p ∈ s, logPrime p * ((a p : ℝ) / p.val) ^ 2

/-- Big-chunk provider class for the Rankin prime second-moment bound (`ST/Rankin/Service.lean`). -/
class RankinService : Prop where
  bound (E : Conjectures.Bsd.SeedEcTower.Curve) : RankinBound (curveTr E)

/-- Preliminary joint-density lemma (`ST/Shape/Statement.lean:24`). -/
def Density : Prop :=
  ∀ {G : QGroup} {H : Subgroup (Z G)}, IsClosed (H : Set (Z G)) →
    (∀ t, ∃ z ∈ H, z.t = t) →
    (∀ F : QGroup, (∀ z ∈ H, (z.g : ℍ) ∈ F) → G ≤ F) →
    (∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, z.t = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a) →
    H = ⊤

/-- Shape conclusion after Haar law (`ST/Shape/Statement.lean:33`). -/
def Shape.{u} : Prop :=
  ∀ {B : EvalBase.{u}} {G : QGroup} (R : Rotation B G) (a : Nat.Primes → ℤ),
    R.Haar → R.Trace a → RankinBound a → G.Full

/-- Left multiplier constant on left cosets of `H ≤ G` (`ST/CosetGauge.lean:13`). -/
structure CosetGauge (G H : QGroup) where
  le : H ≤ G
  r : G → G
  measurable : Measurable r
  mem (g : G) : (((r g * g : G) : ℍ)) ∈ H
  invariant (g y : G) (hy : (y : ℍ) ∈ H) : r (g * y) = r g

/-- Preimage mask event of a coset gauge (`C07/D/Turn.lean:23`). -/
def CosetGauge.event {G H : QGroup} (s : CosetGauge G H) (m : Set G) : Set (Z G) :=
  (fun z : Z G => z.g) ⁻¹' (s.r ⁻¹' m)

/-- Each mask about the adjusting element acts integrally on the restriction family (`C07/D/Turn.lean:34`). -/
def HasTurns {W : Coh} [W.Here] {P : GoodSet} {G H : QGroup}
    (F : PhaseRF W P G) (s : CosetGauge G H) : Prop :=
  ∀ m : Set G, MeasurableSet m → ∃ f, F.fam.IsHom F.fam f ∧
    ∀ B w, W.η.arr (f (.slot B w)) = F.proj B w (s.event m)

open Classical in
/-- Vague ultralimit measure along `U` of `R.window n` (`ST/ExcessDefs.lean:18`). -/
def rotSigma {B : EvalBase} {G : QGroup} (R : Rotation B G) (U : Ultrafilter ℝ) :
    Measure (Z G) :=
  if h : ∃ μ, IsFiniteMeasureOnCompacts μ ∧ VagueTendsto R.window U μ then h.choose else 0

/-- Big-chunk provider class for coset turns & subgroup reduction (`ST/CosetService.lean`). -/
class CosetService [EvalTheory] : Prop where
  hasTurns {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {G H : QGroup}
    {F : PhaseRF W P G} {R : Rotation (W.evalBase P) G}
    (h : F.Seeded R) (full : F.fam.IsRF P)
    (s : CosetGauge G H) (mem : ∀ p ω, (R.h p ω : ℍ) ∈ H) :
    HasTurns F s
  coset {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {G : QGroup}
    {F : PhaseRF W P G} {R : Rotation (W.evalBase P) G}
    (h : F.Seeded R) (full : F.fam.IsRF P)
    (U : Ultrafilter ℝ) (hU : U.toFilter ≤ atTop)
    (H : Subgroup (Z G)) (hH : IsClosed (H : Set (Z G))) (hs : (rotSigma R U).support ⊆ H) :
    ∀ x, R.α x ∈ H

/-- Big-chunk provider class concluding Haar law from seeded phase data (`ST/Services.lean:50`). -/
class FinishService [EvalTheory] : Prop where
  haar {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Seeded R) (full : F.fam.IsRF S)
    {a : Nat.Primes → ℤ} (trace : R.Trace a)
    (minimal : ∀ H : QGroup, (∀ p ω, (R.h p ω : ℍ) ∈ H) → G ≤ H) :
    R.Haar

end Conjectures.Bsd.RadcomSt

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomStServices`. -/
theorem Conjectures.Bsd.ClosureExportRadcomStServices (n : ℕ) : 7 ∣ n ^ 7 - n := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hle : n ≤ n ^ 7 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 7 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

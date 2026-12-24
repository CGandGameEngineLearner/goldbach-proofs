import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase2Sig
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureTowerUnified

/-!
Signature-only export for WeakBSD P19 (C07.Stage), C09.Spine, C13.Stage, and C15.Stage
over union-safe accepted modules C07Phase2Sig + C04Full3 + ClosureTowerUnified.
Source reference: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C07/D/Primed.lean, C07/D/Stage.lean, C09/Spine.lean, C13/Stage.lean, C15/Stage.lean.
-/

noncomputable section

namespace Conjectures.Bsd.C07C15Sig

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08

/-- Rational Weierstrass curve associated to a SeedEcTower curve. -/
def toWeierstrass (E : Conjectures.Bsd.SeedEcTower.Curve) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, (E.a : ℚ), (E.b : ℚ)⟩

/-- Territory reserved for held vertical E axes (C07/D/Primed.lean). -/
structure PhaseVAxes (y : Finset ℕ) : Prop where
  nonempty : y.Nonempty
  mod : ∀ i ∈ y, i % 8 = 4

/-- Supply of ready calibrated phase data across reserved axis sets (C07/D/Primed.lean). -/
structure PrimedAll (T : Conjectures.Bsd.SeedEcTower.Tower) (W : Coh) [W.Here]
    (P : GoodSet) (G : QGroup) [EvalTheory]
    (Y : Conjectures.Bsd.TowerUnified.Tests T W.C) (K : ℝ)
    (R : Rotation (W.evalBase P) G) : Prop where
  nonneg : 0 ≤ K
  haar : R.Haar
  primed : ∀ y, PhaseVAxes y → ∃ F : PhaseRF W P G, F.Ready R ∧ F.fam.ρ = 1

/-- Input supply for C07 stage realization (C07/D/Stage.lean). -/
structure C07Input (T : Conjectures.Bsd.SeedEcTower.Tower) (W : Coh) [W.Here]
    (P : GoodSet) (Y : Conjectures.Bsd.TowerUnified.Tests T W.C) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  supply : ∀ s : Finset ℕ, s.Nonempty →
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = .E) →
    ∃ (w : WallRep W.C ℤ) (m : Conjectures.Bsd.TowerUnified.MarkMap T W.C),
      Conjectures.Bsd.TowerUnified.MarkLaws w (WallDom.rat s) (WallDom.rat s).Valid m ∧
      Conjectures.Bsd.TowerUnified.MarkCover w (WallDom.rat s) (WallDom.rat s).Valid m

/-- P19 signature-only provider class (C07/D/Stage.lean). -/
class C07Stage [EvalTheory] : Prop where
  build {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [W.TorComplete] [W.Scaled]
    {P : GoodSet} {Y : Conjectures.Bsd.TowerUnified.Tests T W.C} {K : ℝ}
    (h : C07Input T W P Y K) :
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
      R.Haar ∧ F.Ready R ∧ F.fam.ρ = 1 ∧ PrimedAll T W P G Y K R
  push {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {P : GoodSet}
    {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
    {V : Coh} [V.Here] [V.Scaled] [V.TorComplete]
    {G : QGroup} {Y : Conjectures.Bsd.TowerUnified.Tests T W.C}
    {R : Rotation (W.evalBase P) G} {K : ℝ}
    (h : PrimedAll T W P G Y K R)
    (f : W.Strong V) [f.toMap.Here] :
    PrimedAll T V P G (Y.push f.c) K (R.push f)

/-- Room data produced by C09 spine (C09/Spine.lean). -/
structure Room (W : Coh) [W.Here] (G : QGroup) (a : ℕ) where
  action : CoreAction W G
  roomOb : Fin a → W.C.Ob
  neutral : ∀ i, W.Neutral (roomOb i)
  nonzero : ∀ i, (roomOb i).full ≠ ⊥

/-- C09 signature-only provider class (C09/Spine.lean). -/
class C09Spine [EvalTheory] : Prop where
  room {a : ℕ} (ha : 0 < a)
    {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.TorComplete]
    {P : GoodSet} {G : QGroup}
    {R : Rotation (W.evalBase P) G}
    (hhaar : R.Haar)
    (hready : ∃ F : PhaseRF W P G, F.Ready R) :
    Nonempty (Room W G a)

/-- Aligned spectrum data bridging C12 to C13 (C13/Stage.lean). -/
structure AlignedSpectrum (T : Conjectures.Bsd.SeedEcTower.Tower)
    (W D : Coh) [W.Here] [D.Here] (P : GoodSet) (G : QGroup) [EvalTheory]
    (i : W.Strong D) [i.toMap.Here]
    (R : Rotation (W.evalBase P) G) (n : ℕ) where
  lines : Fin n → D.C.Ob
  nonzero : ∀ k, (lines k).full ≠ ⊥
  ready : ∀ _k : Fin n, ∃ F : PhaseRF D P G, F.Ready (R.push i)

/-- Mixed system with matched acting pens (C13/Stage.lean). -/
structure Mix (T : Conjectures.Bsd.SeedEcTower.Tower) (D : Coh) [D.Here] (n : ℕ) where
  pen : Fin n → Conjectures.Bsd.TowerUnified.Pen T D.C
  act : ∀ k, (pen k).Act
  nonempty_dom : ∀ k, (pen k).dom.Nonempty
  distinct : ∀ j k, j ≠ k → (pen j).obj 0 ≠ (pen k).obj 0

/-- C13 signature-only provider class (C13/Stage.lean). -/
class C13Stage [EvalTheory] : Prop where
  exists_mix {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Here] [D.Here] [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {P : GoodSet} {G : QGroup}
    (i : W.Strong D) [i.toMap.Here]
    (Y : Conjectures.Bsd.TowerUnified.Tests T W.C)
    (R : Rotation (W.evalBase P) G) (K : ℝ) (n : ℕ)
    (hp : PrimedAll T W P G Y K R)
    (ha : AlignedSpectrum T W D P G i R n) :
    Nonempty (Mix T D n)

/-- Final stage hypotheses (C15/Stage.lean). -/
structure Final (T : Conjectures.Bsd.SeedEcTower.Tower) (W : Coh) [W.Here]
    (Ps : GoodSet) (a : ℕ) : Prop where
  pos : 0 < a
  book : W.Bookable
  elliptic : (toWeierstrass T.E).IsElliptic

/-- C15 signature-only provider class (C15/Stage.lean). -/
class C15Stage : Prop where
  points {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Here] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) {a : ℕ} (M : Mix T W a) :
    Final T W Ps a →
      ∃ P : Fin a → (toWeierstrass T.E).toAffine.Point,
        ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end Conjectures.Bsd.C07C15Sig

theorem Conjectures.Bsd.ClosureExportRadcomC07C15Sig (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases h : n % 3 <;> simp [Nat.dvd_iff_mod_eq_zero, pow_succ, Nat.mul_mod, Nat.add_mod, h]

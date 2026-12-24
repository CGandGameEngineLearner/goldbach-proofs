import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureTowerUnified
import Conjectures.Bsd.ClosureExportRadcomC06Ext4
import Conjectures.Bsd.ClosureExportRadcomC06Ext5

/-!
Signature-only export for the self-contained WeakBSD P05 (C06.Stage / C06/StageProof.lean)
pillars over union-safe accepted modules C04Full3 + ClosureTowerUnified + C06Ext4 + C06Ext5
(avoiding CatMaps2/CatDiagramOps so this module stays union-safe with both P04P05Sig and
StServices/BookV2).

Exports under `Conjectures.Bsd.C06StageSig`:
- `CurveGood` (EC/Defs.lean:72)
- `CouplingSpecs`, `CouplingInput`, `CouplingInputTheory` (C05/Coupling/Input.lean + InputTask.lean)
- `Shape`, `Face`, `Face.supp`, `Face.shape`, `Face.rv`, `Face.diag`, `Face.Maps` (C06/Orientation/Face.lean)
- `FullScale` (Cat/FullScale.lean)
- `sfStep`, `sfDiff`, `sfGap` (C06/Frame/Raw.lean:11-24)

Skipped pillars (each pulls >300 lines of unexported transitive types):
- `Paired.Theory` & `PacketRF.VMarkSeed` (pull unexported `VMark`, `SF.Seed`, `Coh.Coords`, `Coh.N`)
- `Ori.Orientation` / `AlignTheory` / `SynthesisTheory` (pull `Tests.Good`/`Tagged`, `Sheet.Sat`, `SF.Seed`)
- `SplittingTheory` & `Coh.NSatTheory` (pull `Coh.N`, `Label`/`ArrMetric`, `Splitting`, `Sheet.Sat`)

Source reference: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.C06StageSig

open Filter
open scoped Quaternion
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.TowerUnified

/-- Good-reduction prime predicate on short integral Weierstrass curves (EC/Defs.lean:72). -/
def CurveGood (E : Conjectures.Bsd.SeedC06.Curve) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬(p.val : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2

/-- Auxiliary wall sections and properties of finite-level section spaces (C05/Coupling/Input.lean). -/
structure CouplingSpecs (T : Conjectures.Bsd.SeedEcTower.Tower)
    (c : Conjectures.Bsd.SeedEcTower.Color) (σ : ℕ → Wall ℤ → T.A) : Prop where
  level_le {s : Finset ℕ} {A : SeedC03.HMat ℕ} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) → (WallDom.rat s).Valid A →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter,
      T.level D (HMatEquiv ℕ A) ≤ T.H (HMatEquiv ℕ A)
  exhaust {s : Finset ℕ} {A : SeedC03.HMat ℕ} {u : T.A} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) → (WallDom.rat s).Valid A →
    u ∈ T.H (HMatEquiv ℕ A) →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter, u ∈ T.level D (HMatEquiv ℕ A)
  mul {s : Finset ℕ} {A B : SeedC03.HMat ℕ} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) →
    (WallDom.rat s).Valid A → (WallDom.rat s).Valid B →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter,
      ∀ u ∈ T.level D (HMatEquiv ℕ A), ∀ v ∈ T.level D (HMatEquiv ℕ B),
        u * v ∈ T.level D (HMatEquiv ℕ (A + B))
  dim {s : Finset ℕ} {A : SeedC03.HMat ℕ} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) → (WallDom.rat s).Valid A →
    A.PosDefOn s →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter,
      (Module.finrank Conjectures.Bsd.SeedEcTower.KB (T.level D (HMatEquiv ℕ A)) : ℝ) =
        ((D : ℕ) : ℝ) ^ (2 * s.card) * (A.restr s).det
  cover {s : Finset ℕ} {A B G : SeedC03.HMat ℕ} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) →
    (WallDom.rat s).Valid A → (WallDom.rat s).Valid B → (WallDom.rat s).Valid G →
    A.PosDefOn s → 0 ≤ B → 0 ≤ G →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter,
      ∀ u ∈ T.level D (HMatEquiv ℕ B), ∀ v ∈ T.level D (HMatEquiv ℕ G), T.Bpf u v →
      ∀ h ∈ T.level D (HMatEquiv ℕ (A + B + G)),
      ∃ f ∈ T.level D (HMatEquiv ℕ (A + B)),
      ∃ g ∈ T.level D (HMatEquiv ℕ (A + G)),
        h = v * f + u * g
  wall {s : Finset ℕ} {p : Wall ℤ} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) → (WallDom.rat s).Step p →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter,
      σ D p ∈ T.level D (HMatEquiv ℕ p.wt)
  zero {s : Finset ℕ} {p : Wall ℤ} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) → (WallDom.rat s).Step p →
    p.t = 0 →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter, σ D p = 1
  add {s : Finset ℕ} {p q : Wall ℤ} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) →
    (WallDom.rat s).Step p → (WallDom.rat s).Step q → p.Same q →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter, σ D (p + q) = σ D p * σ D q
  alt {s : Finset ℕ} {p q : Wall ℤ} :
    (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = c) →
    (WallDom.rat s).Step p → (WallDom.rat s).Step q → p.Alt q →
    ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter, T.Bpf (σ D p) (σ D q)
  triangle {i j : ℕ} :
    Conjectures.Bsd.SeedEcTower.color i = c →
    Conjectures.Bsd.SeedEcTower.color j = c → i ≠ j →
    ∀ (k : ℤ) (t : ℝ), RatReal t → 0 < t → t < 1 →
      let A : SeedC03.HMat ℕ := (4 : ℝ) • SeedC03.HMat.diagId {i, j}
      let p : Wall ℤ := ⟨SeedC03.QMat.unitRow i, k, t⟩
      let q : Wall ℤ := ⟨SeedC03.QMat.unitRow j, -k, 1 - t⟩
      let r : Wall ℤ := ⟨SeedC03.QMat.unitRow i + SeedC03.QMat.unitRow j, 0, 1⟩
      ∀ᶠ D in Conjectures.Bsd.SeedEcTower.divFilter,
        ∀ h ∈ T.level D (HMatEquiv ℕ (A - r.wt)),
          ∃ f ∈ T.level D (HMatEquiv ℕ (A - p.wt)),
          ∃ g ∈ T.level D (HMatEquiv ℕ (A - q.wt)),
            σ D r * h = σ D p * f + σ D q * g

/-- Coupling-input availability on a division tower (C05/Coupling/Input.lean:66). -/
class CouplingInput (T : Conjectures.Bsd.SeedEcTower.Tower) : Prop where
  exists_specs (c : Conjectures.Bsd.SeedEcTower.Color) : ∃ σ, CouplingSpecs T c σ

/-- Big-chunk provider class supplying CouplingInput for every tower with Laws, Levels, and Bridge
(C05/Coupling/InputTask.lean). -/
class CouplingInputTheory : Prop where
  input (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] :
    CouplingInput T

/-- Color shape of a face (C06/Orientation/Face.lean:20). -/
structure Shape where
  src : Conjectures.Bsd.SeedEcTower.Color
  tgt : Conjectures.Bsd.SeedEcTower.Color
  deriving DecidableEq

/-- Input and output axes of an oriented edge (C06/Orientation/Face.lean:13). -/
structure Face where
  a : ℕ
  b : ℕ
  ne : a ≠ b
  deriving DecidableEq

namespace Face

def supp (e : Face) : Finset ℕ := {e.a, e.b}

def shape (e : Face) : Shape :=
  ⟨Conjectures.Bsd.SeedEcTower.color e.a, Conjectures.Bsd.SeedEcTower.color e.b⟩

def rv (e : Face) : Face := ⟨e.b, e.a, e.ne.symm⟩

def diag (e : Face) (x y : ℝ) : SeedC03.HMat ℕ :=
  x • SeedC03.HMat.diagId {e.a} + y • SeedC03.HMat.diagId {e.b}

structure Maps (e f : Face) (σ : ℕ → ℕ) : Prop where
  a : σ e.a = f.a
  b : σ e.b = f.b

end Face

/-- Supply of objects for normalization at arbitrary real ranks (Cat/FullScale.lean:10). -/
class FullScale (C : Sheet) [C.Length] : Prop where
  has_scale (r : ℝ) : 0 ≤ r → ∃ X : C.Ob, X.rk = r

/-- Square increment with phase on first index (C06/Frame/Raw.lean:11). -/
def sfStep (i j : ℕ) (q : ℍ) : SeedC03.HMat ℕ :=
  (SeedC03.QMat.unitRow j + SeedC03.QMat.scalar q * SeedC03.QMat.unitRow i).sq

/-- Mixed difference at zero (C06/Frame/Raw.lean:15). -/
def sfDiff (f : SeedC03.HMat ℕ → ℝ) (A B : SeedC03.HMat ℕ) : ℝ :=
  f (A + B) + f 0 - f A - f B

/-- Sum of two mixed differences along a square (C06/Frame/Raw.lean:21). -/
def sfGap (f : SeedC03.HMat ℕ → ℝ) (i j m n : ℕ) (q : ℍ) : ℝ :=
  sfDiff f (sfStep i j q) (sfStep m n q) +
    sfDiff f (sfStep i j (-q)) (sfStep m n (-q))

end Conjectures.Bsd.C06StageSig

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomC06StageSig`. -/
theorem Conjectures.Bsd.ClosureExportRadcomC06StageSig (n : ℕ) : 11 ∣ n ^ 11 - n := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hle : n ≤ n ^ 11 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 11 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

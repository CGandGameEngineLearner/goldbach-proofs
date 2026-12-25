import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

/-!
Pure signature-only patch restoring the fixed ambient `GaugeSpec` parameter in
`Mix.Reaches` (fixing the quantifier bug in `ClosureExportRadcomMegaC14C15/MixCore.lean:397`,
where `map_ker` universally quantified `∀ (gs : GaugeSpec T.E)` instead of reusing the
fixed `gs` from `Mix.Action M gs`, matching upstream `OAI/NumberTheory/BSD/RADCOM/Mix/Restore.lean:28`).

Zero shadow definitions: reuses `SeedEcTower.Tower`, `SeedEcTower.HMat`, `SeedC03.Coh`,
`MegaC14C15.GaugeSpec`, `MegaC14C15.Mix`, `MegaC14C15.Sheet.Back`, `MegaC14C15.Sheet.arrFront`,
`MegaC14C15.LitMult.Adm`, and `MegaC14C15.hmatInner` verbatim.
-/

noncomputable section

namespace Conjectures.Bsd.LowerMixFixV1

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Arr)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back arrFront)

/-- Width-order small-step decomposition interface (`OAI/NumberTheory/BSD/RADCOM/Pencil/Core.lean`). -/
class PenSteps : Prop where
  walk {S : Finset ℕ} {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
      (h : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
      (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
        d ≤ q • HMat.diagId S → a ≤ u → u + d ≤ b → P u → P (u + d)) : P b
  bound {S : Finset ℕ} {a : HMat ℕ} (ha : a.On S) :
    ∃ q : ℚ, 0 < q ∧ a ≤ q • HMat.diagId S

/-- Fixed-gauge version of `MegaC14C15.Mix.Reaches`, matching upstream `Mix/Restore.lean:28`. -/
structure ReachesAt {T : Tower} {W : Coh} {a : ℕ} (gs : GaugeSpec T.E) (M : Mix T W a)
    (b : Mix.Frame a) (Q P : HMat ℕ) (s : Finset (Back W.G).Arr) : Prop where
  typed {f} : f ∈ s → Arr.On f (M.H b Q) (M.H b P)
  integral {f} : f ∈ s →
    W.Integral (M.obj b P) (M.obj b Q) (arrFront f)
  map_ker {f d m} : f ∈ s → b.Fits Q d → b.Fits P d →
    LitMult.Adm gs d m → f.map (M.short b Q d m).ker ≤ (M.short b P d m).ker
  joint {U} : U ≤ (M.H b Q).full → (∀ f ∈ s, U ≤ f.ker) → U = ⊥

/-- One-line compatibility: the stronger buggy `Mix.Reaches` implies `ReachesAt gs`. -/
theorem reaches_to_reachesAt {T : Tower} {W : Coh} {a : ℕ} (gs : GaugeSpec T.E) (M : Mix T W a)
    {b : Mix.Frame a} {Q P : HMat ℕ} {s : Finset (Back W.G).Arr}
    (h : M.Reaches b Q P s) : ReachesAt gs M b Q P s where
  typed := h.typed
  integral := h.integral
  map_ker hf hQ hP hadm := h.map_ker hf hQ hP gs hadm
  joint := h.joint

/-- Fixed-gauge version of `MegaC14C15.Mix.Restores`. -/
class RestoresAt {T : Tower} {W : Coh} {a : ℕ} (gs : GaugeSpec T.E) (M : Mix T W a) : Prop where
  reaches {b : Mix.Frame a} {Q P D : HMat ℕ} :
    b.OK Q → b.OK P → D.Step → D.On b.aux → hmatInner D b.gram = 0 →
    P - D ≤ Q → ∃ s : Finset (Back W.G).Arr, ReachesAt gs M b Q P s

/-- Fixed-gauge version of `LowerWaveBV1.RestorationCore` (matching upstream `Mix.RestorationThm`). -/
class RestorationCoreFixed : Prop where
  reaches_of_aux_step {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Here]
    (gs : GaugeSpec T.E) (M : Mix T W a) [Mix.Laws M] [Mix.Action M gs] [Mix.Energy M]
    (hℂ : Nonempty (W.Linear ℂ))
    {b : Mix.Frame a} {Q P D : HMat ℕ} :
    b.OK Q → b.OK P → D.Step → D.On b.aux → hmatInner D b.gram = 0 →
    P - D ≤ Q → ∃ s : Finset (Back W.G).Arr, ReachesAt gs M b Q P s

/-- Zero-gap bridge from `RestorationCoreFixed` to `RestoresAt`. -/
def GlueRestoresAt : Prop :=
  ∀ {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Here]
    (gs : GaugeSpec T.E) (M : Mix T W a) [Mix.Laws M] [Mix.Action M gs] [Mix.Energy M]
    [RestorationCoreFixed], Nonempty (W.Linear ℂ) → RestoresAt gs M

/-- Public task 1 (`p461`, `45 pt`): width-order small-step decomposition over `SeedEcTower.HMat`. -/
def BlockPenSteps : Prop := PenSteps

/-- Public task 2 (`p461`, `85 pt`): fixed-gauge auxiliary restoration (`Mix/Restoration.lean`). -/
def BlockRestorationCoreFixed : Prop := RestorationCoreFixed

end Conjectures.Bsd.LowerMixFixV1

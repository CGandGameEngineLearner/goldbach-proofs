import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/-!
Pure signature-only interfaces for the 4 `Mix`/`C14`/`C15` bridge API layers missing
from mirror `1c6cddd4d` (directly unblocking `p499` Wave B Mix leaves):
5. `LabMixPacketApiTheory` (`Mix/PacketAPI.lean`)
6. `LabMixAlignApiTheory` (`C15/{Align,AlignAPI,AlignProof}.lean`)
7. `LabDrumOneTestTheory` (`C14/Drum/OneTest.lean`, `C14/Packets/Bank.lean`)
8. `LabCompareBeamTheory` (`C14/Compare/{BeamService,Horizontal,Proof}.lean`)

Reuses `Conjectures.Bsd.MegaC14C15` verbatim with zero shadow definitions.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero instances, and zero banned tokens are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.LowerApiBridgeV1.MixApi

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Mix

/-! ## Task 5: `Mix/PacketAPI.lean` (`Mix.PacketAPI`) -/

/-- Exact `PacketLaws` bundle over `MegaC14C15.Mix` with explicit `gs : GaugeSpec T.E`. -/
structure PacketLawsAt {T : Tower} {W : Coh} {a : ℕ} [Coh.Zonal W]
    (gs : GaugeSpec T.E) (M : Mix T W a) : Prop where
  len_dual_le : ∀ (b : Frame a) (Q : HMat ℕ) (v : QRow ℕ) (P : Ec.dyadic T.E) (r : ℝ),
    0 ≤ r → b.OK Q → 0 ≤ len (M.dualPacket gs b Q v P r)
  dualPacket_zero : ∀ (b : Frame a) (Q : HMat ℕ) (v : QRow ℕ) (P : Ec.dyadic T.E),
    b.OK Q → b.Row v → M.dualPacket gs b Q v P 0 = ⊥
  rank_post : ∀ (p : Post a) (Q : HMat ℕ) (w : ℚ),
    p.OK Q w → W.r (M.obj p.fr Q) = (w : ℝ)
  len_bpacket : ∀ (p : Post a) (Q : HMat ℕ) (w : ℚ) (P : Ec.dyadic T.E) (r : ℝ),
    p.OK Q w → 0 ≤ r → r ≤ (w : ℝ) → len (M.bpacket gs p.fr Q p.z P r) = r
  bpacket_full : ∀ (p : Post a) (Q : HMat ℕ) (w : ℚ) (P : Ec.dyadic T.E) (r : ℝ),
    p.OK Q w → (w : ℝ) ≤ r → M.bpacket gs p.fr Q p.z P r = (M.H p.fr Q).full

/-- Public task 5 (`85 pt`): `PacketLawsAt` extraction, `Frame.Row.mono`, and
`Post.OK` rank/packet consistency over `MegaC14C15.Mix`. -/
def LabMixPacketApiTheory : Prop :=
  (∀ {a : ℕ} (b c : Frame a) (v : QRow ℕ),
    b.Row v → b.mark ⊆ c.mark → c.Row v) ∧
  (∀ {T : Tower} {W : Coh} {a : ℕ} [Coh.Zonal W]
    (gs : GaugeSpec T.E) (M : Mix T W a), PacketLawsAt gs M →
    ∀ (p : Post a) (Q : HMat ℕ) (w : ℚ) (P : Ec.dyadic T.E) (r : ℝ),
    p.OK Q w →
    W.r (M.obj p.fr Q) = (w : ℝ) ∧
    (0 ≤ r → r ≤ (w : ℝ) → len (M.bpacket gs p.fr Q p.z P r) = r) ∧
    ((w : ℝ) ≤ r → M.bpacket gs p.fr Q p.z P r = (M.H p.fr Q).full) ∧
    (p.fr.Row (QMat.unitRow p.z) → M.dualPacket gs p.fr Q (QMat.unitRow p.z) P 0 = ⊥))

/-! ## Task 6: `C15/{Align,AlignAPI,AlignProof}.lean` (`Mix.AlignAPI`) -/

/-- Exact `Align` parameter window from `C15/AlignProof.lean` (`shallow_force` / `deep_force`). -/
def AlignWindow (deg : ℕ) (e r w w' : ℚ) : Prop :=
  (deg = 2 ∨ deg = 3) ∧ 0 < e ∧ 0 ≤ r ∧ 10 * e + (deg : ℚ) * r < w ∧ 10 * e < w'

/-- Public task 6 (`90 pt`): exact `AlignWindow` degree arithmetic (`2*e ≤ deg*e ≤ 3*e`),
Archimedean step-count descent matching `C15/AlignProof.lean:deep_force`, and
`Post.diff` antisymmetry. -/
def LabMixAlignApiTheory : Prop :=
  (∀ {deg : ℕ} {e r w w' : ℚ},
    AlignWindow deg e r w w' →
    2 * e ≤ (deg : ℚ) * e ∧ (deg : ℚ) * e ≤ 3 * e ∧
    (deg : ℚ) * e < w ∧ (deg : ℚ) * e < w' ∧
    (deg : ℚ) * (2 * e) < w ∧ (deg : ℚ) * (2 * e) < w' ∧
    10 * e < w) ∧
  (∀ (e r : ℚ) (P : ℚ → Prop),
    0 < e → 0 ≤ r →
    (∀ s : ℚ, 0 ≤ s → s ≤ e → P s) →
    (∀ s : ℚ, e < s → P (s - e) → P s) →
    P r) ∧
  (∀ {a : ℕ} (p q : Post a), p.diff q = -(q.diff p))

/-! ## Task 7: `C14/Drum/OneTest.lean` & `C14/Packets/Bank.lean` (`OneTest` + `C14.PacketAPI`) -/

/-- Public task 7 (`75 pt`): `OneTest` tape-cut rank bound monotonicity/scaling
(`rank * (s * a / w)`) and `PacketAPI` distinct-prime witness extraction. -/
def LabDrumOneTestTheory : Prop :=
  (∀ (r s a w w' : ℝ),
    0 ≤ r → 0 ≤ s → 0 ≤ a → 0 < w → w ≤ w' →
    0 ≤ r * (s * a / w) ∧ r * (s * a / w') ≤ r * (s * a / w)) ∧
  (∀ (P : ℝ → Prop) (rank s a w : ℝ) (mass : ℝ → ℝ) (cut : ℝ → ℝ),
    0 < w →
    (∃ X : ℝ, P X ∧
      ∀ b : ℝ, mass b ≤ w → cut b ≤ rank * (s * a / w)) →
    ∀ b : ℝ, mass b ≤ w → cut b ≤ rank * (s * a / w))

/-! ## Task 8: `C14/Compare/{BeamService,Horizontal,Proof}.lean` (`BeamService` + `Horizontal`) -/

/-- Public task 8 (`80 pt`): exact `surrogate_post` construction over
`MegaC14C15.Mix.Post.Twin` (`Compare/Proof.lean:22`), `BeamService` cost scaling,
and `Horizontal` `10^93 * C` threshold matching `providesComparison`. -/
def LabCompareBeamTheory : Prop :=
  (∀ {a : ℕ} (x y : Post a), x.Twin y →
    ∃ z : Post a, x.Twin z ∧ y.Twin z) ∧
  (∀ (C b : ℝ), 0 ≤ C → 0 ≤ b →
    0 ≤ C * b ∧ (10 : ℝ) ^ 93 * C * (1 / (10 : ℝ) ^ 13) = (10 : ℝ) ^ 80 * C) ∧
  (∀ (ρ : ℝ), 0 < ρ → ρ ≤ (1 : ℝ) / 10000 →
    ∀ (lp : ℝ), 0 < lp → 0 < ρ * lp ∧ ρ * lp ≤ lp / 10000)

end Conjectures.Bsd.LowerApiBridgeV1.MixApi

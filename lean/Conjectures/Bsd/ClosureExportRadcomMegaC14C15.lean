import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC14C15a
import Conjectures.Bsd.ClosureExportRadcomBook2Keep
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Back
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Affordable
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.LitCoords
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.IsoSatRack
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.EcLit
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Horizontal
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.MixCore
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.ConesTranslation
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.ReturnsGoal
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Stage
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Endpoint

/-!
Multi-file faithful zero-modifier union-safe BSD reserve mega-signature export
for RADCOM C14 / Mix / C15.Stage / C15.Endpoint.Combine over
ClosureExportRadcomC14C15a and ClosureExportRadcomBook2Keep.

Modules:
- Back: Sheet.Back, BackAPI, obRmul/cutRmul, Coh.{H,Harr,bmass,BHost,Regular,cost,Free,Register,bpre,binc,bpost,bproj,Place.bar}
- Affordable: Coh.{Affordable,Affordable.Rules,Affordable.API}
- LitCoords: Bill, Budget, Mold, Zone, Coh.{ZoneKit,Zonal,Reading,Twist,Lit,Coords}
- IsoSatRack: Coh.{Place.Specializes,shadow,SpecIso,IsoSatParams,ApproxSpecIso,IsoSatOut,IsoSat}, Sheet.Rack, Coh.{RRack,Balanced,RPack,RRegular,RTheory}
- EcLit: Ec.{world,grid,dyadic,gal,projE,wLine,dLine,zAt,brkt}, CurveGood, GaugeSpec, Arithmetic, LitMult, Coord, wall
- Horizontal: Colors, PenExt, BaseMultAPI, HorizontalData, HorizontalAPI
- MixCore: mixedDom, Frame, Post, Mix (over SeedEcTower.Tower and real LitMult T.E), Mix.{Laws,Linear,Action,Core,Construction,Energy,EnergyService,Transfer,TransferAPI,Reaches,Restores,RestorationThm}
- ConesTranslation: Fan, RFPacket, IsRFPacket, Cones.{Cell,Price,Test,Shape,Pairing,Grant,Grid,Net,Loom}, Translation, Mix.Translates
- ReturnsGoal: Mix.{host,origin,breach,returnPrecision,Return,Returns,Admissible,brCut,cmpCut,Hit,Comparable,Align,SupportedAt,Supported,Cheap,Found,Propagates}
- Stage: C15.{Final,Stage} (using Book2Keep.Bookable2), Mix.{ReturnsThm,PropagationThm,ComparisonThm,SupportThm,Independence}
- Endpoint: Endpoint.{Rectangle,Patch,AxisPatch,Pair,Splitting,Ticket,Ticket.Support,Descent,Track,Rig}

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

/-- Fresh Mathlib-only prime Fermat carrier for `ClosureExportRadcomMegaC14C15`. -/
theorem Conjectures.Bsd.ClosureExportRadcomMegaC14C15 (n : ℕ) : 137 ∣ n ^ 137 - n := by
  have : Fact (Nat.Prime 137) := ⟨by decide⟩
  have hle : n ≤ n ^ 137 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 137 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

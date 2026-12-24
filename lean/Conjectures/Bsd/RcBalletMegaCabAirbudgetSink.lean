import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega
import Conjectures.Bsd.RcBalletMegaLedgerAndClutch

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.Window

theorem Conjectures.Bsd.RcBalletMegaCabAirbudgetSink : (
Conjectures.Bsd.RcBalletMega.Targets.AssemblyCabAirBudgetSink
) := by
  intro _ _ _ _ _ _ _ z F hl hc ht G
  obtain ⟨ξ,ε,M,K,c⟩ := SinkBridgeHyp.make_clutch F G hl hc ht
  have hcharge : 0 ≤ G.charge := by
    have hm : 0 < G.m := zero_lt_one.trans_le G.hm
    have hex : 1 ≤ Real.exp (2 / G.m) := Real.one_le_exp (by positivity)
    exact mul_nonneg (mul_nonneg hm.le z.rankR_pos.le) (sub_nonneg.mpr hex)
  have hbound := Conjectures.Bsd.RcBalletMegaLedgerAndClutch.2 c M
  exact ⟨M.tracks,1024*K,by linarith only [c.big],
    hbound clear hcharge (.inl rfl),hbound z.E.flip hcharge (.inr rfl)⟩


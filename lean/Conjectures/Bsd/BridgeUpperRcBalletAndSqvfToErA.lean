import Mathlib
import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosureExportErUpperMegaA
import Conjectures.Bsd.ClosureExportRcBalletMega
import Conjectures.Bsd.ClosureExportRcSqVfMega
import Conjectures.Bsd.ClosureExportHwCoreMega

open Conjectures.Bsd
set_option maxHeartbeats 1200000 in
theorem Conjectures.Bsd.BridgeUpperRcBalletAndSqvfToErA : (Conjectures.Bsd.BridgeUpperMega.Adapters.StitchRcBalletSqVfHwToErATests) := by
  intro place hb hs hc hf hr hpr ab asq hw coupons finish desk activate hex
  rcases hb with ⟨b1,b2,b3,_,b5,b6,b7,_⟩
  rcases hs with ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14⟩
  obtain ⟨passage,sound⟩ := asq.sq_soundness s1 s2 s3 s4 s13 s14 s5
  obtain ⟨tight,plus⟩ := asq.sq_tight s6 s7 s8 s9
  let _ : ErUpperMegaA.SQ.Passage := passage
  let _ : ErUpperMegaA.SQ.PassagePlus := plus
  have hv : ErUpperMegaA.Targets.VfProducerRun := asq.vf_producer s11 s12
  unfold ErUpperMegaA.Targets.VfProducerRun at hv
  have producer : ErUpperMegaA.VF.Producer := @hv place passage
  have dance : ErUpperMegaA.Ballet.Theorem := by
    refine ab.ballet_of_run b7 ?_ hr
    intro G κ d q ε V p z K fit
    exact ab.run_machine b1 b2 b3 b5 b6 p fit
  have eff : ErUpperMegaA.PNT.Effective := hw hc hf hpr
  exact finish sound tight plus (asq.sq_engine s10) producer
    (fun cab => (coupons cab).1) (fun cab => (coupons cab).2)
    dance eff desk (@activate) hex

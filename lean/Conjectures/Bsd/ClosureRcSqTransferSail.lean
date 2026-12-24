import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

theorem Conjectures.Bsd.ClosureRcSqTransferSail : (∀ [Conjectures.Bsd.RcSqVfMega.SQ.Passage] [Conjectures.Bsd.RcSqVfMega.SQ.TransferKettleAPI], Conjectures.Bsd.RcSqVfMega.SQ.TransferDensityAndCarrier) := by
  intro hP h
  refine ⟨?_, ?_⟩
  · intro z k s hs Z U hd a b hc
    exact ⟨h.dim_of_hl k hs hd (fun hab => h.kettle_density k hs hd hab) hc, h.kettle_density k hs hd hc⟩
  · refine { toPassage := hP, carrier := ?_ }
    intro z k s hg
    have hs := h.sail_of_good k hg
    refine ⟨h.read_top k hs, h.read_dim k hs, h.cost_gap k hs, h.scan_top k hs, h.scan_dim k hs, ?_⟩
    intro Z U hd a b hc
    exact ⟨h.dim_of_hl k hs hd (fun hab => h.kettle_density k hs hd hab) hc, h.kettle_density k hs hd hc⟩

import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

theorem Conjectures.Bsd.UpperEchoAudibleResonance : (Conjectures.Bsd.UpperPorEchoV1.Echo.PeEchoAudibleResonance) := by
  refine ⟨?_, ?_⟩
  · intro sc
    exact ⟨div_pos sc.ε_pos sc.q_pos, div_pos sc.ε_pos sc.b_pos, sc.bε_lt_one, by ring⟩
  · intro Swell _ m M ε η Ideal Echo Show _ _ hShow hq hM hm hb hbε H
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := (hShow.and (hq.and (hM.and hm))).exists
    obtain ⟨hI, hE⟩ := H q hq1 hq2 hq3 hq4
    exact ⟨hI, (hb.and hbε).mono fun b hb' => hE b hb'.1 hb'.2⟩

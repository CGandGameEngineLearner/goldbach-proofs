import Mathlib
import Conjectures.Bsd.ClosureBridgeLowerMega
import Conjectures.Bsd.ClosureMegaC15Stage

open Conjectures.Bsd
open Conjectures.Bsd.BridgeLowerMega

namespace ShortLowerBridge

/-- An independent tuple gives a track with threshold zero.
Even the zero relation receives a witness, with all multiplicities zero. -/
theorem trackOfIndependent {a b : ℤ} {k : ℕ}
    (P : Fin k → (weier a b).toAffine.Point)
    (free : ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) :
    TrackQuadDatum a b k := by
  refine ⟨1, fun _ => 200 * (k : ℚ) + 1, one_pos, ?_, P, 0, 0, ?_⟩
  · intro i
    push_cast
    nlinarith [sq_nonneg (200 * (k : ℝ))]
  · intro w h _
    rw [free w h]
    refine ⟨0, by simp, by simp, ?_⟩
    intro u hu
    by_cases hk : k = 0
    · subst k
      simp
    by_cases hq : (∑ i, u i ^ 2) = 0
    · simp [hq]
    have hzero : 4 * (k : ℝ) * (∑ i, u i ^ 2) ^ 2 ≤ 0 := by
      simpa [sq] using hu 0 u
    exact False.elim ((not_le.mpr (by positivity)) hzero)

/-- Recover a full endpoint stage from just the six stated pillars. -/
theorem stageOfPillars (p : MegaC14C15PillarBundle) : MegaC14C15.C15.Stage :=
  @ClosureMegaC15Stage p.restoration p.returns p.propagation p.comparison p.support p.independence

end ShortLowerBridge

theorem Conjectures.Bsd.BridgeLowerMegaToTrack : (Conjectures.Bsd.BridgeLowerMega.MegaC14C15PillarBundle → (∀ (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ), 0 < k → Conjectures.Bsd.BridgeLowerMega.HasOrder a b k → Conjectures.Bsd.BridgeLowerMega.C14C15FinalInputs a b h k) → Conjectures.Bsd.BridgeLowerMega.ShortCurvePointAdapter → Conjectures.Bsd.BridgeLowerMega.PortShortTrackData) := by
  intro pillars inputs adapter a b h k hk order
  obtain ⟨T, tl, tv, tb, eq, W, co, tc, sc, Ps, reg, gs, hd, bm, M, core, energy,
    transfer, trans, final⟩ := (inputs a b h k hk order).exists_final
  have stage := ShortLowerBridge.stageOfPillars pillars
  obtain ⟨P, free⟩ := adapter.map_indep T.E eq (stage.points Ps gs hd bm M final)
  exact ShortLowerBridge.trackOfIndependent P free

import Mathlib
import Conjectures.Bsd.ClosureLowerFinalInputsV1

noncomputable section

open Conjectures.Bsd.BridgeLowerMega (weier TrackQuadDatum)

theorem shaAvStarTrackOfIndependent {a b : ℤ} {k : ℕ}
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
    · subst hk
      simp
    by_cases hq : (∑ i, u i ^ 2) = 0
    · simp [hq]
    have hzero : 4 * (k : ℝ) * (∑ i, u i ^ 2) ^ 2 ≤ 0 := by
      simpa [sq] using hu 0 u
    exact False.elim ((not_le.mpr (by positivity)) hzero)

theorem Conjectures.Bsd.LowerFinalC14c15InputsEndgame : (Conjectures.Bsd.LowerFinalInputsV1.FinalInputsAtToWeakBSD) :=
by
  classical
  have hmain : Conjectures.Bsd.LowerHorizEndFixV1.StageAt →
      (∀ (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ),
        0 < k → Conjectures.Bsd.BridgeLowerMega.HasOrder a b k →
        Conjectures.Bsd.LowerFinalInputsV1.C14C15FinalInputsAt a b h k) →
      Conjectures.Bsd.BridgeLowerMega.ShortCurvePointAdapter →
      Conjectures.Bsd.BridgeLowerMega.PortShortTrackData := by
    intro hstage hfinal hadapter
    intro a b h k hk hord
    obtain ⟨T, tl, tv, tb, eq, W, co, tc, sc, Ps, reg, gs, hgs, hr, bm, M,
      core, energy, transfer, trans, final⟩ :=
      (hfinal a b h k hk hord).exists_final
    have hpts := @Conjectures.Bsd.LowerHorizEndFixV1.StageAt.points hstage
      T tl tv tb W co tc sc Ps reg k gs hgs hr bm M core energy transfer trans final
    obtain ⟨P, free⟩ := hpts
    obtain ⟨P', free'⟩ := hadapter.map_indep T.E eq ⟨P, free⟩
    exact shaAvStarTrackOfIndependent P' free'
  constructor
  · exact hmain
  · intro hret hprop hcomp hsup hind hblock hglue hwave hfinal hadapter
    have hstage : Conjectures.Bsd.LowerHorizEndFixV1.StageAt :=
      hwave hret hprop hcomp hsup hind hblock hglue
    exact hmain hstage hfinal hadapter

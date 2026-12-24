import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C15Sig

open Conjectures.Bsd.SeedC03 in
theorem Conjectures.Bsd.ClosureP19PrimedAllPush.rho_aux {W V : Coh} [W.Here] [V.Here]
    (F : W.Strong V) (Y : W.C.RF) : (F.c.table Y).ρ = Y.ρ := by
  change (V.η.ob (F.c.ob (Y.obj (.tape 1)))).rk = (W.η.ob (Y.obj (.tape 1))).rk
  rw [F.toMap.eta_ob, F.toMap.rk]

theorem Conjectures.Bsd.ClosureP19PrimedAllPush : (∀ [Conjectures.Bsd.SeedC04.EvalTheory] [Conjectures.Bsd.SeedC07.PhaseRF.PushThm] {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge] {P : Conjectures.Bsd.SeedC04.GoodSet} {W : Conjectures.Bsd.SeedC03.Coh} [W.Here] [W.Scaled] [W.TorComplete] {V : Conjectures.Bsd.SeedC03.Coh} [V.Here] [V.Scaled] [V.TorComplete] {G : Conjectures.Bsd.SeedC07.QGroup} {Y : Conjectures.Bsd.TowerUnified.Tests T W.C} {R : Conjectures.Bsd.SeedC07.Rotation (W.evalBase P) G} {K : ℝ}, Conjectures.Bsd.C07C15Sig.PrimedAll T W P G Y K R → ∀ (f : W.Strong V) [f.toMap.Here], Conjectures.Bsd.C07C15Sig.PrimedAll T V P G (Y.push f.c) K (R.push f)) := by
  intro _ _ T _ _ _ P W _ _ _ V _ _ _ G Y R K h f _
  have hy : Conjectures.Bsd.C07C15Sig.PhaseVAxes {4} := ⟨by simp, by simp⟩
  obtain ⟨F0, hF0, -⟩ := h.primed {4} hy
  refine ⟨h.nonneg, (hF0.push f).rotation_haar, ?_⟩
  intro y hy'
  obtain ⟨F, hF, hρ⟩ := h.primed y hy'
  refine ⟨F.push f, hF.push f, ?_⟩
  change (f.c.table F.fam).ρ = 1
  rw [Conjectures.Bsd.ClosureP19PrimedAllPush.rho_aux, hρ]
